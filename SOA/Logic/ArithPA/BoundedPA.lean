import SOA.Logic.ArithPA.NumeralCode
import SOA.Logic.ArithPA.PolySigma1.Atoms
import SOA.Agency.OpenSource.CDEBot

set_option autoImplicit false

/-!
# Bounded proof search in `𝗣𝗔` and in rank-bounded `𝗜𝚺₁` as sized proof systems

`boxSystem r` is the `SizedSystem` of DAG proof search in `𝗜𝚺₁` (`r = true`) or `𝗣𝗔`
(`r = false`) over the sentences of rank at most `8`, and `boxPair` is the `SizedPair` they form.
The Parametric Bounded Löb Theorem and the stratified `CDEBot` argument of `BoundedLob` and
`CDEBot` therefore hold for them.

The construction takes one statement about the arithmetized proof checker as a hypothesis:
polynomial inner necessitation (`InnerNecHyp`).
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SOA.Logic.BoundedLob hiding dagProofLen
open SOA.Agency.OpenSource.CDEBot

/-! ### 1. The hypothesis -/

/-- Inner necessitation with budget `C * (a + 1) ^ d`, in every model of `𝗜𝚺₁`. -/
def NecAt (r : Bool) (C d : ℕ) : Prop :=
  ∀ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a x : V),
    BoxCoreV r a x → BoxCoreV r (C * (a + 1) ^ d) (codeBoxV r a x)

/-- Polynomial inner necessitation for both systems. -/
def InnerNecHyp : Prop := ∀ r : Bool, ∃ C d : ℕ, NecAt r C d

/-! ### 2. Proof search in either system -/

/-- Proof search in `𝗜𝚺₁` (`true`) or `𝗣𝗔` (`false`). -/
def searchOf (r : Bool) (k : ℕ) (σ : ArithmeticSentence) : Bool :=
  bif r then proofSearchISigma1 k σ else proofSearchPA k σ

lemma searchOf_of_isigma1 {r : Bool} {k : ℕ} {σ : ArithmeticSentence}
    (h : proofSearchISigma1 k σ = true) : searchOf r k σ = true := by
  cases r
  · exact proofSearchISigma1_sound_pa h
  · exact h

lemma searchOf_of_both {r : Bool} {k : ℕ} {σ : ArithmeticSentence}
    (hPA : proofSearchPA k σ = true) (hI : proofSearchISigma1 k σ = true) :
    searchOf r k σ = true := by
  cases r
  · exact hPA
  · exact hI

lemma searchOf_mono {r : Bool} {a b : ℕ} {σ : ArithmeticSentence} (hab : a ≤ b)
    (h : searchOf r a σ = true) : searchOf r b σ = true := by
  cases r
  · exact proofSearchPA_mono hab h
  · exact proofSearchISigma1_mono hab h

lemma searchOf_mp {r : Bool} {a b : ℕ} {φ ψ : ArithmeticSentence}
    (h₁ : searchOf r a (φ 🡒 ψ) = true) (h₂ : searchOf r b φ = true) :
    searchOf r (a + b + 1) ψ = true := by
  cases r
  · exact proofSearchPA_mp h₁ h₂
  · exact proofSearchISigma1_mp h₁ h₂

/-- Powers in the standard model, read through the model-theoretic instances. -/
lemma foundation_pow_nat (x d : ℕ) :
    @HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ (@NPow.toPow ℕ (@Monoid.toNPow ℕ
      FFL.FirstOrder.Arithmetic.instCommSemiring_foundation.toMonoid))) x d = x ^ d := by
  induction d with
  | zero =>
    exact (@pow_zero ℕ FFL.FirstOrder.Arithmetic.instCommSemiring_foundation.toMonoid x).trans
      (pow_zero x).symm
  | succ d ih =>
    exact (@pow_succ ℕ FFL.FirstOrder.Arithmetic.instCommSemiring_foundation.toMonoid x d).trans
      ((congrArg (· * x) ih).trans (pow_succ x d).symm)

/-- In the standard model the box is proof search. -/
lemma boxCoreV_nat_iff (r : Bool) (k : ℕ) (σ : ArithmeticSentence) :
    BoxCoreV (V := ℕ) r k (sentCode σ) ↔ searchOf r k σ = true := by
  have h := eval_boxAt (V := ℕ) r ![] (bnum k) (bnum (sentCode σ))
  simp only [bnum, bnumAux_val, Arithmetic.natCast_nat] at h
  rw [← h]
  cases r
  · exact Iff.trans (by simp [models_iff]; rfl) (models_boxPA_iff k σ)
  · exact Iff.trans (by simp [models_iff]; rfl) (models_boxISigma1_iff k σ)

/-! ### 3. Sentences of rank at most `8` -/

/-- The sentences of rank at most `8`, sized by their number of tokens. -/
def rankLang : SizedLang where
  Sent := {σ : ArithmeticSentence // bpRank σ ≤ 8}
  bot := ⟨⊥, by rw [bpRank_bot]; omega⟩
  imp φ ψ := ⟨φ.1 🡒 ψ.1, by rw [bpRank_imp]; exact max_le φ.2 ψ.2⟩
  size σ := sentTokLen σ.1
  c_size := 1
  size_bot := le_of_eq sentTokLen_bot
  size_imp φ ψ := by
    show sentTokLen (φ.1 🡒 ψ.1) ≤ _
    rw [sentTokLen_imp]; omega

/-- Proof search over the sentences of rank at most `8`, with the Hilbert axioms. -/
def propSys (r : Bool) : SizedProp rankLang where
  ThmAt k σ := searchOf r k σ.1 = true
  c_mp := 1
  thm_mono := fun hab h => searchOf_mono hab h
  ax_k := ⟨C_ax_quad, 2, fun φ ψ => searchOf_of_both
    (proofSearchPA_ax_k_quad φ.1 ψ.1) (proofSearchISigma1_ax_k_quad φ.2 ψ.2)⟩
  ax_s := ⟨C_ax_quad, 2, fun φ ψ χ => searchOf_of_both
    (proofSearchPA_ax_s_quad φ.1 ψ.1 χ.1) (proofSearchISigma1_ax_s_quad φ.2 ψ.2 χ.2)⟩
  ax_dne := ⟨C_ax_quad, 2, fun φ => searchOf_of_both
    (proofSearchPA_ax_dne_quad φ.1) (proofSearchISigma1_ax_dne_quad φ.2)⟩
  mp := searchOf_mp

/-! ### 4. Families of `𝗜𝚺₁` proofs of polynomial length -/

section ShortI

variable {ι : Type} {n : ι → ℕ}

/-- `σ i` has an `𝗜𝚺₁` proof of length polynomial in the scale `n i`. -/
def ShortI (n : ι → ℕ) (σ : ι → ArithmeticSentence) : Prop :=
  ∃ g : ι → ℕ, PolyBdd n g ∧ ∀ i, proofSearchISigma1 (g i) (σ i) = true

theorem ShortI.mp {σ τ : ι → ArithmeticSentence} (h₁ : ShortI n fun i => σ i 🡒 τ i)
    (h₂ : ShortI n σ) : ShortI n τ := by
  obtain ⟨g, hg, h⟩ := h₁
  obtain ⟨g', hg', h'⟩ := h₂
  exact ⟨fun i => g i + g' i + 1, (hg.add hg').add (PolyBdd.const 1),
    fun i => proofSearchISigma1_mp (h i) (h' i)⟩

theorem ShortI.congr {σ τ : ι → ArithmeticSentence} (h : ShortI n σ) (e : ∀ i, σ i = τ i) :
    ShortI n τ := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, hg, fun i => e i ▸ h i⟩

theorem ShortI.forall {σ : ι → ArithmeticSentence} (h : ShortI n σ) :
    ∃ c d : ℕ, ∀ i, proofSearchISigma1 (c * (n i + 1) ^ d) (σ i) = true := by
  obtain ⟨g, ⟨c, d, hc⟩, h⟩ := h
  exact ⟨c, d, fun i => proofSearchISigma1_mono (hc i) (h i)⟩

lemma logSum_cons {m : ℕ} (a : ℕ) (v : Fin m → ℕ) :
    logSum (a :> v) = Nat.log2 a + logSum v := by
  simp [logSum, Fin.sum_univ_succ]

lemma polyBdd_logSum_nil : PolyBdd n fun _ : ι => logSum (![] : Fin 0 → ℕ) :=
  (PolyBdd.const 0).mono fun _ => by simp [logSum]

lemma _root_.SOA.Logic.BoundedLob.LogBdd.logSum_cons {m : ℕ} {a : ι → ℕ} {v : ι → Fin m → ℕ} (ha : LogBdd n a)
    (hv : PolyBdd n fun i => logSum (v i)) : PolyBdd n fun i => logSum (a i :> v i) :=
  (PolyBdd.add ha hv).mono fun _ => (SOA.Logic.ArithPA.logSum_cons _ _).le

/-- A valid low-rank semisentence at numerals of polynomial bit length. -/
theorem ShortI.inst {m : ℕ} {φ : ArithmeticSemisentence m} (hs : sigRank φ ≤ 8)
    (hp : piRank φ ≤ 7)
    (hφ : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin m → V), V ⊧/e φ)
    {v : ι → Fin m → ℕ} (hv : PolyBdd n fun i => logSum (v i)) :
    ShortI n fun i => instNum φ (v i) := by
  obtain ⟨c, hc⟩ := isigma1_inst_of_models hs hp hφ
  exact ⟨fun i => c * (logSum (v i) + 1), hv.poly c 1 |>.mono fun _ => by rw [pow_one],
    fun i => hc (v i) _ le_rfl⟩

theorem ShortI.bnumCode {a : ι → ℕ} (ha : LogBdd n a) :
    ShortI n fun i => codeAt (bnum (a i)) (bnum (bnumCodeN (a i))) (bnum (bnumPowN (a i))) := by
  obtain ⟨c, hc⟩ := isigma1_bnumCode
  exact ⟨fun i => c * (Nat.log2 (a i) + 1) ^ 3, PolyBdd.poly ha c 3, fun i => hc (a i)⟩

lemma logBdd_bnumCodeN {a : ι → ℕ} (ha : LogBdd n a) : LogBdd n fun i => bnumCodeN (a i) :=
  (((PolyBdd.const 30).mul ha).add (PolyBdd.const 5)).mono fun _ => log2_bnumCodeN_le _

lemma logBdd_bnumPowN {a : ι → ℕ} (ha : LogBdd n a) : LogBdd n fun i => bnumPowN (a i) :=
  (((PolyBdd.const 30).mul ha).add (PolyBdd.const 5)).mono fun _ => log2_bnumPowN_le _

lemma log2_encodeTokens_le {ts : List ℕ} (h : ∀ t ∈ ts, t < 32) :
    Nat.log2 (encodeTokens ts) ≤ 5 * ts.length := by
  have hlt : encodeTokens ts < 2 ^ (5 * ts.length) := by
    have h1 : encodeTokens ts < TOK_BASE ^ ts.length := encodeTokens_lt h
    rwa [show TOK_BASE = 2 ^ 5 from rfl, ← pow_mul] at h1
  by_cases h0 : encodeTokens ts = 0
  · rw [h0]; exact Nat.zero_le _
  · exact Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))))

lemma logBdd_sentCode {σ : ι → ArithmeticSentence} (h : PolyBdd n fun i => sentTokLen (σ i)) :
    LogBdd n fun i => sentCode (σ i) :=
  ((PolyBdd.const 5).mul h).mono fun _ => log2_sentCode_le _

/-- An equation between terms that holds at numerals of polynomial bit length. -/
theorem ShortI.eq {m : ℕ} (t u : ArithTerm m) {v : ι → Fin m → ℕ}
    (hv : PolyBdd n fun i => logSum (v i))
    (h : ∀ i, t.valb (M := ℕ) (v i) = u.valb (M := ℕ) (v i)) :
    ShortI n fun i => instNum (SmallD0.eq t u).toForm (v i) := by
  obtain ⟨C, D, hC⟩ := compile_atom_eq t u
  refine ⟨fun i => C * (logSum (v i) + 1 + 1 + 1) ^ D,
    ((hv.add (PolyBdd.const 2)).poly C D).mono fun _ => le_rfl, fun i => ?_⟩
  have hW : ∀ j, v i j ≤ 2 ^ (logSum (v i) + 1) := fun j =>
    (lt_two_pow_log2_succ (v i j)).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (log2_le_logSum (v i) j)))
  have hbx := hC (V := ℕ) 0 (Exp.exp (logSum (v i) + 1)) (v i)
    (fun j => (foundation_le_nat_iff _ _).mpr (by rw [exp_nat_eq_two_pow]; exact hW j)) (h i)
  rw [substBnumVecV_nat, length_exponential] at hbx
  have hsearch := (boxCoreV_nat_iff true _ _).mp hbx
  refine proofSearchISigma1_mono (le_of_eq ?_) hsearch
  simp only [Arithmetic.natCast_nat, zero_add, mul_one, foundation_pow_nat]

end ShortI

/-! ### 5. Sizes of boxes -/

section BoxSize

variable {ι : Type} {n : ι → ℕ}

lemma sentTokLen_boxOf_le (r : Bool) (a : ℕ) (σ : ArithmeticSentence) :
    sentTokLen (boxOf r a σ) ≤
      (toksOfForm (boxSemiOf r)).length * (6 * Nat.log2 a + 30 * sentTokLen σ + 2) := by
  have h := sentTokLen_subst_bnum2 (boxSemiOf r) a (sentCode σ)
  have hx := log2_sentCode_le σ
  exact h.trans (Nat.mul_le_mul_left _ (by omega))

lemma small_boxOf (r : Bool) {a : ι → ℕ} {σ : ι → ArithmeticSentence} (ha : LogBdd n a)
    (hσ : PolyBdd n fun i => sentTokLen (σ i)) :
    PolyBdd n fun i => sentTokLen (boxOf r (a i) (σ i)) :=
  ((PolyBdd.const _).mul ((((PolyBdd.const 6).mul ha).add ((PolyBdd.const 30).mul hσ)).add
    (PolyBdd.const 2))).mono fun _ => sentTokLen_boxOf_le r _ _

lemma bpRank_boxOf (r : Bool) (a : ℕ) (σ : ArithmeticSentence) : bpRank (boxOf r a σ) ≤ 8 := by
  have h := lowRank_boxAt r (bnum a) (bnum (sentCode σ))
  rw [boxAt_bnum] at h
  have h1 := h.1
  have h2 := h.2
  simp only [bpRank]; omega

end BoxSize

/-! ### 6. Necessitation -/

section Nec

/-- `t ^ k` as a term. -/
def tPow {m : ℕ} (t : ArithTerm m) : ℕ → ArithTerm m
  | 0 => tOne
  | k + 1 => tMul (tPow t k) t

lemma tPow_valb {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {m : ℕ} (t : ArithTerm m)
    (k : ℕ) (e : Fin m → V) : (tPow t k).valb e = t.valb e ^ k := by
  induction k with
  | zero => simp [tPow]
  | succ k ih => simp [tPow, ih, pow_succ]

/-- The code denoted by a chunk list, as a term in the codes `κ` and the length powers `ρ` of
the numerals of its parameters. -/
def chunkTerm {k m : ℕ} (κ ρ : Fin k → ArithTerm m) : List (SubstChunk k) → ArithTerm m
  | [] => tZero
  | .const t :: cs => tAdd (tNum t) (tMul (tNum 32) (chunkTerm κ ρ cs))
  | .param i :: cs => tAdd (κ i) (tMul (ρ i) (chunkTerm κ ρ cs))

lemma chunkTerm_valb {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {k m : ℕ}
    (κ ρ : Fin k → ArithTerm m) (cs : List (SubstChunk k)) (v : Fin m → V) (e : Fin k → V)
    (hκ : ∀ i, (κ i).valb v = bnumCodeV (e i)) (hρ : ∀ i, (ρ i).valb v = bnumPowV (e i)) :
    (chunkTerm κ ρ cs).valb v = (evalChunksPairV cs e).1 := by
  induction cs with
  | nil => simp [chunkTerm, evalChunksPairV]
  | cons c cs ih => cases c <;> simp [chunkTerm, evalChunksPairV, ih, hκ, hρ]

/-- The token chunks of the box semisentence. -/
def boxChunks (r : Bool) : List (SubstChunk 2) := chunksOfForm 2 0 (boxSemiOf r)

lemma codeBoxV_eq {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (r : Bool) (a x : V) :
    codeBoxV r a x = (evalChunksPairV (boxChunks r) ![a, x]).1 := by
  cases r <;> rfl

/-- An equation between terms. -/
abbrev eqAt {m : ℕ} (t u : ArithTerm m) : ArithmeticSemisentence m := (SmallD0.eq t u).toForm

lemma lowRank_eqAt {m : ℕ} (t u : ArithTerm m) : LowRank (eqAt t u) := by
  have h : bpRanks (eqAt t u) = (0, 0) := rfl
  exact ⟨by simp [sigRank, h], by simp [piRank, h]⟩

/-- The budget `C * (a + 1) ^ d` of the necessitated box, as a term in `a = #0`. -/
def necTerm (C d : ℕ) : ArithTerm 8 := tMul (tNum C) (tPow (tAdd #0 tOne) d)

/-- The code of the box sentence, as a term in the codes and length powers `#2 … #5`. -/
def boxCodeTerm (r : Bool) : ArithTerm 8 := chunkTerm ![#2, #4] ![#3, #5] (boxChunks r)

/-- Inner necessitation, with the budget `#6` and the code `#7` of the box sentence determined
by the numerals `#0` and `#1`. -/
noncomputable def necForm (r : Bool) (C d : ℕ) : ArithmeticSemisentence 8 :=
  codeAt #0 #2 #3 🡒 codeAt #1 #4 #5 🡒 eqAt (necTerm C d) #6 🡒 eqAt #7 (boxCodeTerm r) 🡒
    boxAt r #0 #1 🡒 boxAt r #6 #7

lemma lowRank_necForm (r : Bool) (C d : ℕ) : LowRank (necForm r C d) :=
  (lowRank_codeAt _ _ _).imp ((lowRank_codeAt _ _ _).imp ((lowRank_eqAt _ _).imp
    ((lowRank_eqAt _ _).imp ((lowRank_boxAt _ _ _).imp (lowRank_boxAt _ _ _)))))

lemma necForm_valid {r : Bool} {C d : ℕ} (hC : NecAt r C d) (V : Type) [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin 8 → V) : V ⊧/e (necForm r C d) := by
  rw [necForm, eval_imp, eval_imp, eval_imp, eval_imp, eval_imp, eval_codeAt, eval_codeAt,
    SmallD0.eval_eq, SmallD0.eval_eq, eval_boxAt, eval_boxAt]
  rintro ⟨h2, h3⟩ ⟨h4, h5⟩ h6 h7 hbx
  simp only [Semiterm.val_bvar] at h2 h3 h4 h5 hbx ⊢
  have hw : e 7 = codeBoxV r (e 0) (e 1) := by
    rw [codeBoxV_eq, ← chunkTerm_valb ![#2, #4] ![#3, #5] (boxChunks r) e ![e 0, e 1]
      (fun i => by fin_cases i <;> simp [h2, h4]) (fun i => by fin_cases i <;> simp [h3, h5])]
    simpa [boxCodeTerm] using h7
  have he : e 6 = C * (e 0 + 1) ^ d := by simpa [necTerm, tPow_valb] using h6.symm
  rw [he, hw]
  exact hC _ _ hbx

/-- The numerals at which `necForm` is instantiated. -/
def necVec (r : Bool) (C d : ℕ) (a : ℕ) (σ : ArithmeticSentence) : Fin 8 → ℕ :=
  ![a, sentCode σ, bnumCodeN a, bnumPowN a, bnumCodeN (sentCode σ), bnumPowN (sentCode σ),
    C * (a + 1) ^ d, sentCode (boxOf r a σ)]

lemma necTerm_nat (r : Bool) (C d a : ℕ) (σ : ArithmeticSentence) :
    (necTerm C d).valb (M := ℕ) (necVec r C d a σ) =
      (#6 : ArithTerm 8).valb (M := ℕ) (necVec r C d a σ) := by
  simp [necTerm, tPow_valb, necVec, Arithmetic.natCast_nat, foundation_pow_nat]

lemma codeBoxV_nat (r : Bool) (a : ℕ) (σ : ArithmeticSentence) :
    codeBoxV (V := ℕ) r a (sentCode σ) = sentCode (boxOf r a σ) := by
  cases r
  · exact codeBoxV_nat_PA a σ
  · exact codeBoxV_nat_ISigma1 a σ

lemma boxCodeTerm_nat (r : Bool) (C d a : ℕ) (σ : ArithmeticSentence) :
    (#7 : ArithTerm 8).valb (M := ℕ) (necVec r C d a σ) =
      (boxCodeTerm r).valb (M := ℕ) (necVec r C d a σ) := by
  rw [boxCodeTerm, chunkTerm_valb (V := ℕ) ![#2, #4] ![#3, #5] (boxChunks r) (necVec r C d a σ)
    ![a, sentCode σ] (fun i => by fin_cases i <;> simp [necVec, bnumCodeN_eq])
    (fun i => by fin_cases i <;> simp [necVec, bnumPowN_eq]), ← codeBoxV_eq, codeBoxV_nat]
  simp [necVec]

/-- **Outer necessitation.** A proof of `σ` of length `a` gives a proof of the box of `σ` at
budget `a`, of length `C * (a + 1) ^ d`. -/
theorem search_ext_nec {r : Bool} {C d : ℕ} (hC : NecAt r C d) {a : ℕ} {σ : ArithmeticSentence}
    (h : searchOf r a σ = true) : searchOf r (C * (a + 1) ^ d) (boxOf r a σ) = true := by
  have h2 := hC (V := ℕ) a (sentCode σ) ((boxCoreV_nat_iff r a σ).mpr h)
  rw [codeBoxV_nat] at h2
  refine searchOf_mono (le_of_eq ?_) ((boxCoreV_nat_iff r _ _).mp h2)
  simp only [Arithmetic.natCast_nat, foundation_pow_nat]

/-- **Inner necessitation.** `𝗜𝚺₁` proves, in length polynomial in the bit length of `a` and
the size of `σ`, that a box of `σ` at budget `a` gives a box of that box at budget
`C * (a + 1) ^ d`. -/
theorem search_inner_nec {r : Bool} {C d : ℕ} (hC : NecAt r C d) :
    ∃ c e : ℕ, ∀ (a : ℕ) (σ : ArithmeticSentence),
      proofSearchISigma1 (c * (Nat.log2 a + sentTokLen σ + 1) ^ e)
        (boxOf r a σ 🡒 boxOf r (C * (a + 1) ^ d) (boxOf r a σ)) = true := by
  let n : ℕ × ArithmeticSentence → ℕ := fun i => Nat.log2 i.1 + sentTokLen i.2
  have hA : LogBdd n fun i => i.1 := PolyBdd.mono PolyBdd.scale fun i => Nat.le_add_right _ _
  have hS : PolyBdd n fun i => sentTokLen i.2 :=
    PolyBdd.mono PolyBdd.scale fun i => Nat.le_add_left _ _
  have hX : LogBdd n fun i => sentCode i.2 := logBdd_sentCode hS
  have hv : PolyBdd n fun i => logSum (necVec r C d i.1 i.2) :=
    hA.logSum_cons (hX.logSum_cons ((logBdd_bnumCodeN hA).logSum_cons
      ((logBdd_bnumPowN hA).logSum_cons ((logBdd_bnumCodeN hX).logSum_cons
        ((logBdd_bnumPowN hX).logSum_cons ((hA.poly C d).logSum_cons
          ((logBdd_sentCode (small_boxOf r hA hS)).logSum_cons polyBdd_logSum_nil)))))))
  have h0 : ShortI n fun i => instNum (necForm r C d) (necVec r C d i.1 i.2) :=
    ShortI.inst (by have := (lowRank_necForm r C d).1; omega)
      (by have := (lowRank_necForm r C d).2; omega) (necForm_valid hC) hv
  have e0 : ∀ i : ℕ × ArithmeticSentence, instNum (necForm r C d) (necVec r C d i.1 i.2) =
      (codeAt (bnum i.1) (bnum (bnumCodeN i.1)) (bnum (bnumPowN i.1)) 🡒
        codeAt (bnum (sentCode i.2)) (bnum (bnumCodeN (sentCode i.2)))
          (bnum (bnumPowN (sentCode i.2))) 🡒
        instNum (eqAt (necTerm C d) #6) (necVec r C d i.1 i.2) 🡒
        instNum (eqAt #7 (boxCodeTerm r)) (necVec r C d i.1 i.2) 🡒
        boxOf r i.1 i.2 🡒 boxOf r (C * (i.1 + 1) ^ d) (boxOf r i.1 i.2)) := fun i => by
    simp only [necForm, instNum_imp, instNum_codeAt, instNum_boxAt, numSub_bvar]
    rfl
  obtain ⟨c, e, h⟩ := ((((h0.congr e0).mp (ShortI.bnumCode hA)).mp (ShortI.bnumCode hX)).mp
    (ShortI.eq _ _ hv fun i => necTerm_nat r C d i.1 i.2)).mp
    (ShortI.eq _ _ hv fun i => boxCodeTerm_nat r C d i.1 i.2) |>.forall
  exact ⟨c, e, fun a σ => h (a, σ)⟩

end Nec

/-! ### 7. Diagonalization

The fixed point of `Box b · → p` is `ψ := χ 🡒 p`, where `χ := ∀ z, z ≠ ⌜ξ⌝ ∨ ξ(z)` and `ξ(z)` says
that the box at budget `b` holds of the code computed from `z` and `⌜p⌝`; that code, computed
from `⌜ξ⌝`, is `⌜ψ⌝`. -/

section Diag

/-- An inequation between terms. -/
abbrev neqAt {m : ℕ} (t u : ArithTerm m) : ArithmeticSemisentence m := (SmallD0.neq t u).toForm

/-- The tokens of `∀ z, z ≠ · ∨ ·` before its two holes. -/
def diagPre : List ℕ := [TOK_ALL, TOK_OR, TOK_NEQ, TOK_BVAR0]

/-- The code of the flipped tokens of `diagPre`. -/
def diagK : ℕ := encodeTokens (diagPre.map flipTok)

/-- `32` to the length of `diagPre`. -/
def diagP : ℕ := 32 ^ diagPre.length

/-- The code of `(∀ z, z ≠ ȳ ∨ ξ(z)) 🡒 p`, as a term in the code `cy` and length power `py`
of the numeral `ȳ` and the code `v` of the flipped tokens of `ξ` followed by those of `p`. -/
def diagTerm {m : ℕ} (cy py v : ArithTerm m) : ArithTerm m :=
  tAdd (tNum 14) (tMul (tNum 32) (tAdd (tNum diagK) (tMul (tNum diagP) (tAdd cy (tMul py v)))))

/-- `ξ₀(z, b, c)`: the box at budget `b` holds of the code computed from `z` and `c`. -/
noncomputable def diagBody (r : Bool) : ArithmeticSemisentence 3 :=
  ∀¹ (∀¹ (∀¹ (∀¹ (codeAt #4 #2 #3 🡒 adAt #4 #6 #1 🡒 eqAt #0 (diagTerm #2 #3 #1) 🡒
    boxAt r #5 #0))))

/-- `∀ z, z ≠ y ∨ ξ₀(z, b, c)` in the variables `y = #0`, `b = #1`, `c = #2`. -/
noncomputable def diagAll (r : Bool) : ArithmeticSemisentence 7 :=
  ∀¹ (neqAt #0 #1 ⋎ Semiformula.subst (diagBody r) ![#0, #2, #3])

/-- `χ ↔ Box` under hypotheses fixing the code `#6`. -/
noncomputable def diagHyp (X : ArithmeticSemisentence 7) : ArithmeticSemisentence 7 :=
  codeAt #0 #3 #4 🡒 adAt #0 #2 #5 🡒 eqAt #6 (diagTerm #3 #4 #5) 🡒 X

noncomputable def diagFwd (r : Bool) : ArithmeticSemisentence 7 :=
  diagHyp (diagAll r 🡒 boxAt r #1 #6)

noncomputable def diagBwd (r : Bool) : ArithmeticSemisentence 7 :=
  diagHyp (boxAt r #1 #6 🡒 diagAll r)

/-! #### Ranks -/

lemma ranks_diagBody (r : Bool) : sigRank (diagBody r) ≤ 3 ∧ piRank (diagBody r) ≤ 2 := by
  have hM : LowRank (codeAt #4 #2 #3 🡒 adAt #4 #6 #1 🡒 eqAt #0 (diagTerm #2 #3 #1) 🡒
      boxAt r #5 #0 : ArithmeticSemisentence 7) :=
    (lowRank_codeAt _ _ _).imp ((lowRank_adAt _ _ _).imp ((lowRank_eqAt _ _).imp
      (lowRank_boxAt _ _ _)))
  have h1 := bpRanks_all_le (k := 2) (by omega) hM.2
  have h2 := bpRanks_all_le (k := 2) (by omega) h1.2
  have h3 := bpRanks_all_le (k := 2) (by omega) h2.2
  exact bpRanks_all_le (k := 2) (by omega) h3.2

lemma ranks_diagAll (r : Bool) : sigRank (diagAll r) ≤ 3 ∧ piRank (diagAll r) ≤ 2 := by
  refine bpRanks_all_le (k := 2) (by omega) ?_
  have hs : bpRanks (Semiformula.subst (diagBody r) ![(#0 : ArithTerm 8), #2, #3]) =
      bpRanks (diagBody r) := bpRanks_rew _ _
  have h := (ranks_diagBody r).2
  have h0 : bpRanks (neqAt (#0 : ArithTerm 8) #1) = (0, 0) := rfl
  simp only [piRank, bpRanks, hs, h0] at h ⊢
  omega

/-- Ranks at most `(3, 3)`: closed under implication, and low enough to instantiate. -/
def Rank33 {m : ℕ} (φ : ArithmeticSemisentence m) : Prop := sigRank φ ≤ 3 ∧ piRank φ ≤ 3

lemma LowRank.rank33 {m : ℕ} {φ : ArithmeticSemisentence m} (h : LowRank φ) : Rank33 φ :=
  ⟨h.1.trans (by omega), h.2.trans (by omega)⟩

lemma Rank33.imp {m : ℕ} {φ ψ : ArithmeticSemisentence m} (hφ : Rank33 φ) (hψ : Rank33 ψ) :
    Rank33 (φ 🡒 ψ) := by
  simp only [Rank33, sigRank_imp, piRank_imp] at *; omega

lemma rank33_diagAll (r : Bool) : Rank33 (diagAll r) :=
  ⟨(ranks_diagAll r).1, (ranks_diagAll r).2.trans (by omega)⟩

lemma rank33_diagHyp {X : ArithmeticSemisentence 7} (hX : Rank33 X) : Rank33 (diagHyp X) :=
  (lowRank_codeAt _ _ _).rank33.imp ((lowRank_adAt _ _ _).rank33.imp
    ((lowRank_eqAt _ _).rank33.imp hX))

/-! #### Validity -/

section Valid

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The code computed from `z` and `c` inside a model. -/
noncomputable def diagCodeV (z c : V) : V :=
  ((14 : ℕ) : V) + ((32 : ℕ) : V) * ((diagK : V) + (diagP : V) *
    (bnumCodeV z + bnumPowV z * (base32DualV z + base32PowV z * c)))

lemma diagTerm_valb {m : ℕ} (cy py v : ArithTerm m) (e : Fin m → V) :
    (diagTerm cy py v).valb e = ((14 : ℕ) : V) + ((32 : ℕ) : V) *
      ((diagK : V) + (diagP : V) * (cy.valb e + py.valb e * v.valb e)) := by
  simp only [diagTerm, tAdd_valb, tMul_valb, tNum_valb]

lemma diagBody_eval (r : Bool) (e : Fin 3 → V) :
    V ⊧/e (diagBody r) ↔ BoxCoreV r (e 1) (diagCodeV (e 0) (e 2)) := by
  have key : V ⊧/e (diagBody r) ↔ ∀ py cy v w : V,
      (cy = bnumCodeV (e 0) ∧ py = bnumPowV (e 0)) →
      v = base32DualV (e 0) + base32PowV (e 0) * e 2 →
      w = ((14 : ℕ) : V) + ((32 : ℕ) : V) * ((diagK : V) + (diagP : V) * (cy + py * v)) →
      BoxCoreV r (e 1) w := by
    simp only [diagBody, evalb_all, eval_imp, eval_codeAt, eval_adAt, SmallD0.eval_eq,
      eval_boxAt, diagTerm_valb]
    rfl
  rw [key]
  constructor
  · intro h
    exact h _ _ _ _ ⟨rfl, rfl⟩ rfl rfl
  · rintro h py cy v w ⟨rfl, rfl⟩ rfl rfl
    exact h

lemma diagAll_eval (r : Bool) (e : Fin 7 → V) :
    V ⊧/e (diagAll r) ↔ BoxCoreV r (e 1) (diagCodeV (e 0) (e 2)) := by
  rw [diagAll, evalb_all]
  simp only [evalb_or, SmallD0.eval_neq, evalb_subst, diagBody_eval]
  constructor
  · intro h
    rcases h (e 0) with h1 | h1
    · exact absurd rfl h1
    · exact h1
  · intro h x
    by_cases hx : x = e 0
    · right; subst hx; exact h
    · left; exact hx

lemma diagHyp_valid {X : ArithmeticSemisentence 7} {e : Fin 7 → V}
    (h : e 6 = diagCodeV (e 0) (e 2) → V ⊧/e X) : V ⊧/e (diagHyp X) := by
  rw [diagHyp, eval_imp, eval_imp, eval_imp, eval_codeAt, eval_adAt, SmallD0.eval_eq,
    diagTerm_valb]
  rintro ⟨hc, hp⟩ hv hw
  apply h
  have hc' : e 3 = bnumCodeV (e 0) := hc
  have hp' : e 4 = bnumPowV (e 0) := hp
  have hv' : e 5 = base32DualV (e 0) + base32PowV (e 0) * e 2 := hv
  have hw' : e 6 = ((14 : ℕ) : V) + ((32 : ℕ) : V) * ((diagK : V) + (diagP : V) *
      (e 3 + e 4 * e 5)) := hw
  rw [hw', hc', hp', hv', diagCodeV]

end Valid

lemma diagFwd_valid (r : Bool) (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (e : Fin 7 → V) : V ⊧/e (diagFwd r) :=
  diagHyp_valid fun h => by
    rw [eval_imp, diagAll_eval, eval_boxAt]
    intro hb
    have : Semiterm.val e Empty.elim (#6 : ArithTerm 7) = diagCodeV (e 0) (e 2) := h
    rw [this]; exact hb

lemma diagBwd_valid (r : Bool) (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (e : Fin 7 → V) : V ⊧/e (diagBwd r) :=
  diagHyp_valid fun h => by
    rw [eval_imp, diagAll_eval, eval_boxAt]
    intro hb
    have : Semiterm.val e Empty.elim (#6 : ArithTerm 7) = diagCodeV (e 0) (e 2) := h
    rw [this] at hb; exact hb

/-! #### The sentences -/

/-- `ξ(z)` for the budget `b` and the code `c` of the target. -/
noncomputable def diagXi (r : Bool) (b c : ℕ) : ArithmeticSemisentence 1 :=
  Semiformula.subst (diagBody r) ![#0, bnumAt 1 b, bnumAt 1 c]

/-- The code `⌜ξ⌝`. -/
noncomputable def diagY (r : Bool) (b c : ℕ) : ℕ := encodeTokens (toksOfForm (diagXi r b c))

/-- `χ := ∀ z, z ≠ ⌜ξ⌝ ∨ ξ(z)`. -/
noncomputable def diagChi (r : Bool) (b c : ℕ) : ArithmeticSentence :=
  ∀¹ (neqAt #0 (bnumAt 1 (diagY r b c)) ⋎ diagXi r b c)

lemma instNum_diagAll (r : Bool) (v : Fin 7 → ℕ) :
    instNum (diagAll r) v = ∀¹ (neqAt #0 (bnumAt 1 (v 0)) ⋎ diagXi r (v 1) (v 2)) := by
  rw [diagAll, instNum_all]
  have h1 : ∀ (A B : ArithmeticSemisentence 8) (w : Fin 8 → ArithTerm 1),
      Semiformula.subst (A ⋎ B) w = (Semiformula.subst A w ⋎ Semiformula.subst B w) :=
    fun A B w => by simp [Semiformula.subst]
  have h2 : ∀ (t u : ArithTerm 8) (w : Fin 8 → ArithTerm 1),
      Semiformula.subst (neqAt t u) w = neqAt (Rew.subst w t) (Rew.subst w u) := fun t u w => by
    simp only [Semiformula.subst, SmallD0.toForm, Semiformula.rew_nrel]
    congr 1
    funext i; fin_cases i <;> rfl
  rw [h1, h2, subst_subst, diagXi]
  congr 3
  funext i
  fin_cases i <;> rfl

lemma bpRank_diagChi (r : Bool) (b c : ℕ) : bpRank (diagChi r b c) ≤ 3 := by
  have h := ranks_diagAll r
  have e : diagChi r b c = instNum (diagAll r) ![diagY r b c, b, c, 0, 0, 0, 0] := by
    rw [instNum_diagAll]; rfl
  have hr : bpRanks (instNum (diagAll r) ![diagY r b c, b, c, 0, 0, 0, 0]) =
      bpRanks (diagAll r) := bpRanks_rew _ _
  simp only [bpRank, sigRank, piRank, e, hr] at h ⊢
  omega

/-! #### Tokens and codes -/

lemma toksOfTerm_bitT {m : ℕ} (b : Bool) (t : ClosedSemiterm ℒₒᵣ m) :
    toksOfTerm (bitT b t) =
      (bif b then [TOK_ADD, TOK_MUL, TOK_ADD, TOK_ONE, TOK_ONE]
        else [TOK_MUL, TOK_ADD, TOK_ONE, TOK_ONE]) ++ toksOfTerm t ++
      (bif b then [TOK_ONE] else []) := by
  cases b <;> simp [bitT, toksOfTerm]

/-- The tokens of a numeral do not depend on the number of bound variables around it. -/
lemma toksOfTerm_bnumAux (k m : ℕ) :
    toksOfTerm (bnumAux k : ClosedSemiterm ℒₒᵣ m) = toksOfTerm (bnum k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < 2
    · interval_cases k <;> simp [bnum, bnumAux, toksOfTerm]
    · obtain ⟨b, hb⟩ : ∃ b : Bool, k = 2 * (k / 2) + b.toNat :=
        ⟨decide (k % 2 = 1), by rw [toNat_decide_mod_two]; omega⟩
      have hq : 0 < k / 2 := by omega
      rw [bnum, hb, ← bitT_bnumAux b hq, ← bitT_bnumAux b hq, toksOfTerm_bitT, toksOfTerm_bitT,
        ih (k / 2) (by omega), bnum]

lemma adVal_append (xs ys : List ℕ) (c : ℕ) : adVal (xs ++ ys) c = adVal xs (adVal ys c) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, adVal, ih]

lemma adVal_eq (xs : List ℕ) (c : ℕ) :
    adVal xs c = encodeTokens (xs.map flipTok) + 32 ^ xs.length * c := by
  induction xs with
  | nil => simp [adVal, encodeTokens]
  | cons x xs ih =>
    simp only [adVal, ih, List.map_cons, encodeTokens, List.length_cons, pow_succ]
    rw [show TOK_BASE = 32 from rfl]; ring

lemma toksOfForm_diagChi (r : Bool) (b c : ℕ) :
    toksOfForm (diagChi r b c) =
      diagPre ++ (toksOfTerm (bnum (diagY r b c)) ++ toksOfForm (diagXi r b c)) := by
  simp [diagChi, neqAt, SmallD0.toForm, toksOfForm, toksOfTerm, toksOfBvar, diagPre,
    toksOfTerm_bnumAux]

/-- The code of the fixed point. -/
lemma sentCode_diag (r : Bool) (b : ℕ) (p : ArithmeticSentence) :
    sentCode (diagChi r b (sentCode p) 🡒 p) =
      14 + 32 * (diagK + diagP * (bnumCodeN (diagY r b (sentCode p)) +
        bnumPowN (diagY r b (sentCode p)) *
          adVal (toksOfForm (diagXi r b (sentCode p))) (sentCode p))) := by
  rw [sentCode_imp, toksOfForm_diagChi, adVal_append, adVal_append, adVal_eq diagPre,
    adVal_eq (toksOfTerm _), map_flipTok_toksOfTerm]
  rfl

/-! #### Short proofs of the fixed-point equivalence -/

/-- The numerals at which `diagFwd` and `diagBwd` are instantiated. -/
noncomputable def diagVec (r : Bool) (b : ℕ) (p : ArithmeticSentence) : Fin 7 → ℕ :=
  ![diagY r b (sentCode p), b, sentCode p, bnumCodeN (diagY r b (sentCode p)),
    bnumPowN (diagY r b (sentCode p)),
    adVal (toksOfForm (diagXi r b (sentCode p))) (sentCode p),
    sentCode (diagChi r b (sentCode p) 🡒 p)]

lemma diagTerm_nat (r : Bool) (b : ℕ) (p : ArithmeticSentence) :
    (#6 : ArithTerm 7).valb (M := ℕ) (diagVec r b p) =
      (diagTerm #3 #4 #5).valb (M := ℕ) (diagVec r b p) := by
  rw [diagTerm_valb]
  simp only [valb_bvar, Arithmetic.natCast_nat]
  exact sentCode_diag r b p

lemma tokLen_diagXi_le (r : Bool) (b c : ℕ) :
    (toksOfForm (diagXi r b c)).length ≤
      (toksOfForm (diagBody r)).length * (6 * (Nat.log2 b + Nat.log2 c) + 1) := by
  show (toksOfForm (Rew.subst ![#0, bnumAt 1 b, bnumAt 1 c] ▹ diagBody r)).length ≤ _
  refine tokLen_form_subst_of_isBnumSubst (diagBody r) (by omega) fun i => ?_
  fin_cases i
  · exact Or.inl ⟨by decide, rfl⟩
  · exact Or.inr ⟨b, rfl, (bnum_tokLen_le b).trans (by omega)⟩
  · exact Or.inr ⟨c, rfl, (bnum_tokLen_le c).trans (by omega)⟩

lemma sentTokLen_diagChi (r : Bool) (b c : ℕ) :
    sentTokLen (diagChi r b c) =
      4 + ((toksOfTerm (bnum (diagY r b c))).length + (toksOfForm (diagXi r b c)).length) := by
  rw [sentTokLen, toksOfForm_diagChi]
  simp only [diagPre, List.length_append, List.length_cons, List.length_nil]

lemma log2_diagY_le (r : Bool) (b c : ℕ) :
    Nat.log2 (diagY r b c) ≤ 5 * (toksOfForm (diagXi r b c)).length :=
  log2_encodeTokens_le fun t ht => by have := (toksOfForm_mem _ ht).2; omega

lemma log2_adVal_le {ts : List ℕ} (hts : ∀ t ∈ ts, t ≤ 16) (p : ArithmeticSentence) :
    Nat.log2 (adVal ts (sentCode p)) ≤ 5 * (ts.length + sentTokLen p) := by
  rw [sentCode, adVal_encodeTokens]
  refine (log2_encodeTokens_le ?_).trans (by simp [sentTokLen])
  intro t ht
  rw [List.mem_append, List.mem_map] at ht
  rcases ht with ⟨u, hu, rfl⟩ | ht
  · have := flipTok_le (hts u hu); omega
  · have := (toksOfForm_mem p ht).2; omega

lemma instNum_diagHyp (X : ArithmeticSemisentence 7) (r : Bool) (b : ℕ)
    (p : ArithmeticSentence) :
    instNum (diagHyp X) (diagVec r b p) =
      (codeAt (bnum (diagY r b (sentCode p))) (bnum (bnumCodeN (diagY r b (sentCode p))))
          (bnum (bnumPowN (diagY r b (sentCode p)))) 🡒
        adAt (bnum (diagY r b (sentCode p))) (bnum (sentCode p))
          (bnum (adVal (toksOfForm (diagXi r b (sentCode p))) (sentCode p))) 🡒
        instNum (eqAt #6 (diagTerm #3 #4 #5)) (diagVec r b p) 🡒
        instNum X (diagVec r b p)) := by
  simp only [diagHyp, instNum_imp, instNum_codeAt, instNum_adAt, numSub_bvar]
  rfl

lemma instNum_diagAll_diagVec (r : Bool) (b : ℕ) (p : ArithmeticSentence) :
    instNum (diagAll r) (diagVec r b p) = diagChi r b (sentCode p) := by
  rw [instNum_diagAll]; rfl

lemma instNum_box_diagVec (r : Bool) (b : ℕ) (p : ArithmeticSentence) :
    instNum (boxAt r #1 #6) (diagVec r b p) = boxOf r b (diagChi r b (sentCode p) 🡒 p) := by
  rw [instNum_boxAt, numSub_bvar, numSub_bvar]; rfl

lemma instNum_diagFwd (r : Bool) (b : ℕ) (p : ArithmeticSentence) :
    instNum (diagFwd r) (diagVec r b p) =
      (codeAt (bnum (diagY r b (sentCode p))) (bnum (bnumCodeN (diagY r b (sentCode p))))
          (bnum (bnumPowN (diagY r b (sentCode p)))) 🡒
        adAt (bnum (diagY r b (sentCode p))) (bnum (sentCode p))
          (bnum (adVal (toksOfForm (diagXi r b (sentCode p))) (sentCode p))) 🡒
        instNum (eqAt #6 (diagTerm #3 #4 #5)) (diagVec r b p) 🡒
        (diagChi r b (sentCode p) 🡒 boxOf r b (diagChi r b (sentCode p) 🡒 p))) := by
  rw [diagFwd, instNum_diagHyp, instNum_imp, instNum_diagAll_diagVec, instNum_box_diagVec]

lemma instNum_diagBwd (r : Bool) (b : ℕ) (p : ArithmeticSentence) :
    instNum (diagBwd r) (diagVec r b p) =
      (codeAt (bnum (diagY r b (sentCode p))) (bnum (bnumCodeN (diagY r b (sentCode p))))
          (bnum (bnumPowN (diagY r b (sentCode p)))) 🡒
        adAt (bnum (diagY r b (sentCode p))) (bnum (sentCode p))
          (bnum (adVal (toksOfForm (diagXi r b (sentCode p))) (sentCode p))) 🡒
        instNum (eqAt #6 (diagTerm #3 #4 #5)) (diagVec r b p) 🡒
        (boxOf r b (diagChi r b (sentCode p) 🡒 p) 🡒 diagChi r b (sentCode p))) := by
  rw [diagBwd, instNum_diagHyp, instNum_imp, instNum_diagAll_diagVec, instNum_box_diagVec]

lemma diagY_eq (r : Bool) (b c : ℕ) :
    diagY r b c = encodeTokens (toksOfForm (diagXi r b c)) := rfl

-- From here on these are opaque, so that no unifier evaluates the tokens of a formula.
attribute [irreducible] diagXi diagY diagChi

section

variable {ι : Type} {n : ι → ℕ}

theorem ShortI.comap {κ : Type} {n' : κ → ℕ} {σ : ι → ArithmeticSentence} (u : κ → ι)
    (hu : ∀ j, n (u j) ≤ n' j) (h : ShortI n σ) : ShortI n' fun j => σ (u j) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨fun j => g (u j), hg.comap u hu, fun j => h (u j)⟩

/-- The flipped tokens of `ts i` followed by the tokens coded by `y i`. -/
theorem ShortI.appendDual {ts : ι → List ℕ} {y : ι → ℕ}
    (hts : ∀ i, ∀ t ∈ ts i, 1 ≤ t ∧ t ≤ 16) (hy : ∀ i, 0 < y i)
    (hlen : PolyBdd n fun i => (ts i).length)
    (hM : PolyBdd n fun i => Nat.log2 (encodeTokens (ts i)) + Nat.log2 (y i) +
      Nat.log2 (adVal (ts i) (y i))) :
    ShortI n fun i => adAt (bnum (encodeTokens (ts i))) (bnum (y i))
      (bnum (adVal (ts i) (y i))) := by
  obtain ⟨cb, cs, h⟩ := isigma1_appendDual_tokens
  exact ⟨_, ((PolyBdd.const cb).mul (hM.add (PolyBdd.const 1))).add
      (hlen.mul (((PolyBdd.const cs).mul (hM.add (PolyBdd.const 1))).add (PolyBdd.const 1))),
    fun i => h (ts i) (hts i) (y i) _ (hy i) le_rfl⟩

end

/-- `χ` and the box of the fixed point `χ 🡒 p` at budget `b` are equivalent, with `𝗜𝚺₁` proofs
of length polynomial in the bit length of `b` and the size of `p`; and `χ` has polynomial
size. -/
theorem search_diag_equiv (r : Bool) :
    let n : ℕ × ArithmeticSentence → ℕ := fun i => Nat.log2 i.1 + sentTokLen i.2
    ShortI n (fun i => diagChi r i.1 (sentCode i.2) 🡒
        boxOf r i.1 (diagChi r i.1 (sentCode i.2) 🡒 i.2)) ∧
      ShortI n (fun i => boxOf r i.1 (diagChi r i.1 (sentCode i.2) 🡒 i.2) 🡒
        diagChi r i.1 (sentCode i.2)) ∧
      PolyBdd n fun i => sentTokLen (diagChi r i.1 (sentCode i.2)) := by
  intro n
  have hB : LogBdd n fun i => i.1 := PolyBdd.mono PolyBdd.scale fun i => Nat.le_add_right _ _
  have hS : PolyBdd n fun i => sentTokLen i.2 :=
    PolyBdd.mono PolyBdd.scale fun i => Nat.le_add_left _ _
  have hPC : LogBdd n fun i => sentCode i.2 := logBdd_sentCode hS
  have hξ : PolyBdd n fun i => (toksOfForm (diagXi r i.1 (sentCode i.2))).length :=
    ((PolyBdd.const _).mul (((PolyBdd.const 6).mul (PolyBdd.add hB hPC)).add
      (PolyBdd.const 1))).mono fun _ => tokLen_diagXi_le r _ _
  have hY : LogBdd n fun i => diagY r i.1 (sentCode i.2) :=
    ((PolyBdd.const 5).mul hξ).mono fun _ => log2_diagY_le r _ _
  have hV : LogBdd n fun i =>
      adVal (toksOfForm (diagXi r i.1 (sentCode i.2))) (sentCode i.2) :=
    ((PolyBdd.const 5).mul (hξ.add hS)).mono fun _ =>
      log2_adVal_le (fun t ht => (toksOfForm_mem _ ht).2) _
  have hχ : PolyBdd n fun i => sentTokLen (diagChi r i.1 (sentCode i.2)) :=
    ((PolyBdd.const 4).add ((((PolyBdd.const 6).mul hY).add (PolyBdd.const 1)).add hξ)).mono
      fun i => by
        show sentTokLen (diagChi r i.1 (sentCode i.2)) ≤
          4 + (6 * Nat.log2 (diagY r i.1 (sentCode i.2)) + 1 +
            (toksOfForm (diagXi r i.1 (sentCode i.2))).length)
        rw [sentTokLen_diagChi]
        have := bnum_tokLen_le (diagY r i.1 (sentCode i.2))
        omega
  have hψ : PolyBdd n fun i => sentTokLen (diagChi r i.1 (sentCode i.2) 🡒 i.2) :=
    (((PolyBdd.const 1).add hχ).add hS).mono fun _ => (sentTokLen_imp _ _).le
  have hv : PolyBdd n fun i => logSum (diagVec r i.1 i.2) :=
    hY.logSum_cons (hB.logSum_cons (hPC.logSum_cons ((logBdd_bnumCodeN hY).logSum_cons
      ((logBdd_bnumPowN hY).logSum_cons (hV.logSum_cons
        ((logBdd_sentCode hψ).logSum_cons polyBdd_logSum_nil))))))
  have fC := ShortI.bnumCode hY
  have hY' : LogBdd n fun i => encodeTokens (toksOfForm (diagXi r i.1 (sentCode i.2))) :=
    hY.mono fun i => (diagY_eq r i.1 (sentCode i.2)).ge
  have hM : PolyBdd n fun i =>
      Nat.log2 (encodeTokens (toksOfForm (diagXi r i.1 (sentCode i.2)))) +
        Nat.log2 (sentCode i.2) +
        Nat.log2 (adVal (toksOfForm (diagXi r i.1 (sentCode i.2))) (sentCode i.2)) :=
    PolyBdd.add (PolyBdd.add hY' hPC) hV
  have fA : ShortI n fun i => adAt (bnum (diagY r i.1 (sentCode i.2))) (bnum (sentCode i.2))
      (bnum (adVal (toksOfForm (diagXi r i.1 (sentCode i.2))) (sentCode i.2))) :=
    (ShortI.appendDual (ts := fun i => toksOfForm (diagXi r i.1 (sentCode i.2)))
      (y := fun i => sentCode i.2) (fun i t ht => toksOfForm_mem _ ht)
      (fun i => sentCode_pos _) hξ hM).congr
      fun i => by rw [diagY_eq]
  have fE := ShortI.eq (#6 : ArithTerm 7) (diagTerm #3 #4 #5) hv
    fun i => diagTerm_nat r i.1 i.2
  have rF : Rank33 (diagFwd r) :=
    rank33_diagHyp (Rank33.imp (rank33_diagAll r) (lowRank_boxAt r #1 #6).rank33)
  have rB : Rank33 (diagBwd r) :=
    rank33_diagHyp (Rank33.imp (lowRank_boxAt r #1 #6).rank33 (rank33_diagAll r))
  have hfwd := ShortI.inst (rF.1.trans (by omega)) (rF.2.trans (by omega)) (diagFwd_valid r) hv
  have hbwd := ShortI.inst (rB.1.trans (by omega)) (rB.2.trans (by omega)) (diagBwd_valid r) hv
  exact ⟨(((hfwd.congr fun i => instNum_diagFwd r i.1 i.2).mp fC).mp fA).mp fE,
    (((hbwd.congr fun i => instNum_diagBwd r i.1 i.2).mp fC).mp fA).mp fE, hχ⟩

end Diag

/-! ### 8. The two systems and their pair -/

/-- The box of a sentence of rank at most `8`. -/
def boxS (r : Bool) (k : ℕ) (σ : rankLang.Sent) : rankLang.Sent :=
  ⟨boxOf r k σ.1, bpRank_boxOf r k σ.1⟩

lemma thm_of_shortI (r : Bool) {ι : Type} {l : Filter ι} {n : ι → ℕ}
    {F : (famLang rankLang n).Sent} (h : ShortI n fun i => (F.1 i).1) :
    ((propSys r).hilbert l n).Thm F := by
  obtain ⟨g, hg, h⟩ := h
  exact (propSys r).thm_of hg (Filter.Eventually.of_forall fun i => searchOf_of_isigma1 (h i))

/-- **Diagonalization.** For every budget `b` and sentence `p` there is `ψ`, of size polynomial
in the bit length of `b` and the size of `p`, with proofs of that length of `ψ → (Box b ψ → p)`
and of its converse. -/
theorem search_diag (r : Bool) :
    ∃ c d : ℕ, ∀ (b : ℕ) (p : rankLang.Sent), ∃ ψ : rankLang.Sent,
      rankLang.size ψ ≤ c * (Nat.log2 b + rankLang.size p + 1) ^ d ∧
      (propSys r).ThmAt (c * (Nat.log2 b + rankLang.size p + 1) ^ d)
        (rankLang.imp ψ (rankLang.imp (boxS r b ψ) p)) ∧
      (propSys r).ThmAt (c * (Nat.log2 b + rankLang.size p + 1) ^ d)
        (rankLang.imp (rankLang.imp (boxS r b ψ) p) ψ) := by
  let n : ℕ × rankLang.Sent → ℕ := fun i => Nat.log2 i.1 + sentTokLen i.2.1
  obtain ⟨hf, hb, hχ⟩ := search_diag_equiv r
  have hf' := hf.comap (n' := n) (fun i => (i.1, i.2.1)) fun _ => le_rfl
  have hb' := hb.comap (n' := n) (fun i => (i.1, i.2.1)) fun _ => le_rfl
  have hχ' : PolyBdd n fun i => sentTokLen (diagChi r i.1 (sentCode i.2.1)) :=
    hχ.comap (n' := n) (fun i => (i.1, i.2.1)) fun _ => le_rfl
  have hB : LogBdd n fun i => i.1 := PolyBdd.mono PolyBdd.scale fun i => Nat.le_add_right _ _
  let χS : ℕ × rankLang.Sent → rankLang.Sent :=
    fun i => ⟨diagChi r i.1 (sentCode i.2.1), (bpRank_diagChi r _ _).trans (by omega)⟩
  have hχS : Small rankLang n χS := by
    show PolyBdd n _
    exact hχ'
  let χf : (famLang rankLang n).Sent := ⟨χS, hχS⟩
  let pf : (famLang rankLang n).Sent :=
    ⟨fun i => i.2, PolyBdd.mono PolyBdd.scale fun i => Nat.le_add_left _ _⟩
  let ψf := (famLang rankLang n).imp χf pf
  let Bf : (famLang rankLang n).Sent := ⟨fun i => boxS r i.1 (ψf.1 i), small_boxOf r hB ψf.2⟩
  let H := (propSys r).hilbert ⊤ n
  have hχB : H.Thm ((famLang rankLang n).imp χf Bf) := thm_of_shortI r hf'
  have hBχ : H.Thm ((famLang rankLang n).imp Bf χf) := thm_of_shortI r hb'
  obtain ⟨g₁, hg₁, e₁⟩ := H.mp (H.comp_thm Bf χf pf) hBχ
  obtain ⟨g₂, hg₂, e₂⟩ := H.mp (H.comp_thm χf Bf pf) hχB
  obtain ⟨c, d, hc⟩ := PolyBdd.add (PolyBdd.add ψf.2 hg₁) hg₂
  refine ⟨c, d, fun b p => ⟨ψf.1 (b, p), ?_, ?_, ?_⟩⟩
  · exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (hc (b, p))
  · exact (propSys r).thm_mono (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
      (hc (b, p))) (Filter.eventually_top.mp e₁ (b, p))
  · exact (propSys r).thm_mono ((Nat.le_add_left _ _).trans (hc (b, p)))
      (Filter.eventually_top.mp e₂ (b, p))

/-- Bounded proof search in `𝗜𝚺₁` (`r = true`) or `𝗣𝗔` (`r = false`) over the sentences of rank
at most `8`, with its arithmetized provability predicate, as a sized proof system. -/
noncomputable def boxSystem (hnec : InnerNecHyp) (r : Bool) :
    SizedSystem rankLang where
  toSizedProp := propSys r
  Box := boxS r
  E := fun a => (hnec r).choose * (a + 1) ^ (hnec r).choose_spec.choose
  E_le := ⟨_, _, fun _ => le_rfl⟩
  size_box := ⟨(toksOfForm (boxSemiOf r)).length * 30, 1, fun a φ => by
    have h := sentTokLen_boxOf_le r a φ.1
    show sentTokLen (boxOf r a φ.1) ≤ _ * (Nat.log2 a + sentTokLen φ.1 + 1) ^ 1
    rw [pow_one, Nat.mul_assoc]
    exact h.trans (Nat.mul_le_mul_left _ (by omega))⟩
  box_mono := by
    obtain ⟨c, h⟩ := isigma1_box_mono r
    exact ⟨c, 2, fun a b φ hab => searchOf_of_isigma1 (h a b φ.1 hab)⟩
  box_dist := by
    obtain ⟨c, h⟩ := isigma1_box_dist r
    exact ⟨c, 2, fun a b φ ψ => searchOf_of_isigma1 (h a b φ.1 ψ.1)⟩
  ext_nec := fun h => search_ext_nec (hnec r).choose_spec.choose_spec h
  inner_nec := by
    obtain ⟨c, e, h⟩ := search_inner_nec (hnec r).choose_spec.choose_spec
    exact ⟨c, e, fun a φ => searchOf_of_isigma1 (h a φ.1)⟩
  diag := search_diag r

/-- `𝗣𝗔` proves the bounded consistency of the `𝗜𝚺₁` system, as an implication to `⊥`. -/
lemma pa_con_imp_bot :
    ∃ c d : ℕ, ∀ m : ℕ,
      proofSearchPA (c * (Nat.log2 m + 1) ^ d) (boxISigma1 m ⊥ 🡒 ⊥) = true := by
  obtain ⟨c, d, h⟩ := pa_proves_con_isigma1DAG
  have hbx : PolyBdd Nat.log2 fun m => sentTokLen (boxISigma1 m ⊥) :=
    small_boxOf true (a := fun m => m) (σ := fun _ => ⊥) logBdd_id (PolyBdd.const _)
  obtain ⟨C, D, hC⟩ : PolyBdd Nat.log2 fun m =>
      C_ax_quad * (sentTokLen (boxISigma1 m ⊥) + 1) ^ 2 + (c + d * Nat.log2 m) + 1 :=
    ((hbx.poly C_ax_quad 2).add ((PolyBdd.const c).add
      ((PolyBdd.const d).mul PolyBdd.scale))).add (PolyBdd.const 1)
  exact ⟨C, D, fun m => proofSearchPA_mono (hC m)
    (proofSearchPA_mp (proofSearchPA_neg_to_imp_bot_quad _) (h m))⟩

/-- Rank-bounded `𝗜𝚺₁` inside `𝗣𝗔`, as a sized pair. -/
noncomputable def boxPair (hnec : InnerNecHyp) : SizedPair rankLang where
  S₀ := boxSystem hnec true
  S := boxSystem hnec false
  embed_thm := fun h => proofSearchISigma1_sound_pa h
  embed_box := by
    obtain ⟨c, h⟩ := isigma1_box_embed
    exact ⟨c, 1, fun m φ => by
      show proofSearchISigma1 (c * (Nat.log2 m + sentTokLen φ.1 + 1) ^ 1)
        (boxISigma1 m φ.1 🡒 boxPA m φ.1) = true
      rw [pow_one]; exact h m φ.1⟩
  con_sub := pa_con_imp_bot

/-- Neither system proves `⊥`. -/
theorem boxSystem_consistent (hnec : InnerNecHyp) (r : Bool) (k : ℕ) :
    ¬ (boxSystem hnec r).ThmAt k rankLang.bot := by
  intro h
  have hPA : proofSearchPA k ⊥ = true := by
    cases r
    · exact h
    · exact proofSearchISigma1_sound_pa h
  have := proofSearchPA_sound_nat hPA
  simp at this

/-- **Parametric Bounded Löb for `𝗣𝗔`.** If `boxPA (f k) (p k) → p k` has `𝗣𝗔` proofs of
polylogarithmic length, for sentences `p k` of rank at most `8` and polylogarithmic size, and `f`
eventually exceeds every polylogarithmic function, then `p k` eventually has a `𝗣𝗔` proof of
polylogarithmic length below `f k`. -/
theorem pa_parametric_bounded_lob (hnec : InnerNecHyp)
    (p : rankLang.logFam.Sent) {f : ℕ → ℕ} (hf : LogBdd Nat.log2 f)
    (hdom : ∀ g, PolyBdd Nat.log2 g → ∀ᶠ k in Filter.atTop, g k ≤ f k)
    (h : ((boxSystem hnec false).hilbert Filter.atTop Nat.log2).Thm
      (rankLang.logFam.imp ((boxSystem hnec false).box f hf p) p)) :
    ∃ g : ℕ → ℕ, PolyBdd Nat.log2 g ∧
      ∀ᶠ k in Filter.atTop, g k ≤ f k ∧ proofSearchPA (g k) (p.1 k).1 = true :=
  (boxSystem hnec false).lob_atTop p hf hdom h

/-- **Parametric Bounded Löb for rank-bounded `𝗜𝚺₁`.** -/
theorem isigma1_parametric_bounded_lob (hnec : InnerNecHyp)
    (p : rankLang.logFam.Sent) {f : ℕ → ℕ} (hf : LogBdd Nat.log2 f)
    (hdom : ∀ g, PolyBdd Nat.log2 g → ∀ᶠ k in Filter.atTop, g k ≤ f k)
    (h : ((boxSystem hnec true).hilbert Filter.atTop Nat.log2).Thm
      (rankLang.logFam.imp ((boxSystem hnec true).box f hf p) p)) :
    ∃ g : ℕ → ℕ, PolyBdd Nat.log2 g ∧
      ∀ᶠ k in Filter.atTop, g k ≤ f k ∧ proofSearchISigma1 (g k) (p.1 k).1 = true :=
  (boxSystem hnec true).lob_atTop p hf hdom h

end SOA.Logic.ArithPA
