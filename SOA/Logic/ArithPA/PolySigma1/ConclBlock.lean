import SOA.Logic.ArithPA.PolySigma1.Block
import SOA.Logic.ArithPA.PolySigma1.Skeleton

set_option autoImplicit false

/-!
# The parse block of a skeleton formula

The token string of a formula with free variables, as a list of chunks in which the free variable
`&p` is a parameter hole (`chunksT`, `chunksF`). For a skeleton `skelF f d ▹ φ` this is the chunk
list of `φ` with its holes renamed (`chunksF_skelF`).

Given term and formula arrays that hold the records of a standard builder, with a numeral in place
of every free variable (`SkelCtx`), every record of the builder has a parse block whose Horner code
is the value of its chunk list (`SkelCtx.term_block`, `SkelCtx.form_block`). `concl_code` computes
that value for the skeleton of a universal instantiation.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### Chunks of formulas with free variables -/

/-- The rewriting that keeps the `d` innermost bound variables and turns the parameter
`#(d + i)` into the free variable `&(f i)`. -/
def skelF {n : ℕ} (f : Fin n → ℕ) : (d : ℕ) → Rew ℒₒᵣ Empty (n + d) ℕ d
  | 0 => Rew.bind (fun i : Fin n => (&(f i) : Semiterm ℒₒᵣ ℕ 0)) Empty.elim
  | d + 1 => (skelF f d).q

lemma skelF_bvar {n : ℕ} (f : Fin n → ℕ) : ∀ (d : ℕ) (x : Fin (n + d)),
    skelF f d (#x : ClosedSemiterm ℒₒᵣ (n + d)) =
      if h : x.val < d then #⟨x.val, h⟩ else &(f ⟨x.val - d, by omega⟩)
  | 0, x => by simp [skelF]
  | d + 1, x => by
    simp only [skelF]
    cases x using Fin.cases with
    | zero => simp [Rew.q]
    | succ j =>
      have ih := skelF_bvar f d j
      simp only [Rew.q, Rew.bind_bvar, Matrix.cons_val_succ, Function.comp_apply, Fin.val_succ]
      rw [ih]
      split_ifs with hj1 hj2 hj3
      · simp
      · omega
      · omega
      · have hsub : j.val + 1 - (d + 1) = j.val - d := by omega
        simp [hsub]

/-- Renaming of the parameter holes of a chunk. -/
def reparam {n n' : ℕ} (g : Fin n → Fin n') : SubstChunk n → SubstChunk n'
  | .const t => .const t
  | .param i => .param (g i)

/-- Token chunks of a term with free variables: `&p` is the hole `p`. -/
def chunksT (n : ℕ) {k : ℕ} : Semiterm ℒₒᵣ ℕ k → List (SubstChunk n)
  | #x => (toksOfBvar x.val).map SubstChunk.const
  | &p => if h : p < n then [.param ⟨p, h⟩] else [.const TOK_ZERO]
  | .func (arity := 0) .zero _ => [.const TOK_ZERO]
  | .func (arity := 0) .one _ => [.const TOK_ONE]
  | .func (arity := 2) .add v => .const TOK_ADD :: (chunksT n (v 0) ++ chunksT n (v 1))
  | .func (arity := 2) .mul v => .const TOK_MUL :: (chunksT n (v 0) ++ chunksT n (v 1))

/-- Token chunks of a formula with free variables. -/
def chunksF (n : ℕ) : {k : ℕ} → ArithmeticSemiformula ℕ k → List (SubstChunk n)
  | _, ⊤ => [.const TOK_VERUM]
  | _, ⊥ => [.const TOK_FALSUM]
  | _, .rel (arity := 2) .eq v => .const TOK_EQ :: (chunksT n (v 0) ++ chunksT n (v 1))
  | _, .nrel (arity := 2) .eq v => .const TOK_NEQ :: (chunksT n (v 0) ++ chunksT n (v 1))
  | _, .rel (arity := 2) .lt v => .const TOK_LT :: (chunksT n (v 0) ++ chunksT n (v 1))
  | _, .nrel (arity := 2) .lt v => .const TOK_NLT :: (chunksT n (v 0) ++ chunksT n (v 1))
  | _, φ ⋏ ψ => .const TOK_AND :: (chunksF n φ ++ chunksF n ψ)
  | _, φ ⋎ ψ => .const TOK_OR :: (chunksF n φ ++ chunksF n ψ)
  | _, ∀¹ φ => .const TOK_ALL :: chunksF n φ
  | _, ∃¹ φ => .const TOK_EXS :: chunksF n φ

section

variable (n : ℕ) {k : ℕ}

lemma chunksT_bvar (x : Fin k) :
    chunksT n (#x : Semiterm ℒₒᵣ ℕ k) = (toksOfBvar x.val).map SubstChunk.const := rfl

lemma chunksT_fvar (p : ℕ) :
    chunksT n (&p : Semiterm ℒₒᵣ ℕ k) =
      if h : p < n then [.param ⟨p, h⟩] else [.const TOK_ZERO] := rfl

lemma chunksT_zero :
    chunksT n (Semiterm.func Language.Zero.zero ![] : Semiterm ℒₒᵣ ℕ k) = [.const TOK_ZERO] := rfl

lemma chunksT_one :
    chunksT n (Semiterm.func Language.One.one ![] : Semiterm ℒₒᵣ ℕ k) = [.const TOK_ONE] := rfl

lemma chunksT_add (a b : Semiterm ℒₒᵣ ℕ k) :
    chunksT n (Semiterm.func Language.Add.add ![a, b]) =
      .const TOK_ADD :: (chunksT n a ++ chunksT n b) := rfl

lemma chunksT_mul (a b : Semiterm ℒₒᵣ ℕ k) :
    chunksT n (Semiterm.func Language.Mul.mul ![a, b]) =
      .const TOK_MUL :: (chunksT n a ++ chunksT n b) := rfl

lemma chunksF_verum : chunksF n (⊤ : ArithmeticSemiformula ℕ k) = [.const TOK_VERUM] := rfl

lemma chunksF_falsum : chunksF n (⊥ : ArithmeticSemiformula ℕ k) = [.const TOK_FALSUM] := rfl

lemma chunksF_eq (a b : Semiterm ℒₒᵣ ℕ k) :
    chunksF n (Semiformula.rel Language.ORing.Rel.eq ![a, b]) =
      .const TOK_EQ :: (chunksT n a ++ chunksT n b) := rfl

lemma chunksF_neq (a b : Semiterm ℒₒᵣ ℕ k) :
    chunksF n (Semiformula.nrel Language.ORing.Rel.eq ![a, b]) =
      .const TOK_NEQ :: (chunksT n a ++ chunksT n b) := rfl

lemma chunksF_lt (a b : Semiterm ℒₒᵣ ℕ k) :
    chunksF n (Semiformula.rel Language.ORing.Rel.lt ![a, b]) =
      .const TOK_LT :: (chunksT n a ++ chunksT n b) := rfl

lemma chunksF_nlt (a b : Semiterm ℒₒᵣ ℕ k) :
    chunksF n (Semiformula.nrel Language.ORing.Rel.lt ![a, b]) =
      .const TOK_NLT :: (chunksT n a ++ chunksT n b) := rfl

lemma chunksF_and (φ ψ : ArithmeticSemiformula ℕ k) :
    chunksF n (φ ⋏ ψ) = .const TOK_AND :: (chunksF n φ ++ chunksF n ψ) := rfl

lemma chunksF_or (φ ψ : ArithmeticSemiformula ℕ k) :
    chunksF n (φ ⋎ ψ) = .const TOK_OR :: (chunksF n φ ++ chunksF n ψ) := rfl

lemma chunksF_all (φ : ArithmeticSemiformula ℕ (k + 1)) :
    chunksF n (∀¹ φ) = .const TOK_ALL :: chunksF n φ := rfl

lemma chunksF_ex (φ : ArithmeticSemiformula ℕ (k + 1)) :
    chunksF n (∃¹ φ) = .const TOK_EXS :: chunksF n φ := rfl

end

lemma chunksT_skelF {n n' : ℕ} (f : Fin n → ℕ) (g : Fin n → Fin n')
    (hfg : ∀ i, f i = (g i).val) (d : ℕ) (t : ClosedSemiterm ℒₒᵣ (n + d)) :
    chunksT n' (skelF f d t) = (chunksOfTerm n d t).map (reparam g) := by
  induction t with
  | bvar x =>
    have hc : ∀ l : List ℕ, (l.map (SubstChunk.const (n := n))).map (reparam g) =
        l.map SubstChunk.const := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, ih, reparam]
    rw [skelF_bvar]
    simp only [chunksOfTerm]
    split_ifs with hx hlt
    · rw [hc, chunksT_bvar]
    · rw [chunksT_fvar, dite_eq_left (by rw [hfg]; exact (g _).isLt)]
      exact congrArg (fun i => [SubstChunk.param i]) (Fin.ext (hfg _))
    · exfalso; omega
  | fvar x => exact Empty.elim x
  | @func ar fn v ih =>
    match ar, fn with
    | 0, .zero => simp [chunksOfTerm, chunksT, Rew.func, reparam]
    | 0, .one => simp [chunksOfTerm, chunksT, Rew.func, reparam]
    | 2, .add =>
      simp only [chunksOfTerm, chunksT, Rew.func, Function.comp_apply, ih 0, ih 1, List.map_cons,
        List.map_append, reparam]
    | 2, .mul =>
      simp only [chunksOfTerm, chunksT, Rew.func, Function.comp_apply, ih 0, ih 1, List.map_cons,
        List.map_append, reparam]

lemma chunksF_skelF {n n' : ℕ} (f : Fin n → ℕ) (g : Fin n → Fin n')
    (hfg : ∀ i, f i = (g i).val) : ∀ (d : ℕ) (φ : ArithmeticSemisentence (n + d)),
    chunksF n' (skelF f d ▹ φ) = (chunksOfForm n d φ).map (reparam g)
  | _, ⊤ => rfl
  | _, ⊥ => rfl
  | d, .rel (arity := 2) .eq v => by
      simp only [chunksOfForm, chunksF, Semiformula.rew_rel, chunksT_skelF f g hfg, List.map_cons,
        List.map_append, reparam]
  | d, .nrel (arity := 2) .eq v => by
      simp only [chunksOfForm, chunksF, Semiformula.rew_nrel, chunksT_skelF f g hfg, List.map_cons,
        List.map_append, reparam]
  | d, .rel (arity := 2) .lt v => by
      simp only [chunksOfForm, chunksF, Semiformula.rew_rel, chunksT_skelF f g hfg, List.map_cons,
        List.map_append, reparam]
  | d, .nrel (arity := 2) .lt v => by
      simp only [chunksOfForm, chunksF, Semiformula.rew_nrel, chunksT_skelF f g hfg, List.map_cons,
        List.map_append, reparam]
  | d, φ ⋏ ψ => by
      have h1 := chunksF_skelF f g hfg d φ
      have h2 := chunksF_skelF f g hfg d ψ
      change chunksF n' ((skelF f d ▹ φ) ⋏ (skelF f d ▹ ψ)) = _
      simp only [chunksOfForm, chunksF_and, h1, h2, List.map_cons, List.map_append, reparam]
  | d, φ ⋎ ψ => by
      have h1 := chunksF_skelF f g hfg d φ
      have h2 := chunksF_skelF f g hfg d ψ
      change chunksF n' ((skelF f d ▹ φ) ⋎ (skelF f d ▹ ψ)) = _
      simp only [chunksOfForm, chunksF_or, h1, h2, List.map_cons, List.map_append, reparam]
  | d, ∀¹ φ => by
      have h1 := chunksF_skelF f g hfg (d + 1) φ
      change chunksF n' (∀¹ ((skelF f d).q ▹ φ)) = _
      simp only [chunksOfForm, chunksF_all, List.map_cons, reparam]
      exact congrArg _ h1
  | d, ∃¹ φ => by
      have h1 := chunksF_skelF f g hfg (d + 1) φ
      change chunksF n' (∃¹ ((skelF f d).q ▹ φ)) = _
      simp only [chunksOfForm, chunksF_ex, List.map_cons, reparam]
      exact congrArg _ h1

/-! ### Values of chunk lists -/

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma evalChunksPairV_reparam {n n' : ℕ} (g : Fin n → Fin n') (cs : List (SubstChunk n))
    (e : Fin n' → V) :
    evalChunksPairV (cs.map (reparam g)) e = evalChunksPairV cs (fun i => e (g i)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [reparam, evalChunksPairV, ih]

lemma evalChunks_one {n : ℕ} (t : ℕ) (e : Fin n → V) :
    evalChunksPairV [SubstChunk.const t] e = ((t : V), 1) := by
  simp [evalChunksPairV]

lemma evalChunks_un {n : ℕ} (t : ℕ) (cs : List (SubstChunk n)) (e : Fin n → V) :
    evalChunksPairV (SubstChunk.const t :: cs) e =
      ((t : V) + 32 * (evalChunksPairV cs e).1, 1 + (evalChunksPairV cs e).2) := rfl

lemma evalChunks_bin {n : ℕ} (t : ℕ) (xs ys : List (SubstChunk n)) (e : Fin n → V) :
    evalChunksPairV (SubstChunk.const t :: (xs ++ ys)) e =
      ((t : V) + 32 * ((evalChunksPairV xs e).1 +
          Exp.exp (5 * (evalChunksPairV xs e).2) * (evalChunksPairV ys e).1),
        1 + (evalChunksPairV xs e).2 + (evalChunksPairV ys e).2) := by
  rw [evalChunks_un, (evalChunksPairV_append xs ys e).1, (evalChunksPairV_append xs ys e).2,
    add_assoc]

/-! ### Blocks of the records of a builder -/

/-- The arrays `tF`, `fF` hold the records of the builder `B`, its term records moved by `N`, and
every free-variable record has a parse block for the numeral `e p` in its place. -/
structure SkelCtx (B : DAGBuilder) {n : ℕ} (e : Fin n → V) (tF fF : V → V → V) (nT nF N : V) :
    Prop where
  nT_le : N + ((B.terms.length : ℕ) : V) ≤ nT
  nF_le : ((B.forms.length : ℕ) : V) ≤ nF
  tT : ∀ j (hj : j < B.terms.length), B.terms[j].tag ≠ 3 →
    tF (N + (j : V)) 0 = ((B.terms[j].tag : ℕ) : V)
  tBv : ∀ j (hj : j < B.terms.length), B.terms[j].tag = 2 →
    tF (N + (j : V)) 1 = ((B.terms[j].a1 : ℕ) : V)
  tBin : ∀ j (hj : j < B.terms.length), B.terms[j].tag = 4 ∨ B.terms[j].tag = 5 →
    tF (N + (j : V)) 1 = N + ((B.terms[j].a1 : ℕ) : V) ∧
    tF (N + (j : V)) 2 = N + ((B.terms[j].a2 : ℕ) : V)
  leaf : ∀ j (hj : j < B.terms.length), B.terms[j].tag = 3 →
    ∃ cb db ch dh : V, PBlockV tF fF nT nF cb db ch dh
      (evalChunksPairV (if hp : B.terms[j].a1 < n then [SubstChunk.param ⟨B.terms[j].a1, hp⟩]
        else [SubstChunk.const TOK_ZERO]) e).2
      (evalChunksPairV (if hp : B.terms[j].a1 < n then [SubstChunk.param ⟨B.terms[j].a1, hp⟩]
        else [SubstChunk.const TOK_ZERO]) e).1 (N + (j : V)) 0
  fT : ∀ i (hi : i < B.forms.length), fF (i : V) 0 = ((B.forms[i].tag : ℕ) : V)
  fAtom : ∀ i (hi : i < B.forms.length), 2 ≤ B.forms[i].tag → B.forms[i].tag ≤ 5 →
    fF (i : V) 1 = N + ((B.forms[i].a1 : ℕ) : V) ∧ fF (i : V) 2 = N + ((B.forms[i].a2 : ℕ) : V)
  fOther : ∀ i (hi : i < B.forms.length), 6 ≤ B.forms[i].tag →
    fF (i : V) 1 = ((B.forms[i].a1 : ℕ) : V) ∧ fF (i : V) 2 = ((B.forms[i].a2 : ℕ) : V)

section

variable {B : DAGBuilder} {n : ℕ} {e : Fin n → V} {tF fF : V → V → V} {nT nF N : V}

lemma SkelCtx.tnode (h : SkelCtx B e tF fF nT nF N) {j : ℕ} (hj : j < B.terms.length) :
    N + (j : V) < nT := by
  have hlt : (j : V) < ((B.terms.length : ℕ) : V) := by exact_mod_cast hj
  exact lt_of_lt_of_le (by simpa using hlt) h.nT_le

lemma SkelCtx.fnode (h : SkelCtx B e tF fF nT nF N) {i : ℕ} (hi : i < B.forms.length) :
    (i : V) < nF := by
  have hlt : (i : V) < ((B.forms.length : ℕ) : V) := by exact_mod_cast hi
  exact lt_of_lt_of_le hlt h.nF_le

/-- The block of a bound variable. -/
theorem SkelCtx.bvar_block (h : SkelCtx B e tF fF nT nF N) {K : ℕ}
    (hchain : ∀ x ≤ K, ∃ j, ∃ hj : j < B.terms.length,
      B.terms[j].tag = 2 ∧ B.terms[j].a1 = x) :
    ∀ (x : ℕ), x ≤ K → ∀ (j : ℕ) (hj : j < B.terms.length),
      B.terms[j].tag = 2 → B.terms[j].a1 = x →
      ∃ cb db ch dh : V, PBlockV tF fF nT nF cb db ch dh
        (evalChunksPairV ((toksOfBvar x).map (SubstChunk.const (n := n))) e).2
        (evalChunksPairV ((toksOfBvar x).map (SubstChunk.const (n := n))) e).1 (N + (j : V)) 0
  | 0, _, j, hj, ht, ha => by
    have h0 : tF (N + (j : V)) 0 = 2 := by rw [h.tT j hj (by omega), ht]; norm_num
    have h1 : tF (N + (j : V)) 1 = 0 := by rw [h.tBv j hj ht, ha]; norm_num
    have hE : (toksOfBvar 0).map (SubstChunk.const (n := n)) = [SubstChunk.const TOK_BVAR0] := rfl
    rw [hE, evalChunks_one]
    exact PBlockV.leaf (Or.inl ⟨rfl, h.tnode hj,
      Or.inr (Or.inr ⟨by norm_num [TOK_BVAR0], h0, h1⟩)⟩)
  | x + 1, hx, j, hj, ht, ha => by
    obtain ⟨j', hj', ht', ha'⟩ := hchain x (by omega)
    obtain ⟨cb1, db1, ch1, dh1, hb1⟩ := SkelCtx.bvar_block h hchain x (by omega) j' hj' ht' ha'
    have hE : (toksOfBvar (x + 1)).map (SubstChunk.const (n := n)) =
        SubstChunk.const TOK_BVARS :: (toksOfBvar x).map SubstChunk.const := rfl
    rw [hE, evalChunks_un]
    exact PBlockV.unary hb1 (Or.inl ⟨rfl, h.tnode hj, by norm_num [TOK_BVARS], rfl,
      by rw [h.tT j hj (by omega), ht]; norm_num, h.tnode hj',
      by rw [h.tT j' hj' (by omega), ht']; norm_num,
      by rw [h.tBv j hj ht, h.tBv j' hj' ht', ha, ha']; exact Nat.cast_succ x⟩)

/-- Every term record has a parse block whose code is the value of its chunk list. -/
theorem SkelCtx.term_block {restrict : Bool} (h : SkelCtx B e tF fF nT nF N)
    (hV : B.Valid restrict) {K : ℕ}
    (hchain : ∀ x ≤ K, ∃ j, ∃ hj : j < B.terms.length,
      B.terms[j].tag = 2 ∧ B.terms[j].a1 = x) :
    ∀ (i : ℕ) (hi : i < B.terms.length) (bv : ℕ), bv ≤ K → B.terms[i].minBv ≤ bv →
      ∃ cb db ch dh : V, PBlockV tF fF nT nF cb db ch dh
        (evalChunksPairV (chunksT n (decodeTerm B.terms bv i)) e).2
        (evalChunksPairV (chunksT n (decodeTerm B.terms bv i)) e).1 (N + (i : V)) 0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi bv hbK hmb
    have hok := hV.termOk i hi
    rw [termRecOk, List.getElem?_eq_getElem hi] at hok; dsimp only at hok
    have bin : ∀ tok : ℕ, tok = 3 ∨ tok = 4 → B.terms[i].tag = tok + 1 →
        ∀ (h1 : B.terms[i].a1 < i) (h2 : B.terms[i].a2 < i),
        (B.terms[B.terms[i].a1]'(lt_trans h1 hi)).minBv ≤ bv →
        (B.terms[B.terms[i].a2]'(lt_trans h2 hi)).minBv ≤ bv →
        ∃ cb db ch dh : V, PBlockV tF fF nT nF cb db ch dh
          (1 + (evalChunksPairV (chunksT n (decodeTerm B.terms bv B.terms[i].a1)) e).2 +
            (evalChunksPairV (chunksT n (decodeTerm B.terms bv B.terms[i].a2)) e).2)
          ((tok : V) + 32 * ((evalChunksPairV (chunksT n (decodeTerm B.terms bv B.terms[i].a1)) e).1 +
            Exp.exp (5 * (evalChunksPairV (chunksT n (decodeTerm B.terms bv B.terms[i].a1)) e).2) *
              (evalChunksPairV (chunksT n (decodeTerm B.terms bv B.terms[i].a2)) e).1))
          (N + (i : V)) 0 := by
      intro tok htok htag h1 h2 hm1 hm2
      obtain ⟨cb1, db1, ch1, dh1, hb1⟩ := ih _ h1 (lt_trans h1 hi) bv hbK hm1
      obtain ⟨cb2, db2, ch2, dh2, hb2⟩ := ih _ h2 (lt_trans h2 hi) bv hbK hm2
      have hc := h.tBin i hi (by omega)
      exact PBlockV.binary hb1 hb2 (Or.inl ⟨rfl, h.tnode hi,
        by rcases htok with rfl | rfl <;> simp, rfl, rfl,
        by rw [h.tT i hi (by omega), htag, Nat.cast_add, Nat.cast_one], hc.1, hc.2⟩)
    rcases ht : B.terms[i].tag with _ | _ | _ | _ | _ | _ | _
    · have ht' : B.terms[i].tag = 0 := ht
      rw [decodeTerm_some (List.getElem?_eq_getElem hi)]; simp only [ht']
      rw [chunksT_zero, evalChunks_one]
      exact PBlockV.leaf (Or.inl ⟨rfl, h.tnode hi,
        Or.inl ⟨by norm_num [TOK_ZERO], by rw [h.tT i hi (by omega), ht']; norm_num⟩⟩)
    · have ht' : B.terms[i].tag = 1 := ht
      rw [decodeTerm_some (List.getElem?_eq_getElem hi)]; simp only [ht']
      rw [chunksT_one, evalChunks_one]
      exact PBlockV.leaf (Or.inl ⟨rfl, h.tnode hi,
        Or.inr (Or.inl ⟨by norm_num [TOK_ONE], by rw [h.tT i hi (by omega), ht']; norm_num⟩)⟩)
    · have ht' : B.terms[i].tag = 2 := ht
      simp only [ht', Bool.and_eq_true, beq_iff_eq] at hok
      have hlt : B.terms[i].a1 < bv := by have := hok.1.2; omega
      rw [decodeTerm_some (List.getElem?_eq_getElem hi)]; simp only [ht']
      rw [dite_eq_left hlt, chunksT_bvar]
      exact h.bvar_block hchain _ (by omega) i hi ht' rfl
    · have ht' : B.terms[i].tag = 3 := ht
      rw [decodeTerm_some (List.getElem?_eq_getElem hi)]; simp only [ht']
      rw [chunksT_fvar]
      exact h.leaf i hi ht'
    · have ht' : B.terms[i].tag = 4 := ht
      simp only [ht', Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨h1, h2⟩, hm⟩ := hok
      rw [List.getElem?_eq_getElem (lt_trans h1 hi), List.getElem?_eq_getElem (lt_trans h2 hi)]
        at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      rw [decodeTerm_some (List.getElem?_eq_getElem hi)]; simp only [ht']
      rw [dite_eq_left h1, dite_eq_left h2, chunksT_add, evalChunks_bin]
      exact bin TOK_ADD (Or.inl rfl) ht' h1 h2 ((le_max_left _ _).trans (hm.1.ge.trans hmb))
        ((le_max_right _ _).trans (hm.1.ge.trans hmb))
    · have ht' : B.terms[i].tag = 5 := ht
      simp only [ht', Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨h1, h2⟩, hm⟩ := hok
      rw [List.getElem?_eq_getElem (lt_trans h1 hi), List.getElem?_eq_getElem (lt_trans h2 hi)]
        at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      rw [decodeTerm_some (List.getElem?_eq_getElem hi)]; simp only [ht']
      rw [dite_eq_left h1, dite_eq_left h2, chunksT_mul, evalChunks_bin]
      exact bin TOK_MUL (Or.inr rfl) ht' h1 h2 ((le_max_left _ _).trans (hm.1.ge.trans hmb))
        ((le_max_right _ _).trans (hm.1.ge.trans hmb))
    · exact absurd hok (by simp [ht])

/-- Every formula record has a parse block whose code is the value of its chunk list. -/
theorem SkelCtx.form_block {restrict : Bool} (h : SkelCtx B e tF fF nT nF N)
    (hV : B.Valid restrict) (hbvB : B.bvBound 0)
    (hchain : ∀ x ≤ B.forms.length, ∃ j, ∃ hj : j < B.terms.length,
      B.terms[j].tag = 2 ∧ B.terms[j].a1 = x) :
    ∀ (i : ℕ) (hi : i < B.forms.length),
      ∃ cb db ch dh : V, PBlockV tF fF nT nF cb db ch dh
        (evalChunksPairV (chunksF n (decodeForm B.terms B.forms i B.forms[i].bv)) e).2
        (evalChunksPairV (chunksF n (decodeForm B.terms B.forms i B.forms[i].bv)) e).1
        (i : V) 1 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hok := hV.formOk i hi
    rw [formStructOkRelaxed, List.getElem?_eq_getElem hi] at hok; dsimp only at hok
    have hbv : B.forms[i].bv ≤ B.forms.length := by simpa using hbvB i hi
    have hT := h.term_block hV hchain
    have atom : ∀ tok : ℕ, B.forms[i].tag + 7 = tok → 2 ≤ B.forms[i].tag → B.forms[i].tag ≤ 5 →
        ∀ (h1 : B.forms[i].a1 < B.terms.length) (h2 : B.forms[i].a2 < B.terms.length),
        B.terms[B.forms[i].a1].minBv ≤ B.forms[i].bv →
        B.terms[B.forms[i].a2].minBv ≤ B.forms[i].bv →
        ∃ cb db ch dh : V, PBlockV tF fF nT nF cb db ch dh
          (1 + (evalChunksPairV (chunksT n (decodeTerm B.terms B.forms[i].bv B.forms[i].a1)) e).2 +
            (evalChunksPairV (chunksT n (decodeTerm B.terms B.forms[i].bv B.forms[i].a2)) e).2)
          ((tok : V) + 32 *
            ((evalChunksPairV (chunksT n (decodeTerm B.terms B.forms[i].bv B.forms[i].a1)) e).1 +
              Exp.exp (5 *
                (evalChunksPairV (chunksT n (decodeTerm B.terms B.forms[i].bv B.forms[i].a1)) e).2) *
              (evalChunksPairV (chunksT n (decodeTerm B.terms B.forms[i].bv B.forms[i].a2)) e).1))
          (i : V) 1 := by
      intro tok htok hl hu h1 h2 hm1 hm2
      obtain ⟨cb1, db1, ch1, dh1, hb1⟩ := hT _ h1 _ hbv hm1
      obtain ⟨cb2, db2, ch2, dh2, hb2⟩ := hT _ h2 _ hbv hm2
      have hc := h.fAtom i hi hl hu
      have ht4 : tok = 9 ∨ tok = 10 ∨ tok = 11 ∨ tok = 12 := by omega
      exact PBlockV.binary hb1 hb2 (Or.inr ⟨rfl, h.fnode hi,
        by rw [h.fT i hi, ← htok, Nat.cast_add, Nat.cast_ofNat], hc.1, hc.2,
        Or.inl ⟨by rcases ht4 with rfl | rfl | rfl | rfl <;> simp, rfl, rfl⟩⟩)
    have conn : ∀ tok : ℕ, B.forms[i].tag + 7 = tok → tok = 13 ∨ tok = 14 →
        ∀ (h1 : B.forms[i].a1 < i) (h2 : B.forms[i].a2 < i),
        (B.forms[B.forms[i].a1]'(lt_trans h1 hi)).bv = B.forms[i].bv →
        (B.forms[B.forms[i].a2]'(lt_trans h2 hi)).bv = B.forms[i].bv →
        ∃ cb db ch dh : V, PBlockV tF fF nT nF cb db ch dh
          (1 + (evalChunksPairV (chunksF n
              (decodeForm B.terms B.forms B.forms[i].a1 B.forms[i].bv)) e).2 +
            (evalChunksPairV (chunksF n
              (decodeForm B.terms B.forms B.forms[i].a2 B.forms[i].bv)) e).2)
          ((tok : V) + 32 *
            ((evalChunksPairV (chunksF n
                (decodeForm B.terms B.forms B.forms[i].a1 B.forms[i].bv)) e).1 +
              Exp.exp (5 * (evalChunksPairV (chunksF n
                (decodeForm B.terms B.forms B.forms[i].a1 B.forms[i].bv)) e).2) *
              (evalChunksPairV (chunksF n
                (decodeForm B.terms B.forms B.forms[i].a2 B.forms[i].bv)) e).1))
          (i : V) 1 := by
      intro tok htok h13 h1 h2 e1 e2
      obtain ⟨cb1, db1, ch1, dh1, hb1⟩ := ih _ h1 (lt_trans h1 hi)
      obtain ⟨cb2, db2, ch2, dh2, hb2⟩ := ih _ h2 (lt_trans h2 hi)
      rw [e1] at hb1; rw [e2] at hb2
      have hc := h.fOther i hi (by omega)
      exact PBlockV.binary hb1 hb2 (Or.inr ⟨rfl, h.fnode hi,
        by rw [h.fT i hi, ← htok, Nat.cast_add, Nat.cast_ofNat], hc.1, hc.2,
        Or.inr ⟨by rcases h13 with rfl | rfl <;> simp, rfl, rfl⟩⟩)
    have quant : ∀ tok : ℕ, B.forms[i].tag + 7 = tok → tok = 15 ∨ tok = 16 →
        ∀ (h1 : B.forms[i].a1 < i),
        (B.forms[B.forms[i].a1]'(lt_trans h1 hi)).bv = B.forms[i].bv + 1 →
        ∃ cb db ch dh : V, PBlockV tF fF nT nF cb db ch dh
          (1 + (evalChunksPairV (chunksF n
              (decodeForm B.terms B.forms B.forms[i].a1 (B.forms[i].bv + 1))) e).2)
          ((tok : V) + 32 * (evalChunksPairV (chunksF n
              (decodeForm B.terms B.forms B.forms[i].a1 (B.forms[i].bv + 1))) e).1)
          (i : V) 1 := by
      intro tok htok h15 h1 e1
      obtain ⟨cb1, db1, ch1, dh1, hb1⟩ := ih _ h1 (lt_trans h1 hi)
      rw [e1] at hb1
      exact PBlockV.unary hb1 (Or.inr ⟨rfl, h.fnode hi,
        by rcases h15 with rfl | rfl <;> simp, rfl,
        by rw [h.fT i hi, ← htok, Nat.cast_add, Nat.cast_ofNat], (h.fOther i hi (by omega)).1⟩)
    rcases ht : B.forms[i].tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · have ht' : B.forms[i].tag = 0 := ht
      rw [decodeForm_some (List.getElem?_eq_getElem hi)]; simp only [ht']
      rw [chunksF_verum, evalChunks_one]
      exact PBlockV.leaf (Or.inr ⟨rfl, h.fnode hi,
        Or.inl ⟨by norm_num [TOK_VERUM], by rw [h.fT i hi, ht']; norm_num⟩⟩)
    · have ht' : B.forms[i].tag = 1 := ht
      rw [decodeForm_some (List.getElem?_eq_getElem hi)]; simp only [ht']
      rw [chunksF_falsum, evalChunks_one]
      exact PBlockV.leaf (Or.inr ⟨rfl, h.fnode hi,
        Or.inr ⟨by norm_num [TOK_FALSUM], by rw [h.fT i hi, ht']; norm_num⟩⟩)
    · have ht' : B.forms[i].tag = 2 := ht
      simp only [ht', Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨-, ⟨⟨⟨h1, h2⟩, -⟩, -⟩, hm⟩ := hok
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      rw [decodeForm_some (List.getElem?_eq_getElem hi)]; simp only [ht']
      rw [chunksF_eq, evalChunks_bin]
      exact atom TOK_EQ (by simp [ht', TOK_EQ]) (by omega) (by omega) h1 h2 hm.1 hm.2
    · have ht' : B.forms[i].tag = 3 := ht
      simp only [ht', Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨-, ⟨⟨⟨h1, h2⟩, -⟩, -⟩, hm⟩ := hok
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      rw [decodeForm_some (List.getElem?_eq_getElem hi)]; simp only [ht']
      rw [chunksF_neq, evalChunks_bin]
      exact atom TOK_NEQ (by simp [ht', TOK_NEQ]) (by omega) (by omega) h1 h2 hm.1 hm.2
    · have ht' : B.forms[i].tag = 4 := ht
      simp only [ht', Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨-, ⟨⟨⟨h1, h2⟩, -⟩, -⟩, hm⟩ := hok
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      rw [decodeForm_some (List.getElem?_eq_getElem hi)]; simp only [ht']
      rw [chunksF_lt, evalChunks_bin]
      exact atom TOK_LT (by simp [ht', TOK_LT]) (by omega) (by omega) h1 h2 hm.1 hm.2
    · have ht' : B.forms[i].tag = 5 := ht
      simp only [ht', Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨-, ⟨⟨⟨h1, h2⟩, -⟩, -⟩, hm⟩ := hok
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      rw [decodeForm_some (List.getElem?_eq_getElem hi)]; simp only [ht']
      rw [chunksF_nlt, evalChunks_bin]
      exact atom TOK_NLT (by simp [ht', TOK_NLT]) (by omega) (by omega) h1 h2 hm.1 hm.2
    · have ht' : B.forms[i].tag = 6 := ht
      simp only [ht', Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨-, ⟨h1, h2⟩, hm⟩ := hok
      rw [List.getElem?_eq_getElem (lt_trans h1 hi), List.getElem?_eq_getElem (lt_trans h2 hi)]
        at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      rw [decodeForm_some (List.getElem?_eq_getElem hi)]; simp only [ht']
      rw [dite_eq_left h1, dite_eq_left h2, chunksF_and, evalChunks_bin]
      exact conn TOK_AND (by simp [ht', TOK_AND]) (Or.inl rfl) h1 h2 hm.1.1.1 hm.1.1.2
    · have ht' : B.forms[i].tag = 7 := ht
      simp only [ht', Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨-, ⟨h1, h2⟩, hm⟩ := hok
      rw [List.getElem?_eq_getElem (lt_trans h1 hi), List.getElem?_eq_getElem (lt_trans h2 hi)]
        at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      rw [decodeForm_some (List.getElem?_eq_getElem hi)]; simp only [ht']
      rw [dite_eq_left h1, dite_eq_left h2, chunksF_or, evalChunks_bin]
      exact conn TOK_OR (by simp [ht', TOK_OR]) (Or.inr rfl) h1 h2 hm.1.1.1 hm.1.1.2
    · have ht' : B.forms[i].tag = 8 := ht
      simp only [ht', Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨-, ⟨h1, -⟩, hm⟩ := hok
      rw [List.getElem?_eq_getElem (lt_trans h1 hi)] at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      rw [decodeForm_some (List.getElem?_eq_getElem hi)]; simp only [ht']
      rw [dite_eq_left h1, chunksF_all, evalChunks_un]
      exact quant TOK_ALL (by simp [ht', TOK_ALL]) (Or.inl rfl) h1 hm.1
    · have ht' : B.forms[i].tag = 9 := ht
      simp only [ht', Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨-, ⟨h1, -⟩, hm⟩ := hok
      rw [List.getElem?_eq_getElem (lt_trans h1 hi)] at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      rw [decodeForm_some (List.getElem?_eq_getElem hi)]; simp only [ht']
      rw [dite_eq_left h1, chunksF_ex, evalChunks_un]
      exact quant TOK_EXS (by simp [ht', TOK_EXS]) (Or.inr rfl) h1 hm.1
    · exact absurd hok (by simp [ht])

end

/-! ### The code of the conclusion -/

/-- The chunk value of the skeleton of `∀¹ θ 🡒 θ`, with `v` for the instantiated variable and
`e` for the parameters, is the code of the instance. -/
theorem concl_code {m : ℕ} (θ : ArithmeticSemisentence (m + 1)) (v : V) (e : Fin m → V) :
    (evalChunksPairV (chunksF (m + 1) (skelQ (m + 1) 0 ▹ ((Rew.bShift ▹ (∀¹ θ)) 🡒 θ)))
        (v :> e)).1 =
      codeImpV (substBnumVecV (∀¹ θ) e) (substBnumVecV θ (v :> e)) := by
  have hS : (skelQ (m + 1) 0).comp (Rew.bShift : Rew ℒₒᵣ Empty m Empty (m + 1)) =
      skelF (fun i : Fin m => i.val + 1) 0 := by
    ext x
    · simp [Rew.comp_app, skelQ, skelF]
    · exact Empty.elim x
  have hQ : skelF (fun i : Fin (m + 1) => i.val) 0 = skelQ (m + 1) 0 := rfl
  have hform : skelQ (m + 1) 0 ▹ ((Rew.bShift ▹ (∀¹ θ)) 🡒 θ) =
      (skelF (fun i : Fin m => i.val + 1) 0 ▹ (∼(∀¹ θ))) ⋎
        (skelF (fun i : Fin (m + 1) => i.val) 0 ▹ θ) := by
    rw [← hS, TransitiveRewriting.comp_app, hQ]
    change skelQ (m + 1) 0 ▹ (∼(Rew.bShift ▹ (∀¹ θ)) ⋎ θ) = _
    simp
  have hmap : ∀ l : List (SubstChunk m),
      (evalChunksPairV (l.map flipChunk) e).2 = (evalChunksPairV l e).2 := by
    intro l; induction l with
    | nil => rfl
    | cons c cs ih => cases c <;> simp [flipChunk, evalChunksPairV, ih]
  have hsucc : (fun i : Fin m => (v :> e) (Fin.succ i)) = e := by funext i; simp
  have hA : evalChunksPairV (chunksF (m + 1) (skelF (fun i : Fin m => i.val + 1) 0 ▹ (∼(∀¹ θ))))
      (v :> e) = evalChunksPairV (chunksOfForm m 0 (∼(∀¹ θ))) e :=
    (congrArg (fun cs => evalChunksPairV cs (v :> e))
      (chunksF_skelF (fun i : Fin m => i.val + 1) Fin.succ (fun i => by simp) 0 (∼(∀¹ θ)))).trans
      ((evalChunksPairV_reparam Fin.succ _ (v :> e)).trans (by rw [hsucc]))
  have hB : evalChunksPairV (chunksF (m + 1) (skelF (fun i : Fin (m + 1) => i.val) 0 ▹ θ))
      (v :> e) = evalChunksPairV (chunksOfForm (m + 1) 0 θ) (v :> e) :=
    (congrArg (fun cs => evalChunksPairV cs (v :> e))
      (chunksF_skelF (fun i : Fin (m + 1) => i.val) id (fun _ => rfl) 0 θ)).trans
      (evalChunksPairV_reparam id _ (v :> e))
  have h1 : (evalChunksPairV (chunksOfForm m 0 (∼(∀¹ θ))) e).1 =
      base32DualV (substBnumVecV (∀¹ θ) e) := (substBnumVecV_neg (∀¹ θ) e).symm
  have h2 : (evalChunksPairV (chunksOfForm m 0 (∼(∀¹ θ))) e).2 = substBnumVecLenV (∀¹ θ) e := by
    rw [chunksOfForm_neg]; exact hmap _
  rw [hform, chunksF_or, evalChunks_bin, hA, hB, h1, h2, ← base32PowV_substBnumVecV]
  simp only [codeImpV, TOK_OR, Nat.cast_ofNat]
  rfl

end SOA.Logic.ArithPA
