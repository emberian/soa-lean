import SOA.Solomonoff.Tactic
import Mathlib.Data.List.Dedup

set_option autoImplicit false

/-!
# Sentences, finite propositional worlds, and primitive recursive traders

A trader produces a finite portfolio on each date. Its share counts are continuous
expressions in the price history through that date. All holdings are self-financing.
-/

namespace SOA.Agency.LogicalInduction

open Encodable Denumerable
open Nat.Partrec (Code)

@[instance_reducible] private def retractCoding {α : Type} (pack : α → ℕ) (unpack : ℕ → α)
    (hk : ∀ a, unpack (pack a) = a) (hp : Primrec fun n => pack (unpack n)) : Primcodable α :=
  let e : Encodable α := ⟨pack, fun n => some (unpack n), fun a => congrArg some (hk a)⟩
  { __ := e, prim := Nat.Primrec.succ.comp (Primrec.nat_iff.mp hp) }

/-- Finite Boolean formulas over the given atom language. -/
inductive Sent (Atom : Type)
  | atom : Atom → Sent Atom
  | bot
  | not : Sent Atom → Sent Atom
  | and : Sent Atom → Sent Atom → Sent Atom
  | or : Sent Atom → Sent Atom → Sent Atom
  | imp : Sent Atom → Sent Atom → Sent Atom
  deriving DecidableEq, Inhabited

namespace Sent

variable {Atom : Type}

/-- Structural interpretation of Boolean formulas. -/
def eval (w : Atom → Bool) : Sent Atom → Bool
  | .atom a => w a
  | .bot => false
  | .not s => !(s.eval w)
  | .and s t => s.eval w && t.eval w
  | .or s t => s.eval w || t.eval w
  | .imp s t => !(s.eval w) || t.eval w

/-- Atom occurrences in left-to-right order. -/
def atoms : Sent Atom → List Atom
  | .atom a => [a]
  | .bot => []
  | .not s => s.atoms
  | .and s t | .or s t | .imp s t => s.atoms ++ t.atoms

theorem eval_congr {w v : Atom → Bool} (s : Sent Atom) (h : ∀ a ∈ s.atoms, w a = v a) :
    s.eval w = s.eval v := by
  induction s with
  | atom a => exact h a (by simp [atoms])
  | bot => rfl
  | not s ih => simp [eval, ih h]
  | and s t hs ht | or s t hs ht | imp s t hs ht =>
    simp only [atoms, List.mem_append] at h
    simp [eval, hs (fun a ha => h a (.inl ha)), ht (fun a ha => h a (.inr ha))]

variable [Primcodable Atom]

def toCode : Sent Atom → Code
  | .atom a => .comp .left (ofNat Code (encode a))
  | .bot => .zero
  | .not s => .rfind' s.toCode
  | .and s t => .pair s.toCode t.toCode
  | .or s t => .comp s.toCode t.toCode
  | .imp s t => .prec s.toCode t.toCode

private theorem toCode_ne_left (s : Sent Atom) : s.toCode ≠ .left := by cases s <;> simp [toCode]

def ofCode (c : Code) : Sent Atom :=
  c.recOn bot bot bot bot (fun _ _ => and)
    (fun l r s t => if encode l = encode Code.left then (((decode (α := Atom) (encode r))).map atom).getD bot else or s t)
    (fun _ _ => imp) (fun _ => not)

@[simp] theorem ofCode_toCode (s : Sent Atom) : ofCode s.toCode = s := by
  induction s <;> simp_all [ofCode, toCode, toCode_ne_left]

/-- Structural recursion over a formula can be computed by recursion over its Gödel code. -/
private theorem primrec_normalize : Primrec (fun c : Code => (ofCode (Atom := Atom) c).toCode) := by
  let f (c : Code) : Code := c.recOn Code.zero Code.zero Code.zero Code.zero (fun _ _ => Code.pair)
    (fun l r s t => if encode l = encode Code.left then
      (((decode (α := Atom) (encode r))).map (fun a => Code.comp .left (ofNat Code (encode a)))).getD .zero
      else Code.comp s t) (fun _ _ => Code.prec) (fun _ => Code.rfind')
  have hf : Primrec f := by
    apply Code.primrec_recOn Primrec.id <;> primrec_tac
  apply hf.of_eq
  intro c
  induction c with
  | comp l r hl hr =>
    by_cases h : l = .left
    · cases he : (decode (α := Atom) (encode r)) <;> simp [f, ofCode, h, he, toCode]
    · simpa [f, ofCode, h, toCode] using congrArg₂ Code.comp hl hr
  | _ => simp_all [f, ofCode, toCode]

instance : Primcodable (Sent Atom) :=
  retractCoding (fun s => encode s.toCode) (fun n => ofCode (ofNat Code n))
    (by simp) (Primrec.encode.comp (primrec_normalize.comp (Primrec.ofNat Code)))

theorem primrec_toCode : Primrec (toCode (Atom := Atom)) :=
  Primrec.encode_iff.mp Primrec.encode

theorem primrec_atom : Primrec (atom (Atom := Atom)) := by
  apply Primrec.encode_iff.mp
  change Primrec fun a : Atom => encode (Code.comp .left (ofNat Code (encode a)))
  primrec_tac

theorem primrec_not : Primrec (not (Atom := Atom)) := by
  apply Primrec.encode_iff.mp
  exact Primrec.encode.comp (Code.primrec_rfind'.comp primrec_toCode)

theorem primrec_and : Primrec₂ (and (Atom := Atom)) := by
  apply Primrec₂.encode_iff.mp
  exact (Primrec.encode.comp (Code.primrec₂_pair.comp (primrec_toCode.comp Primrec.fst)
    (primrec_toCode.comp Primrec.snd))).to₂

theorem primrec_or : Primrec₂ (or (Atom := Atom)) := by
  apply Primrec₂.encode_iff.mp
  exact (Primrec.encode.comp (Code.primrec₂_comp.comp (primrec_toCode.comp Primrec.fst)
    (primrec_toCode.comp Primrec.snd))).to₂

theorem primrec_imp : Primrec₂ (imp (Atom := Atom)) := by
  apply Primrec₂.encode_iff.mp
  exact (Primrec.encode.comp (Code.primrec₂_prec.comp (primrec_toCode.comp Primrec.fst)
    (primrec_toCode.comp Primrec.snd))).to₂

/-- Fold over a Boolean formula, with an external parameter available at each node. -/
def fold {Y : Type} (a : Atom → Y) (b : Y) (n : Y → Y) (d o i : Y → Y → Y) :
    Sent Atom → Y
  | .atom v => a v
  | .bot => b
  | .not s => n (fold a b n d o i s)
  | .and s t => d (fold a b n d o i s) (fold a b n d o i t)
  | .or s t => o (fold a b n d o i s) (fold a b n d o i t)
  | .imp s t => i (fold a b n d o i s) (fold a b n d o i t)

theorem primrec_fold {X Y : Type} [Primcodable X] [Primcodable Y] {s : X → Sent Atom}
    (hs : Primrec s) {a : X → Atom → Y} (ha : Primrec₂ a) (b : Y) {n : Y → Y}
    (hn : Primrec n) {d o i : Y → Y → Y} (hd : Primrec₂ d) (ho : Primrec₂ o)
    (hi : Primrec₂ i) : Primrec fun x => fold (a x) b n d o i (s x) := by
  let F (x : X) (c : Code) : Y := c.recOn b b b b (fun _ _ => d)
    (fun l r u v => if encode l = encode Code.left then
      ((decode (α := Atom) (encode r)).map (a x)).getD b else o u v)
    (fun _ _ => i) (fun _ => n)
  have hF : Primrec fun x => F x (s x).toCode := by
    apply Code.primrec_recOn (primrec_toCode.comp hs) <;> primrec_tac
  apply hF.of_eq
  intro x
  generalize s x = φ
  induction φ <;> simp_all [fold, F, toCode, toCode_ne_left]

theorem primrec_atoms : Primrec (atoms (Atom := Atom)) := by
  have h := primrec_fold (s := id (α := Sent Atom)) Primrec.id
    (a := fun _ a => [a]) (by primrec_tac) ([] : List Atom)
    (n := id) Primrec.id (d := (· ++ ·)) Primrec.list_append
    (o := (· ++ ·)) Primrec.list_append (i := (· ++ ·)) Primrec.list_append
  apply h.of_eq
  intro s
  induction s <;> simp_all [atoms, fold]

theorem primrec_eval {X : Type} [Primcodable X] {s : X → Sent Atom} (hs : Primrec s)
    {w : X → Atom → Bool} (hw : Primrec₂ w) : Primrec fun x => (s x).eval (w x) := by
  have h := primrec_fold hs hw false (n := Bool.not) (by primrec_tac)
    (d := (· && ·)) (by primrec_tac) (o := (· || ·)) (by primrec_tac)
    (i := fun a b => !a || b) (by primrec_tac)
  apply h.of_eq
  intro x
  generalize s x = φ
  induction φ <;> simp_all [eval, fold]

end Sent

/-- Codes for precisely the primitive recursive unary functions. -/
inductive PrimCode
  | zero | succ | left | right
  | pair : PrimCode → PrimCode → PrimCode
  | comp : PrimCode → PrimCode → PrimCode
  | prec : PrimCode → PrimCode → PrimCode
  deriving DecidableEq, Inhabited

namespace PrimCode

def toCode : PrimCode → Code
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .pair f g => .pair f.toCode g.toCode
  | .comp f g => .comp f.toCode g.toCode
  | .prec f g => .prec f.toCode g.toCode

def ofCode (c : Code) : PrimCode :=
  c.recOn zero succ left right (fun _ _ => pair) (fun _ _ => comp) (fun _ _ => prec)
    (fun _ _ => zero)

@[simp] theorem ofCode_toCode (c : PrimCode) : ofCode c.toCode = c := by
  induction c <;> simp_all [ofCode, toCode]

private theorem primrec_normalize : Primrec fun c : Code => (ofCode c).toCode := by
  let f (c : Code) : Code := c.recOn Code.zero Code.succ Code.left Code.right (fun _ _ => Code.pair)
    (fun _ _ => Code.comp) (fun _ _ => Code.prec) (fun _ _ => Code.zero)
  have hf : Primrec f := by apply Code.primrec_recOn Primrec.id <;> primrec_tac
  exact hf.of_eq fun c => by induction c <;> simp_all [f, ofCode, toCode]

instance : Primcodable PrimCode :=
  retractCoding (fun c => encode c.toCode) (fun n => ofCode (ofNat Code n))
    (by simp) (Primrec.encode.comp (primrec_normalize.comp (Primrec.ofNat Code)))

theorem primrec_toCode : Primrec toCode := Primrec.encode_iff.mp Primrec.encode

end PrimCode

/-- Total evaluation; each use of primitive recursion has a finite input counter. -/
def evalPrim : PrimCode → ℕ → ℕ
  | .zero => fun _ => 0
  | .succ => Nat.succ
  | .left => fun x => x.unpair.1
  | .right => fun x => x.unpair.2
  | .pair f g => fun x => Nat.pair (evalPrim f x) (evalPrim g x)
  | .comp f g => fun x => evalPrim f (evalPrim g x)
  | .prec f g => Nat.unpaired fun a n =>
      n.rec (evalPrim f a) (fun j ih => evalPrim g (Nat.pair a (Nat.pair j ih)))

theorem evalPrim_spec (c : PrimCode) (n : ℕ) : c.toCode.eval n = Part.some (evalPrim c n) := by
  induction c generalizing n with
  | zero | succ | left | right => rfl
  | pair f g hf hg => simp [PrimCode.toCode, Code.eval, hf, hg, evalPrim, Seq.seq]
  | comp f g hf hg =>
    change (g.toCode.eval n).bind (fun x => f.toCode.eval x) = _
    rw [hg, Part.bind_some]
    exact hf _
  | prec f g hf hg =>
    obtain ⟨⟨a, j⟩, rfl⟩ := Nat.pairEquiv.surjective n
    change (Code.prec f.toCode g.toCode).eval (Nat.pair a j) = Part.some (evalPrim (.prec f g) (Nat.pair a j))
    induction j with
    | zero => simpa [PrimCode.toCode, evalPrim] using hf a
    | succ j ih => rw [Code.eval_prec_succ, ih]; simp [Part.bind_eq_bind, hg, evalPrim]

theorem computable_evalPrim : Computable₂ evalPrim :=
  (Code.eval_part.comp (PrimCode.primrec_toCode.comp Primrec.fst).to_comp Computable.snd).of_eq_tot
    fun x => (evalPrim_spec x.1 x.2) ▸ Part.mem_some _

theorem primrec_evalPrim_fixed (c : PrimCode) : Nat.Primrec (evalPrim c) := by
  induction c with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | pair _ _ f g => exact .pair f g
  | comp a b f g => exact Nat.Primrec.comp (f := evalPrim a) (g := evalPrim b) f g
  | prec _ _ f g => exact .prec f g

theorem exists_evalPrim {f : ℕ → ℕ} (hf : Nat.Primrec f) : ∃ c, evalPrim c = f := by
  induction hf with
  | zero => exact ⟨.zero, rfl⟩
  | succ => exact ⟨.succ, rfl⟩
  | left => exact ⟨.left, rfl⟩
  | right => exact ⟨.right, rfl⟩
  | pair _ _ hf hg | comp _ _ hf hg | prec _ _ hf hg =>
    obtain ⟨f, rfl⟩ := hf
    obtain ⟨g, rfl⟩ := hg
    first | exact ⟨.pair f g, rfl⟩ | exact ⟨.comp f g, rfl⟩ | exact ⟨.prec f g, rfl⟩

variable {Atom : Type}

/-- The theorems issued through day `n`, including that day. -/
def cumThms (D : ℕ → List (Sent Atom)) (n : ℕ) : List (Sent Atom) :=
  (List.range (n+1)).flatMap D

theorem mem_cumThms_iff {D : ℕ → List (Sent Atom)} {n : ℕ} {φ : Sent Atom} :
    φ ∈ cumThms D n ↔ ∃ j ≤ n, φ ∈ D j := by simp [cumThms]

/-- A global assignment whose restriction is propositionally consistent on day `n`. -/
def IsWorld (D : ℕ → List (Sent Atom)) (n : ℕ) (w : Atom → Bool) : Prop :=
  ∀ φ ∈ cumThms D n, φ.eval w = true

theorem IsWorld.anti {D : ℕ → List (Sent Atom)} {m n : ℕ} {w : Atom → Bool}
    (hw : IsWorld D n w) (hm : m ≤ n) : IsWorld D m w := by
  intro φ hφ
  obtain ⟨k, hk, hp⟩ := mem_cumThms_iff.mp hφ
  exact hw _ (mem_cumThms_iff.mpr ⟨k, hk.trans hm, hp⟩)

def Consistent (D : ℕ → List (Sent Atom)) : Prop := ∀ n, ∃ w, IsWorld D n w

/-- Enumerate all subsets by deciding in turn whether each listed atom is true. -/
def assignments (as : List Atom) : List (List Atom) :=
  as.foldr (fun a ws => ws ++ ws.map (a :: ·)) [[]]

theorem filter_mem_assignments (as : List Atom) (w : Atom → Bool) :
    as.filter w ∈ assignments as := by
  induction as with
  | nil => simp [assignments]
  | cons a as ih =>
    cases hv : w a <;> simp [hv, assignments] at ih ⊢
    · exact Or.inl ih
    · exact Or.inr ih

/-- The finite sentence scope for a day's clearing, including price references and holdings
supplied in `active`. -/
def dayScope [Primcodable Atom] (D : ℕ → List (Sent Atom)) (n : ℕ) (active : List (Sent Atom)) :=
  ((List.range n).filterMap (decode₂ (Sent Atom))) ++ cumThms D n ++ active

/-- Finite enumeration of the restrictions of all consistent worlds to the active atoms. -/
def PC [Primcodable Atom] [DecidableEq Atom] (D : ℕ → List (Sent Atom)) (n : ℕ)
    (active : List (Sent Atom)) : List (List Atom) :=
  let as := ((dayScope D n active).flatMap Sent.atoms).dedup
  (assignments as).filter fun v => (cumThms D n).all (Sent.eval (fun a => decide (a ∈ v)))

theorem mem_PC_world [Primcodable Atom] [DecidableEq Atom] {D : ℕ → List (Sent Atom)}
    {n : ℕ} {active : List (Sent Atom)} {v : List Atom} (hv : v ∈ PC D n active) :
    IsWorld D n (fun a => decide (a ∈ v)) := List.all_eq_true.mp (List.mem_filter.mp hv).2

theorem exists_mem_PC [Primcodable Atom] [DecidableEq Atom] {D : ℕ → List (Sent Atom)}
    {n : ℕ} {w : Atom → Bool} (hw : IsWorld D n w) (active : List (Sent Atom)) :
    ∃ v ∈ PC D n active, ∀ s ∈ dayScope D n active, s.eval (fun a => decide (a ∈ v)) = s.eval w := by
  let as := ((dayScope D n active).flatMap Sent.atoms).dedup
  have he (s : Sent Atom) (hs : s ∈ dayScope D n active) :
      s.eval (fun a => decide (a ∈ as.filter w)) = s.eval w := by
    apply s.eval_congr
    intro a ha
    have hh : a ∈ as := List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨s, hs, ha⟩)
    simp [hh]
  refine ⟨as.filter w, List.mem_filter.mpr ⟨filter_mem_assignments as w, ?_⟩, he⟩
  apply List.all_eq_true.mpr
  intro s hs
  rw [he _ (by simp [dayScope, hs])]
  exact hw _ hs

theorem primrec_cumThms [Primcodable Atom] {D : ℕ → List (Sent Atom)} (hD : Primrec D) :
    Primrec (cumThms D) := by unfold cumThms; primrec_tac

theorem primrec_dedup {α : Type} [Primcodable α] [DecidableEq α] : Primrec (@List.dedup α _) := by
  have hm : PrimrecRel fun (xs : List α) a => a ∈ xs := Primrec.eq.exists_mem_list.of_eq (by simp)
  let f (xs : List α) := xs.foldr (fun a l => if a ∈ l then l else a :: l) []
  have hf : Primrec f := by
    unfold f
    have hh : Primrec₂ fun (a : α) (l : List α) => if a ∈ l then l else a :: l :=
      Primrec.ite (hm.comp Primrec.snd Primrec.fst) Primrec.snd Primrec.list_cons
    exact Primrec.list_foldr Primrec.id (Primrec.const []) (hh.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact hf.of_eq fun xs => by induction xs <;> simp_all [f, List.dedup_cons']

theorem primrec_PC [Primcodable Atom] [DecidableEq Atom] {D : ℕ → List (Sent Atom)}
    (hD : Primrec D) : Primrec₂ (PC D) := by
  have hc := primrec_cumThms hD
  have ha : Primrec (assignments (Atom := Atom)) := by unfold assignments; primrec_tac
  have he : Primrec₂ fun (v : List Atom) (s : Sent Atom) => s.eval (fun a => decide (a ∈ v)) := by
    apply Sent.primrec_eval Primrec.snd
    have hmem : PrimrecRel fun (v : List Atom) a => a ∈ v :=
      Primrec.eq.exists_mem_list.of_eq (by simp)
    exact (hmem.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).decide
  unfold PC dayScope
  primrec_tac [Sent.primrec_atoms, primrec_dedup]

/-- A postfix price expression. Literals encode `(p - n)/(d + 1)`, references carry a date
and a sentence, and the five operations are addition, subtraction, multiplication, maximum,
and the continuous protected reciprocal `1 / max 1 x`. -/
abbrev PriceExpr (Atom : Type) := List ((ℕ × ℕ × ℕ) ⊕ ((ℕ × Sent Atom) ⊕ Fin 5))

/-- A finite list of sentence holdings and expressions for the number of shares. -/
abbrev Trade (Atom : Type) := List (Sent Atom × PriceExpr Atom)

namespace PriceExpr

/-- Interpret a postfix program, with the arithmetic and the price observations supplied
by the caller. Reading an empty stack returns the supplied zero. -/
def run {R : Type} (z : R) (lit : ℕ × ℕ × ℕ → R) (quote : ℕ × Sent Atom → R)
    (inv : R → R) (bin : Fin 5 → R → R → R) (e : PriceExpr Atom) : R :=
  (e.foldl (fun st op => match op with
    | .inl c => lit c :: st
    | .inr (.inl q) => quote q :: st
    | .inr (.inr i) => if i = 4 then inv (st.headD z) :: st.tail
        else bin i (st.tail.headD z) (st.headD z) :: st.tail.tail) []).headD z

/-- Interpretations commuting with the elementary operations commute with an entire trade
expression, even for a program that reads from an empty stack. -/
theorem map_run {R S : Type} (f : R → S) (z : R) (l : ℕ × ℕ × ℕ → R)
    (q : ℕ × Sent Atom → R) (u : R → R) (b : Fin 5 → R → R → R)
    (U : S → S) (B : Fin 5 → S → S → S) (hu : ∀ x, f (u x) = U (f x))
    (hb : ∀ i x y, f (b i x y) = B i (f x) (f y)) (e : PriceExpr Atom) :
    f (run z l q u b e) = run (f z) (f ∘ l) (f ∘ q) U B e := by
  unfold run
  rw [← List.headD_map (f := f) (a := z), ← List.foldl_hom (List.map f) (g₂ := fun st op => match op with
    | .inl c => (f ∘ l) c :: st
    | .inr (.inl j) => (f ∘ q) j :: st
    | .inr (.inr i) => if i = 4 then U (st.headD (f z)) :: st.tail
        else B i (st.tail.headD (f z)) (st.headD (f z)) :: st.tail.tail)]
  · rfl
  intro st i
  rcases i with c | q' | i
  · rfl
  · rfl
  · by_cases h : i = 4 <;> simp [h, ← List.map_tail, hu, hb]

/-- Evaluate an expression over any ordered field. Dates beyond the trading day refer
to the current day's candidate price. -/
def value {R : Type} [Field R] [LinearOrder R] (e : PriceExpr Atom)
    (n : ℕ) (p : ℕ → Sent Atom → R) : R :=
  run 0 (fun c => ((c.1 : R) - c.2.1) / (c.2.2+1 : ℕ))
    (fun q => p (min q.1 n) q.2) (fun x => (max 1 x)⁻¹)
    (fun i y x => if i = 0 then y+x else if i = 1 then y-x else if i = 2 then y*x else max y x) e

end PriceExpr

/-- Liquidation value of a day's zero-cost trade in a world. -/
def tradeValue {R : Type} [Field R] [LinearOrder R] (w : Atom → Bool) (n : ℕ)
    (p : ℕ → Sent Atom → R) (τ : Trade Atom) : R :=
  (τ.map fun (s,e) => e.value n p * ((s.eval w).toNat - p n s)).sum

def wealth (w : Atom → Bool) (p : ℕ → Sent Atom → ℚ) (T : ℕ → Trade Atom) (n : ℕ) : ℚ :=
  ((List.range (n+1)).map fun j => tradeValue w j p (T j)).sum

def Plausible (D : ℕ → List (Sent Atom)) (p : ℕ → Sent Atom → ℚ) (T : ℕ → Trade Atom) : Prop :=
  ∃ b : ℚ, ∀ n w, IsWorld D n w → b ≤ wealth w p T n

def BoundedWealth (D : ℕ → List (Sent Atom)) (p : ℕ → Sent Atom → ℚ) (T : ℕ → Trade Atom) : Prop :=
  ∃ b : ℚ, ∀ n w, IsWorld D n w → wealth w p T n ≤ b

def IsLogicalInductor [Primcodable Atom] (D : ℕ → List (Sent Atom))
    (p : ℕ → Sent Atom → ℚ) : Prop :=
  (∀ n s, 0 ≤ p n s ∧ p n s ≤ 1) ∧
    ∀ T : ℕ → Trade Atom, Primrec T → Plausible D p T → BoundedWealth D p T

/-- Decode the primitive recursive program indexed by `k` and run it on the date. -/
def primTrader [Primcodable Atom] (k n : ℕ) : Trade Atom :=
  (decode (α := Trade Atom) (evalPrim (PrimCode.ofCode (ofNat Code k)) n)).getD []

theorem computable_primTrader [Primcodable Atom] : Computable₂ (primTrader (Atom := Atom)) := by
  have hc : Computable fun k => PrimCode.ofCode (ofNat Code k) :=
    (Computable.decode (α := PrimCode)).option_getD (Computable.const .zero) |>.of_eq fun _ => rfl
  unfold primTrader
  computable_tac [computable_evalPrim]

theorem exists_primTrader [Primcodable Atom] {T : ℕ → Trade Atom} (hT : Primrec T) :
    ∃ k, primTrader k = T := by
  obtain ⟨c, hc⟩ := exists_evalPrim (Primrec.nat_iff.mp (Primrec.encode.comp hT))
  refine ⟨encode c.toCode, funext fun n => ?_⟩
  simp [primTrader, hc]

end SOA.Agency.LogicalInduction
