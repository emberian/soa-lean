import SOA.Solomonoff.Basic
import Lean

set_option autoImplicit false

/-!
# Structural Computability Tactics: `primrec_tac` and `computable_tac`

Syntax-directed `TacticM` elaborators that discharge `Primrec`, `Primrec₂`, `Computable`, and
`Computable₂` obligations by structural recursion on the target lambda body, replacing verbose
pointfree De Bruijn combinator chains (`Primrec.nat_add.comp (Primrec.snd.comp ...)`).

## Supported constructs

* **Variables, constants, and `let`-bindings**: identity `fun x => x`, arbitrary `x`-independent
  constants `fun _ => c`, and transparent `let` expressions (via `Meta.zetaReduce`).
* **Products & projections**: `(a, b)`, `.1` (`Prod.fst`), `.2` (`Prod.snd`), `Prod.swap`, `Fin.val`.
* **Natural arithmetic**: `+`, `*`, `-`, `/`, `%`, `^`, `min`, `max`, `Nat.succ`, `Nat.pred`,
  `Nat.div2`, `Nat.bodd`, `Nat.sqrt`, `Nat.size`, `Nat.bits`, `Nat.pair`, `Nat.unpair`,
  `Nat.choose`, `Nat.findGreatest`.
* **Booleans, decidable predicates & branching**: `!`, `&&`, `||`, `!=` / `xor`, `==` (`BEq.beq`),
  `Bool.toNat`, `decide (_ = _)`, `decide (_ ≠ _)`, `decide (_ < _)`, `decide (_ ≤ _)`,
  `decide (_ > _)`, `decide (_ ≥ _)`, `decide (_ <+: _)`, `decide (¬ _)`, `decide (_ ∧ _)`,
  `decide (_ ∨ _)`, `bif ... then ... else ...` (`cond`), and `if ... then ... else ...` (`ite`).
* **`Option`, `Sum`, and `List` operations**: `none`, `some`, `Option.isSome`, `Option.isNone`,
  `Option.getD`, `Option.bind`, `Option.map`, `Option.elim`, `Option.casesOn`, `Option.rec`,
  `Option.toList`, `<|>`, `Sum.inl`, `Sum.inr`, `Sum.casesOn`, `Sum.rec`, `Sum.elim`,
  `[]`, `::`, `++`, `List.concat`, `List.length`, `List.head?`, `List.headD`, `List.headI`, `List.getLastD`,
  `List.tail`, `List.dropLast`, `List.isEmpty`, `List.take`, `List.drop`, `List.replicate`,
  `List.reverse`, `List.range`, `List.flatten`, `List.sum`, `l[i]?`, `List.getD`, `List.getI`,
  `List.idxOf`, `List.casesOn`, `List.map`, `List.flatMap`, `List.filterMap`, `List.filter`,
  `List.all`, `List.any`, `List.findIdx`, `List.countP`, `List.foldl`, `List.foldr`.
* **Gödel encodings & `Nat.Partrec.Code`**: `Encodable.encode`, `Encodable.decode`,
  `Primcodable.decode₂`, `Denumerable.ofNat`, `Code.curry`, `Code.pair`, `Code.comp`, `Code.prec`,
  `Code.rfind'`, and `Code.evaln`.
* **Context hypotheses, explicit hints, and local definitions**: composes against hypotheses in the
  local context (`hf : Primrec f`, `hg : Computable g`, etc., including arbitrary-arity uncurried
  product hypotheses), optional hint lists `primrec_tac [h₁, h₂]` / `computable_tac [h₁, h₂]`, and
  unfolds user-defined functions up to a bounded depth when needed.
-/

namespace SOA.Solomonoff.Tactic

open Encodable Denumerable

/-! ### 1. Missing primitive-recursive building blocks (`^`, `Nat.size`, `List.headD`, `Nat.choose`) -/

/-- Exponentiation `(· ^ ·) : ℕ → ℕ → ℕ` is primitive recursive. -/
theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- Binary bit-length `Nat.size : ℕ → ℕ` is primitive recursive. -/
theorem primrec_nat_size : Primrec Nat.size := by
  have hrel : PrimrecRel fun m k : ℕ => 2 ^ k ≤ m :=
    Primrec.nat_le.comp (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd) Primrec.fst
  have hfg : Primrec fun m : ℕ => Nat.findGreatest (fun k => 2 ^ k ≤ m) m :=
    Primrec.nat_findGreatest Primrec.id hrel
  refine (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
    (Primrec.const 0) (Primrec.succ.comp hfg)).of_eq fun m => ?_
  by_cases hm : m = 0
  · subst hm; exact Nat.size_zero.symm
  · dsimp only [id]
    simp only [hm, ↓reduceIte]
    have hpos : 0 < m.size := Nat.size_pos.2 (Nat.pos_of_ne_zero hm)
    have hfg_eq : Nat.findGreatest (fun k => 2 ^ k ≤ m) m = m.size - 1 := by
      refine (Nat.findGreatest_eq_iff).2 ⟨?_, fun h0 => ?_, fun j hj _ => ?_⟩
      · have hle : m.size ≤ m := by
          induction m with
          | zero => simp
          | succ k _ =>
            have hlt : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
            exact Nat.size_le.2 hlt
        omega
      · exact Nat.lt_size.1 (by omega)
      · exact not_le.2 (Nat.size_le.1 (by omega))
    omega

/-- `List.headD` is primitive recursive. -/
theorem primrec_list_headD {α : Type*} [Primcodable α] : Primrec₂ (@List.headD α) :=
  (Primrec.option_getD.comp (Primrec.list_head?.comp Primrec.fst) Primrec.snd).to₂.of_eq
    fun l d => by cases l <;> rfl

/-- The final element with a caller-supplied default is primitive recursive. -/
theorem primrec_list_getLastD {β : Type*} [Primcodable β] : Primrec₂ (@List.getLastD β) :=
  (primrec_list_headD.comp (Primrec.list_reverse.comp Primrec.fst) Primrec.snd).to₂.of_eq
    fun xs d => by rcases List.eq_nil_or_concat' xs with rfl | ⟨ys, b, rfl⟩ <;> simp

/-- Binary digit list `Nat.bits : ℕ → List Bool` is primitive recursive. -/
theorem primrec_nat_bits : Primrec Nat.bits := by
  let g : Unit → List (List Bool) → Option (List Bool) := fun _ ih =>
    some (if ih.length = 0 then [] else ih.length.bodd :: (ih[ih.length.div2]?).getD [])
  have hg : Primrec₂ g := by
    have hbody : Primrec fun ih : List (List Bool) =>
        some (if ih.length = 0 then [] else ih.length.bodd :: (ih[ih.length.div2]?).getD []) :=
      Primrec.option_some.comp
        (Primrec.ite (Primrec.eq.comp Primrec.list_length (Primrec.const 0))
          (Primrec.const [])
          (Primrec.list_cons.comp (Primrec.nat_bodd.comp Primrec.list_length)
            (Primrec.option_getD.comp
              (Primrec.list_getElem?.comp Primrec.id (Primrec.nat_div2.comp Primrec.list_length))
              (Primrec.const []))))
    exact (hbody.comp Primrec.snd).to₂
  have hrec : Primrec₂ (fun (_ : Unit) (n : ℕ) => n.bits) :=
    Primrec.nat_strong_rec (fun _ n => n.bits) hg fun _ n => by
      dsimp only [g]
      congr 1
      rw [List.length_map, List.length_range]
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ↓reduceIte]
        have hlt : n.div2 < n := by
          rw [Nat.div2_val]
          exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
        simp only [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some]
        conv_rhs => rw [← Nat.bit_bodd_div2 n]
        rw [Nat.bits_append_bit]
        intro h0
        by_contra hb
        have hfb : n.bodd = false := Bool.eq_false_iff.2 hb
        have := Nat.bit_bodd_div2 n
        rw [h0, hfb, Nat.bit_false_zero] at this
        exact hn this.symm
  exact hrec.comp (Primrec.const ()) Primrec.id

private def pascalNext (row : List ℕ) : List ℕ :=
  1 :: (List.range row.length).map fun j => (row[j]?).getD 0 + (row[j + 1]?).getD 0

private def pascalRow : ℕ → List ℕ :=
  Nat.rec [1] fun _ row => pascalNext row

private theorem length_pascalRow : ∀ n : ℕ, (pascalRow n).length = n + 1
  | 0 => rfl
  | n + 1 => by
    change (pascalNext (pascalRow n)).length = n + 2
    simp [pascalNext, length_pascalRow n]

private theorem getElem?_pascalRow : ∀ (n k : ℕ), ((pascalRow n)[k]?).getD 0 = n.choose k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [pascalRow]
  | n + 1, 0 => by simp [pascalRow, pascalNext]
  | n + 1, j + 1 => by
    change (((1 :: (List.range (pascalRow n).length).map fun i =>
        ((pascalRow n)[i]?).getD 0 + ((pascalRow n)[i + 1]?).getD 0)[j + 1]?).getD 0) =
      (n + 1).choose (j + 1)
    rw [List.getElem?_cons_succ, length_pascalRow n]
    by_cases hj : j < n + 1
    · simp [hj, getElem?_pascalRow n j, getElem?_pascalRow n (j + 1), Nat.choose_succ_succ]
    · have hlen : ((List.range (n + 1)).map fun i =>
          ((pascalRow n)[i]?).getD 0 + ((pascalRow n)[i + 1]?).getD 0).length ≤ j := by
        simp; omega
      rw [List.getElem?_eq_none hlen, Option.getD_none,
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1)]

/-- Binomial coefficient `Nat.choose : ℕ → ℕ → ℕ` is primitive recursive. -/
theorem primrec_nat_choose : Primrec₂ Nat.choose := by
  have hnext : Primrec pascalNext :=
    Primrec.list_cons.comp (Primrec.const 1)
      (Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
        (Primrec.nat_add.comp
          (Primrec.option_getD.comp
            (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const 0))
          (Primrec.option_getD.comp
            (Primrec.list_getElem?.comp Primrec.fst (Primrec.succ.comp Primrec.snd))
            (Primrec.const 0))).to₂)
  have hrow : Primrec pascalRow := Primrec.nat_rec₁ [1] (hnext.comp Primrec.snd).to₂
  exact (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (hrow.comp Primrec.fst) Primrec.snd)
    (Primrec.const 0)).to₂.of_eq getElem?_pascalRow

/-- Every function out of a finite `Primcodable` domain is primitive recursive, via a finite
lookup table indexed by `Encodable.encode`. -/
theorem primrec_of_fintype {α β : Type*} [Primcodable α] [Fintype α] [Primcodable β]
    (f : α → β) : Primrec f := by
  rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset α) with hemp | ⟨a₀, _⟩
  · refine (Nat.Primrec.const (encode (none : Option β))).of_eq fun n => ?_
    cases h : decode (α := α) n with
    | none => rfl
    | some a => exact False.elim (Finset.notMem_empty a (hemp ▸ Finset.mem_univ a))
  · let b₀ : β := f a₀
    let M : ℕ := Finset.univ.sup (encode : α → ℕ)
    let tbl : List β := (List.range (M + 1)).map fun n => ((decode (α := α) n).map f).getD b₀
    refine (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.const tbl) Primrec.encode)
      (Primrec.const b₀)).of_eq fun a => ?_
    have hlt : encode a < M + 1 := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))
    simp [tbl, hlt, encodek]

/-- Every function out of a finite `Primcodable` domain is computable. -/
theorem computable_of_fintype {α β : Type*} [Primcodable α] [Fintype α] [Primcodable β]
    (f : α → β) : Computable f :=
  (primrec_of_fintype f).to_comp

/-- `List.replicate` is primitive recursive. -/
theorem primrec_list_replicate {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {x : α → β} (hn : Primrec n) (hx : Primrec x) :
    Primrec (fun a => List.replicate (n a) (x a)) :=
  (Primrec.list_map (Primrec.list_range.comp hn) (hx.comp Primrec.fst).to₂).of_eq fun _ => by simp

/-! ### 2. Generic Bridges, Standalone Primitives, and Mode-Independent Reductions -/

theorem primrec₂_of_uncurry {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → β → σ} (hf : Primrec fun p : α × β => f p.1 p.2) : Primrec₂ f := hf.to₂

theorem computable₂_of_uncurry {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → β → σ} (hf : Computable fun p : α × β => f p.1 p.2) : Computable₂ f := hf.to₂

private theorem comp1_prim {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : β → γ} {g : α → β} (hf : Primrec f) (hg : Computable g) :
    Computable fun a => f (g a) :=
  hf.to_comp.comp hg

private theorem comp2_prim {α β γ δ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    [Primcodable δ] {f : β → γ → δ} {g : α → β} {h : α → γ}
    (hf : Primrec₂ f) (hg : Computable g) (hh : Computable h) :
    Computable fun a => f (g a) (h a) :=
  hf.to_comp.comp hg hh

private theorem of_fun_eq {α σ : Type*} {P : (α → σ) → Prop} {f g : α → σ}
    (h : ∀ a, f a = g a) (hg : P g) : P f :=
  (funext h).symm ▸ hg

-- Standalone `Primrec` / `Primrec₂` primitives missing from Mathlib (each serves both modes)

private theorem primrec_bool_toNat : Primrec Bool.toNat := Primrec.dom_bool Bool.toNat
private theorem primrec_bool_bne : Primrec₂ (@bne Bool _) := Primrec.dom_bool₂ bne
private theorem primrec_bool_xor : Primrec₂ Bool.xor := Primrec.dom_bool₂ Bool.xor

private theorem primrec_prod_swap {β γ : Type*} [Primcodable β] [Primcodable γ] :
    Primrec (@Prod.swap β γ) :=
  Primrec.snd.pair Primrec.fst

private theorem primrec_option_isNone {β : Type*} [Primcodable β] :
    Primrec (@Option.isNone β) :=
  (Primrec.not.comp Primrec.option_isSome).of_eq Option.not_isSome

private theorem primrec_list_dropLast {β : Type*} [Primcodable β] :
    Primrec (@List.dropLast β) :=
  (Primrec.list_take.comp (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))
    Primrec.id).of_eq fun _ => List.dropLast_eq_take.symm

private theorem primrec_list_isEmpty {β : Type*} [Primcodable β] :
    Primrec (@List.isEmpty β) :=
  (Primrec.beq.comp Primrec.list_length (Primrec.const 0)).of_eq fun l => by cases l <;> rfl

private theorem primrec_list_sum : Primrec (List.sum : List ℕ → ℕ) :=
  Primrec.list_sum Primrec.id

private theorem primrec₂_list_concat {β : Type*} [Primcodable β] :
    Primrec₂ (@List.concat β) :=
  Primrec.list_concat.of_eq fun _ _ => List.concat_eq_append.symm

private theorem primrec₂_list_replicate {β : Type*} [Primcodable β] :
    Primrec₂ (@List.replicate β) :=
  (primrec_list_replicate Primrec.fst Primrec.snd).to₂

private theorem primrec₂_beq {β : Type*} [Primcodable β] [BEq β] [LawfulBEq β] :
    Primrec₂ (BEq.beq : β → β → Bool) :=
  (Primrec.beq.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)).to₂.of_eq
    fun x y => by simp [Encodable.encode_inj]

-- Binary decidable relations (one `Primrec₂` booleanizer serves any `Decidable` instance in both modes)

private structure PrimDecideRel {β γ : Type*} [Primcodable β] [Primcodable γ]
    (R : β → γ → Prop) where
  toBool : β → γ → Bool
  iff : ∀ x y, R x y ↔ toBool x y = true
  primrec : Primrec₂ toBool

private theorem PrimDecideRel.primrec_decide {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {R : β → γ → Prop}
    {f : α → β} {g : α → γ} {inst : ∀ a, Decidable (R (f a) (g a))}
    (d : PrimDecideRel R) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => @decide (R (f a) (g a)) (inst a) :=
  (d.primrec.comp hf hg).of_eq fun a => by simp [d.iff]

private theorem PrimDecideRel.computable_decide {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {R : β → γ → Prop}
    {f : α → β} {g : α → γ} {inst : ∀ a, Decidable (R (f a) (g a))}
    (d : PrimDecideRel R) (hf : Computable f) (hg : Computable g) :
    Computable fun a => @decide (R (f a) (g a)) (inst a) :=
  (d.primrec.to_comp.comp hf hg).of_eq fun a => by simp [d.iff]

private def decideRel_eq {β : Type*} [Primcodable β] : PrimDecideRel (Eq (α := β)) where
  toBool x y := Nat.beq (encode x) (encode y)
  iff _ _ := by simp [Encodable.encode_inj]
  primrec := Primrec.beq.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)

private def decideRel_ne {β : Type*} [Primcodable β] : PrimDecideRel (Ne (α := β)) where
  toBool x y := !Nat.beq (encode x) (encode y)
  iff x y := by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact (decideRel_eq.iff x y).not
  primrec := Primrec.not.comp decideRel_eq.primrec

private def decideRel_nat_lt : PrimDecideRel (LT.lt (α := ℕ)) where
  toBool x y := decide (x < y)
  iff _ _ := by simp
  primrec := Primrec.nat_lt.decide

private def decideRel_nat_le : PrimDecideRel (LE.le (α := ℕ)) where
  toBool x y := decide (x ≤ y)
  iff _ _ := by simp
  primrec := Primrec.nat_le.decide

private def decideRel_nat_gt : PrimDecideRel (GT.gt (α := ℕ)) where
  toBool x y := decide (y < x)
  iff _ _ := by simp
  primrec := Primrec.nat_lt.decide.swap

private def decideRel_nat_ge : PrimDecideRel (GE.ge (α := ℕ)) where
  toBool x y := decide (y ≤ x)
  iff _ _ := by simp
  primrec := Primrec.nat_le.decide.swap

private def decideRel_list_prefix {β : Type*} [Primcodable β] :
    PrimDecideRel (List.IsPrefix (α := β)) where
  toBool l₁ l₂ := Nat.beq (encode l₁) (encode (l₂.take l₁.length))
  iff _ _ := by simp [List.prefix_iff_eq_take, Encodable.encode_inj]
  primrec := Primrec.beq.comp (Primrec.encode.comp Primrec.fst)
    (Primrec.encode.comp (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd))

-- Mode-independent `P`-polymorphic reductions (shared between `Primrec` and `Computable`)

private theorem bool_rec_eq_cond {α σ : Type*} {P : (α → σ) → Prop}
    {b : α → Bool} {fls tru : α → σ}
    (h : P fun a => _root_.cond (b a) (tru a) (fls a)) :
    P fun a => @Bool.rec (fun _ => σ) (fls a) (tru a) (b a) :=
  of_fun_eq (fun a => by cases b a <;> rfl) h

private theorem bool_casesOn_eq_cond {α σ : Type*} {P : (α → σ) → Prop}
    {b : α → Bool} {fls tru : α → σ}
    (h : P fun a => _root_.cond (b a) (tru a) (fls a)) :
    P fun a => @Bool.casesOn (fun _ => σ) (b a) (fls a) (tru a) :=
  of_fun_eq (fun a => by cases b a <;> rfl) h

private theorem ite_eq_cond {α σ : Type*} {P : (α → σ) → Prop}
    {p : α → Prop} {inst : ∀ a, Decidable (p a)} {f g : α → σ}
    (h : P fun a => _root_.cond (@decide (p a) (inst a)) (f a) (g a)) :
    P fun a => @ite σ (p a) (inst a) (f a) (g a) :=
  of_fun_eq (fun a => by by_cases hp : p a <;> simp [hp]) h

private theorem decide_not_eq {α : Type*} {P : (α → Bool) → Prop}
    {p : α → Prop} [DecidablePred p] {inst : ∀ a, Decidable (¬ p a)}
    (h : P fun a => !(decide (p a))) :
    P fun a => @decide (¬ p a) (inst a) :=
  of_fun_eq (fun a => by by_cases hp : p a <;> simp [hp]) h

private theorem decide_and_eq {α : Type*} {P : (α → Bool) → Prop}
    {p q : α → Prop} [DecidablePred p] [DecidablePred q] {inst : ∀ a, Decidable (p a ∧ q a)}
    (h : P fun a => decide (p a) && decide (q a)) :
    P fun a => @decide (p a ∧ q a) (inst a) :=
  of_fun_eq (fun a => by by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq]) h

private theorem decide_or_eq {α : Type*} {P : (α → Bool) → Prop}
    {p q : α → Prop} [DecidablePred p] [DecidablePred q] {inst : ∀ a, Decidable (p a ∨ q a)}
    (h : P fun a => decide (p a) || decide (q a)) :
    P fun a => @decide (p a ∨ q a) (inst a) :=
  of_fun_eq (fun a => by by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq]) h

private theorem option_elim_eq {α β σ : Type*} {P : (α → σ) → Prop}
    {o : α → Option β} {f : α → σ} {g : α → β → σ}
    (h : P fun a => @Option.casesOn β (fun _ => σ) (o a) (f a) (g a)) :
    P fun a => (o a).elim (f a) (g a) :=
  of_fun_eq (fun a => by cases o a <;> rfl) h

private theorem option_rec_eq {α β σ : Type*} {P : (α → σ) → Prop}
    {o : α → Option β} {f : α → σ} {g : α → β → σ}
    (h : P fun a => @Option.casesOn β (fun _ => σ) (o a) (f a) (g a)) :
    P fun a => @Option.rec β (fun _ => σ) (f a) (g a) (o a) :=
  of_fun_eq (fun a => by cases o a <;> rfl) h

private theorem sum_rec_eq {α β γ σ : Type*} {P : (α → σ) → Prop}
    {s : α → β ⊕ γ} {f : α → β → σ} {g : α → γ → σ}
    (h : P fun a => @Sum.casesOn β γ (fun _ => σ) (s a) (f a) (g a)) :
    P fun a => @Sum.rec β γ (fun _ => σ) (f a) (g a) (s a) :=
  of_fun_eq (fun a => by cases s a <;> rfl) h

private theorem sum_elim_eq {α β γ σ : Type*} {P : (α → σ) → Prop}
    {f : α → β → σ} {g : α → γ → σ} {s : α → β ⊕ γ}
    (h : P fun a => @Sum.casesOn β γ (fun _ => σ) (s a) (f a) (g a)) :
    P fun a => Sum.elim (f a) (g a) (s a) :=
  of_fun_eq (fun a => by cases s a <;> rfl) h

private theorem list_getD_eq {α β : Type*} {P : (α → β) → Prop}
    {l : α → List β} {i : α → ℕ} {d : α → β}
    (h : P fun a => ((l a)[i a]?).getD (d a)) :
    P fun a => (l a).getD (i a) (d a) :=
  of_fun_eq (fun _ => List.getD_eq_getElem?_getD) h

private theorem list_filterMap_eq {α β σ : Type*} {P : (α → List σ) → Prop}
    {l : α → List β} {g : α → β → Option σ}
    (h : P fun a => (l a).flatMap fun b => (g a b).toList) :
    P fun a => (l a).filterMap (g a) :=
  of_fun_eq (fun a => List.filterMap_eq_flatMap_toList (g a) (l a)) h

private theorem list_filter_eq_flatMap {β : Type*} (p : β → Bool) :
    ∀ l : List β, l.filter p = l.flatMap fun b => _root_.cond (p b) [b] []
  | [] => rfl
  | b :: bs => by cases h : p b <;> simp [h, list_filter_eq_flatMap p bs]

private theorem list_filter_eq {α β : Type*} {P : (α → List β) → Prop}
    {p : α → β → Bool} {l : α → List β}
    (h : P fun a => (l a).flatMap fun b => _root_.cond (p a b) [b] []) :
    P fun a => (l a).filter (p a) :=
  of_fun_eq (fun a => list_filter_eq_flatMap (p a) (l a)) h

private theorem list_countP_eq {α β : Type*} {P : (α → ℕ) → Prop}
    {p : α → β → Bool} {l : α → List β}
    (h : P fun a => ((l a).filter (p a)).length) :
    P fun a => (l a).countP (p a) :=
  of_fun_eq (fun _ => List.countP_eq_length_filter) h

private theorem list_foldr_eq {α β σ : Type*} {P : (α → σ) → Prop}
    {f : α → β → σ → σ} {init : α → σ} {l : α → List β}
    (h : P fun a => (l a).reverse.foldl (fun acc b => f a b acc) (init a)) :
    P fun a => (l a).foldr (f a) (init a) :=
  of_fun_eq (fun _ => List.foldl_reverse.symm) h

-- Higher-order combinators absent from Mathlib's `Computable` API (or requiring pair uncurrying)

private theorem primrec_list_casesOn {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {l : α → List β} {f : α → σ} {g : α → β → List β → σ}
    (hl : Primrec l) (hf : Primrec f)
    (hg : Primrec fun p : α × β × List β => g p.1 p.2.1 p.2.2) :
    Primrec fun a => @List.casesOn β (fun _ => σ) (l a) (f a) (g a) :=
  Primrec.list_casesOn hl hf hg.to₂

private theorem computable_list_casesOn {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {l : α → List β} {f : α → σ} {g : α → β → List β → σ}
    (hl : Computable l) (hf : Computable f)
    (hg : Computable fun p : α × β × List β => g p.1 p.2.1 p.2.2) :
    Computable fun a => @List.casesOn β (fun _ => σ) (l a) (f a) (g a) :=
  (Computable.option_casesOn (Primrec.list_head?.to_comp.comp hl) hf
    (hg.comp (Computable.fst.pair
      (Computable.snd.pair (Primrec.list_tail.to_comp.comp (hl.comp Computable.fst))))).to₂).of_eq
    fun a => by cases h : l a <;> simp [h]

private theorem nat_rec_foldl_take {β σ : Type*} (l : List β) (init : σ) (h : σ → β → σ) :
    ∀ k ≤ l.length,
      (Nat.rec init (fun i acc => (l[i]?).elim acc fun b => h acc b) k) =
        (l.take k).foldl h init
  | 0, _ => rfl
  | k + 1, hk => by
    change (l[k]?).elim
        (Nat.rec init (fun i acc => (l[i]?).elim acc fun b => h acc b) k)
        (fun b => h (Nat.rec init (fun i acc => (l[i]?).elim acc fun b => h acc b) k) b) =
      (l.take (k + 1)).foldl h init
    rw [nat_rec_foldl_take l init h k (by omega), List.getElem?_eq_getElem (by omega),
      Option.elim_some, ← List.take_append_getElem (by omega), List.foldl_append, List.foldl_cons,
      List.foldl_nil]

private theorem primrec_list_foldl {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → σ → β → σ} {init : α → σ} {l : α → List β}
    (hf : Primrec fun p : α × σ × β => f p.1 p.2.1 p.2.2) (hi : Primrec init) (hl : Primrec l) :
    Primrec fun a => (l a).foldl (f a) (init a) :=
  Primrec.list_foldl hl hi hf.to₂

private theorem computable_list_foldl {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → σ → β → σ} {init : α → σ} {l : α → List β}
    (hf : Computable fun p : α × σ × β => f p.1 p.2.1 p.2.2) (hi : Computable init)
    (hl : Computable l) :
    Computable fun a => (l a).foldl (f a) (init a) := by
  have hstep : Computable fun p : α × ℕ × σ =>
      ((l p.1)[p.2.1]?).elim p.2.2 fun b => f p.1 p.2.2 b :=
    option_elim_eq <| Computable.option_casesOn
      (Computable.list_getElem?.comp (hl.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
      (hf.comp ((Computable.fst.comp Computable.fst).pair
        ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))).to₂
  refine (Computable.nat_rec (Computable.list_length.comp hl) hi hstep.to₂).of_eq fun a => ?_
  simpa [List.take_length] using nat_rec_foldl_take (l a) (init a) (f a) (l a).length le_rfl

private theorem foldl_append_singleton_eq_map {β σ : Type*} (h : β → σ) :
    ∀ (l : List β) (acc : List σ), l.foldl (fun s b => s ++ [h b]) acc = acc ++ l.map h
  | [], _ => by simp
  | b :: bs, acc => by simp [foldl_append_singleton_eq_map h bs (acc ++ [h b])]

/-- `List.map` with a computable body is computable. -/
theorem computable_list_map {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → σ}
    (hf : Computable f) (hg : Computable fun p : α × β => g p.1 p.2) :
    Computable (fun a => (f a).map (g a)) :=
  (computable_list_foldl (f := fun a s b => s ++ [g a b])
    (Computable.list_append.comp (Computable.fst.comp Computable.snd)
      (Computable.list_cons.comp
        (hg.comp (Computable.fst.pair (Computable.snd.comp Computable.snd)))
        (Computable.const [])))
    (Computable.const []) hf).of_eq fun a => by
    rw [foldl_append_singleton_eq_map, List.nil_append]

/-- `List.flatMap` with a computable body is computable. -/
theorem computable_list_flatMap {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → List σ}
    (hf : Computable f) (hg : Computable fun p : α × β => g p.1 p.2) :
    Computable (fun a => (f a).flatMap (g a)) :=
  (Primrec.list_flatten.to_comp.comp (computable_list_map hf hg)).of_eq fun _ =>
    List.flatMap_def.symm

private theorem computable_list_of_map_bool {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {k : List Bool → σ} (hk : Primrec k)
    {f : List β → (β → Bool) → σ} (heq : ∀ l p, k (l.map p) = f l p)
    {l : α → List β} {p : α → β → Bool}
    (hl : Computable l) (hp : Computable fun q : α × β => p q.1 q.2) :
    Computable fun a => f (l a) (p a) :=
  (hk.to_comp.comp (computable_list_map hl hp)).of_eq fun a => heq (l a) (p a)

private theorem computable_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α → β → Bool}
    (hl : Computable l) (hp : Computable fun q : α × β => p q.1 q.2) :
    Computable fun a => (l a).all (p a) :=
  computable_list_of_map_bool (Primrec.list_all Primrec.id Primrec.snd.to₂)
    (fun _ _ => List.all_map) hl hp

private theorem computable_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α → β → Bool}
    (hl : Computable l) (hp : Computable fun q : α × β => p q.1 q.2) :
    Computable fun a => (l a).any (p a) :=
  computable_list_of_map_bool (Primrec.list_any Primrec.id Primrec.snd.to₂)
    (fun _ _ => List.any_map) hl hp

private theorem computable_list_findIdx {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α → β → Bool}
    (hl : Computable l) (hp : Computable fun q : α × β => p q.1 q.2) :
    Computable fun a => (l a).findIdx (p a) :=
  computable_list_of_map_bool (Primrec.list_findIdx Primrec.id Primrec.snd.to₂)
    (fun l p => List.findIdx_map l p id) hl hp

private theorem nat_rec_findGreatest (p : ℕ → Prop) [DecidablePred p] :
    ∀ k : ℕ, (Nat.rec 0 (fun i acc => if p (i + 1) then i + 1 else acc) k) =
      Nat.findGreatest p k
  | 0 => rfl
  | k + 1 => by
    change (if p (k + 1) then k + 1 else
        Nat.rec 0 (fun i acc => if p (i + 1) then i + 1 else acc) k) =
      Nat.findGreatest p (k + 1)
    rw [nat_rec_findGreatest p k, Nat.findGreatest_succ]

private theorem primrec_nat_findGreatest {α : Type*} [Primcodable α]
    {p : α → ℕ → Prop} [∀ a, DecidablePred (p a)] {b : α → ℕ}
    (hp : Primrec fun q : α × ℕ => decide (p q.1 q.2)) (hb : Primrec b) :
    Primrec fun a => Nat.findGreatest (p a) (b a) :=
  Primrec.nat_findGreatest hb (Primrec.primrecPred (hp.of_eq fun _ => by simp))

private theorem computable_nat_findGreatest {α : Type*} [Primcodable α]
    {p : α → ℕ → Prop} [∀ a, DecidablePred (p a)] {b : α → ℕ}
    (hp : Computable fun q : α × ℕ => decide (p q.1 q.2)) (hb : Computable b) :
    Computable fun a => Nat.findGreatest (p a) (b a) := by
  have hstep : Computable fun q : α × ℕ × ℕ =>
      if p q.1 (q.2.1 + 1) then q.2.1 + 1 else q.2.2 :=
    ite_eq_cond <| Computable.cond
      (hp.comp (Computable.fst.pair (Computable.succ.comp (Computable.fst.comp Computable.snd))))
      (Computable.succ.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec hb (Computable.const 0) hstep.to₂).of_eq fun a =>
    nat_rec_findGreatest (p a) (b a)

/-! ### 3. Table-Driven `TacticM` Engine for `primrec_tac` and `computable_tac` -/

section MetaEngine

open Lean Meta
open _root_.Lean.Elab.Tactic

/-- Try running a tactic script cleanly at `.instances` transparency (so `isDefEq` never unfolds
`Computable`/`Partrec`/`Primrec`/`decode`/`Nat.sqrt` on mismatch), rolling back both `MetaM` state
and message log on failure (with error recovery disabled so type mismatches throw rather than log). -/
private def tryRunTactic (tac : TSyntax `tactic) : TacticM Bool :=
  tryTactic (withTransparency .instances (withoutRecover (evalTactic tac)))

/-- Instantiate a constant `nm` with fresh universe levels and argument metavariables, deferring
typeclass synthesis until after goal unification. -/
private def mkFreshApp (nm : Name) : MetaM (Expr × Array Expr) := do
  let cinfo ← getConstInfo nm
  let us ← cinfo.levelParams.mapM fun _ => mkFreshLevelMVar
  let c := mkConst nm us
  let (args, _, _) ← forallMetaTelescope (← inferType c)
  return (mkAppN c args, args)

/-- Synthesize all unsolved typeclass metavariables in `mvars`, and verify no unassigned
metavariables remain among `mvars`. -/
private def finalizeMVars (mvars : Array Expr) : MetaM Bool := do
  for m in mvars do
    let m ← instantiateMVars m
    if m.isMVar then
      let mvarId := m.mvarId!
      let ty ← instantiateMVars (← mvarId.getType)
      if (← isClass? ty).isSome then
        match ← trySynthInstance ty with
        | .some inst => mvarId.assign inst
        | _ => return false
  for m in mvars do
    if (← instantiateMVars m).isMVar then return false
  return true

/-- Core `MetaM` applier: builds `comb ... hf subMVars...` for a `Primrec` / `Primrec₂` /
`PrimDecideRel` theorem `thm` against known argument lambdas `argFns`, unifies against the current
goal at `.instances` transparency, synthesizes typeclasses once types are known, and replaces the
main goal with the resulting subgoals. -/
private def applyMetaCombinator (isComp : Bool) (combName thm : Name)
    (argFns : Array Expr) : TacticM Bool := do
  let mvarId ← getMainGoal
  let saved ← saveState
  mvarId.withContext do
    try
      withTransparency .instances do
        let cls := if isComp then ``Computable else ``Primrec
        let subMVars ← argFns.mapM fun g => do
          mkFreshExprSyntheticOpaqueMVar (← mkAppM cls #[g])
        let (hf, hfArgs) ← mkFreshApp thm
        let (prf, cArgs) ← mkFreshApp combName
        let trailing := #[hf] ++ subMVars
        let n := cArgs.size
        let k := trailing.size
        if n < k then saved.restore; return false
        for i in [:k] do
          if !(← isDefEq cArgs[n - k + i]! trailing[i]!) then
            saved.restore; return false
        if !(← isDefEq (← inferType prf) (← mvarId.getType)) then
          saved.restore; return false
        if !(← finalizeMVars (hfArgs ++ cArgs.extract 0 (n - k))) then
          saved.restore; return false
        mvarId.assign (← instantiateMVars prf)
        replaceMainGoal (subMVars.map (·.mvarId!)).toList
        return true
    catch _ =>
      saved.restore
      return false

/-- Apply any unary `Primrec` theorem `thm` to `g` in either `Primrec` or `Computable` mode. -/
private def applyPrim1 (isComp : Bool) (thm : Name) (g : Expr) : TacticM Bool :=
  applyMetaCombinator isComp (if isComp then ``comp1_prim else ``Primrec.comp) thm #[g]

/-- Apply any binary `Primrec₂` theorem `thm` to `g₁, g₂` in either `Primrec` or `Computable` mode. -/
private def applyPrim2 (isComp : Bool) (thm : Name) (g₁ g₂ : Expr) : TacticM Bool :=
  applyMetaCombinator isComp (if isComp then ``comp2_prim else ``Primrec₂.comp) thm #[g₁, g₂]

/-- Apply a `PrimDecideRel` theorem `rel` to `g₁, g₂` in either `Primrec` or `Computable` mode. -/
private def applyDecideBin (isComp : Bool) (rel : Name) (g₁ g₂ : Expr) : TacticM Bool :=
  applyMetaCombinator isComp
    (if isComp then ``PrimDecideRel.computable_decide else ``PrimDecideRel.primrec_decide)
    rel #[g₁, g₂]

/-- Apply a mode-independent 1-subgoal reduction lemma `thm` via `refine`. -/
private def applyRewrite (thm : Name) : TacticM Bool := do
  tryRunTactic (← `(tactic| refine $(mkIdent thm) ?_))

/-- Apply a mode-paired `(primThm, compThm)` theorem of arity 2 or 3. -/
private def applyPaired (isComp : Bool) (arity : Nat) (primThm compThm : Name) : TacticM Bool := do
  let id := mkIdent (if isComp then compThm else primThm)
  match arity with
  | 2 => tryRunTactic (← `(tactic| refine $id ?_ ?_))
  | 3 => tryRunTactic (← `(tactic| refine $id ?_ ?_ ?_))
  | _ => return false

-- Dispatch tables

/-- Mode-independent `P`-polymorphic reductions on non-`decide` heads. -/
private def rewriteTable : Array (Name × Name) := #[
  (``Bool.rec, ``bool_rec_eq_cond),
  (``Bool.casesOn, ``bool_casesOn_eq_cond),
  (``ite, ``ite_eq_cond),
  (``Option.elim, ``option_elim_eq),
  (``Option.rec, ``option_rec_eq),
  (``Sum.rec, ``sum_rec_eq),
  (``Sum.elim, ``sum_elim_eq),
  (``List.getD, ``list_getD_eq),
  (``List.filterMap, ``list_filterMap_eq),
  (``List.filter, ``list_filter_eq),
  (``List.countP, ``list_countP_eq),
  (``List.foldr, ``list_foldr_eq)
]

/-- Mode-independent `P`-polymorphic reductions on `decide P` propositions. -/
private def decideRewriteTable : Array (Name × Name) := #[
  (``Not, ``decide_not_eq),
  (``And, ``decide_and_eq),
  (``Or, ``decide_or_eq)
]

/-- Binary decidable relations dispatched via `PrimDecideRel` in both modes. -/
private def decideBinTable : Array (Name × Name) := #[
  (``Eq, ``decideRel_eq),
  (``Ne, ``decideRel_ne),
  (``LT.lt, ``decideRel_nat_lt),
  (``LE.le, ``decideRel_nat_le),
  (``GT.gt, ``decideRel_nat_gt),
  (``GE.ge, ``decideRel_nat_ge),
  (``List.IsPrefix, ``decideRel_list_prefix)
]

/-- Higher-order and branching combinators with `(Primrec, Computable)` theorems `(arity, prim, comp)`. -/
private def hoTable : Array (Name × Nat × Name × Name) := #[
  (``Prod.mk, 2, ``Primrec.pair, ``Computable.pair),
  (``_root_.cond, 3, ``Primrec.cond, ``Computable.cond),
  (``Option.bind, 2, ``Primrec.option_bind, ``Computable.option_bind),
  (``Option.map, 2, ``Primrec.option_map, ``Computable.option_map),
  (``Option.casesOn, 3, ``Primrec.option_casesOn, ``Computable.option_casesOn),
  (``Sum.casesOn, 3, ``Primrec.sumCasesOn, ``Computable.sumCasesOn),
  (``List.map, 2, ``Primrec.list_map, ``computable_list_map),
  (``List.flatMap, 2, ``Primrec.list_flatMap, ``computable_list_flatMap),
  (``List.all, 2, ``Primrec.list_all, ``computable_list_all),
  (``List.any, 2, ``Primrec.list_any, ``computable_list_any),
  (``List.findIdx, 2, ``Primrec.list_findIdx, ``computable_list_findIdx),
  (``List.casesOn, 3, ``primrec_list_casesOn, ``computable_list_casesOn),
  (``List.foldl, 3, ``primrec_list_foldl, ``computable_list_foldl),
  (``Nat.findGreatest, 2, ``primrec_nat_findGreatest, ``computable_nat_findGreatest),
  (``Bind.bind, 2, ``Primrec.option_bind, ``Computable.option_bind),
  (``Bind.bind, 2, ``Primrec.list_flatMap, ``computable_list_flatMap)
]

/-- Unary `Primrec` primitives (polymorphic and concrete), serving both modes via `applyPrim1`. -/
private def unTable : Array (Name × Name) := #[
  (``id, ``Primrec.id),
  (``Prod.fst, ``Primrec.fst),
  (``Prod.snd, ``Primrec.snd),
  (``Prod.swap, ``primrec_prod_swap),
  (``Encodable.encode, ``Primrec.encode),
  (``Encodable.decode, ``Primrec.decode),
  (``Encodable.decode₂, ``Primrec.decode₂),
  (``Denumerable.ofNat, ``Primrec.ofNat),
  (``Option.some, ``Primrec.option_some),
  (``Option.isSome, ``Primrec.option_isSome),
  (``Option.isNone, ``primrec_option_isNone),
  (``Option.toList, ``Primrec.optionToList),
  (``Sum.inl, ``Primrec.sumInl),
  (``Sum.inr, ``Primrec.sumInr),
  (``List.length, ``Primrec.list_length),
  (``List.head?, ``Primrec.list_head?),
  (``List.headI, ``Primrec.list_headI),
  (``List.tail, ``Primrec.list_tail),
  (``List.dropLast, ``primrec_list_dropLast),
  (``List.isEmpty, ``primrec_list_isEmpty),
  (``List.reverse, ``Primrec.list_reverse),
  (``List.flatten, ``Primrec.list_flatten),
  (``List.sum, ``primrec_list_sum),
  (``List.range, ``Primrec.list_range),
  (``Nat.unpair, ``Primrec.unpair),
  (``Nat.succ, ``Primrec.succ),
  (``Nat.pred, ``Primrec.pred),
  (``Nat.size, ``primrec_nat_size),
  (``Nat.bits, ``primrec_nat_bits),
  (``Nat.div2, ``Primrec.nat_div2),
  (``Nat.bodd, ``Primrec.nat_bodd),
  (``Nat.sqrt, ``Primrec.nat_sqrt),
  (``Bool.not, ``Primrec.not),
  (``not, ``Primrec.not),
  (``Bool.toNat, ``primrec_bool_toNat),
  (``Nat.Partrec.Code.rfind', ``Nat.Partrec.Code.primrec_rfind')
]

/-- Binary `Primrec₂` primitives (polymorphic and concrete), serving both modes via `applyPrim2`. -/
private def binTable : Array (Name × Name) := #[
  (``Option.getD, ``Primrec.option_getD),
  (``HOrElse.hOrElse, ``Primrec.option_orElse),
  (``Option.orElse, ``Primrec.option_orElse),
  (``List.cons, ``Primrec.list_cons),
  (``HAppend.hAppend, ``Primrec.list_append),
  (``List.append, ``Primrec.list_append),
  (``List.concat, ``primrec₂_list_concat),
  (``List.headD, ``primrec_list_headD),
  (``List.getLastD, ``primrec_list_getLastD),
  (``List.take, ``Primrec.list_take),
  (``List.drop, ``Primrec.list_drop),
  (``List.replicate, ``primrec₂_list_replicate),
  (``GetElem?.getElem?, ``Primrec.list_getElem?),
  (``List.getI, ``Primrec.list_getI),
  (``List.idxOf, ``Primrec.list_idxOf),
  (``BEq.beq, ``primrec₂_beq),
  (``Nat.pair, ``Primrec₂.natPair),
  (``HAdd.hAdd, ``Primrec.nat_add),
  (``Nat.add, ``Primrec.nat_add),
  (``HMul.hMul, ``Primrec.nat_mul),
  (``Nat.mul, ``Primrec.nat_mul),
  (``HSub.hSub, ``Primrec.nat_sub),
  (``Nat.sub, ``Primrec.nat_sub),
  (``HDiv.hDiv, ``Primrec.nat_div),
  (``Nat.div, ``Primrec.nat_div),
  (``HMod.hMod, ``Primrec.nat_mod),
  (``Nat.mod, ``Primrec.nat_mod),
  (``HPow.hPow, ``primrec_nat_pow),
  (``Nat.pow, ``primrec_nat_pow),
  (``Min.min, ``Primrec.nat_min),
  (``Nat.min, ``Primrec.nat_min),
  (``Max.max, ``Primrec.nat_max),
  (``Nat.max, ``Primrec.nat_max),
  (``Nat.choose, ``primrec_nat_choose),
  (``Bool.and, ``Primrec.and),
  (``and, ``Primrec.and),
  (``Bool.or, ``Primrec.or),
  (``or, ``Primrec.or),
  (``bne, ``primrec_bool_bne),
  (``Bool.xor, ``primrec_bool_xor),
  (``Nat.Partrec.Code.curry, ``Nat.Partrec.Code.primrec₂_curry),
  (``Nat.Partrec.Code.pair, ``Nat.Partrec.Code.primrec₂_pair),
  (``Nat.Partrec.Code.comp, ``Nat.Partrec.Code.primrec₂_comp),
  (``Nat.Partrec.Code.prec, ``Nat.Partrec.Code.primrec₂_prec)
]

/-- Compare the application heads of two expressions (ignoring universe levels on constants, and
matching identical local fvars). -/
private partial def headsMatch (a b : Expr) : Bool :=
  match a, b with
  | .proj t₁ i₁ inner₁, .proj t₂ i₂ inner₂ =>
    t₁ == t₂ && i₁ == i₂ && headsMatch inner₁.getAppFn inner₂.getAppFn
  | _, _ =>
    match a.constName?, b.constName? with
    | some na, some nb => na == nb
    | none, none => a == b
    | _, _ => false

private def asProj0 (e : Expr) : Option Expr :=
  match e with
  | .proj ``Prod 0 inner => some inner
  | _ => if e.isAppOfArity ``Prod.fst 3 then some e.appArg! else none

private def asProj1 (e : Expr) : Option Expr :=
  match e with
  | .proj ``Prod 1 inner => some inner
  | _ => if e.isAppOfArity ``Prod.snd 3 then some e.appArg! else none

private def isSndChain (p : Expr) : Nat → Expr → Bool
  | 0, e => e == p
  | n + 1, e => match asProj1 e with | some inner => isSndChain p n inner | none => false

private partial def countSndChain (p e : Expr) (acc : Nat := 0) : Option Nat :=
  if e == p then some acc
  else match asProj1 e with
    | some inner => countSndChain p inner (acc + 1)
    | none => none

/-- Detect exact right-nested uncurried arity `k ≥ 2` of `fun p => f ... p.1 p.2.1 ... p.2^(k-1)`. -/
private def uncurriedArity (tmFn : Expr) : MetaM Nat := do
  if !tmFn.isLambda then return 1
  lambdaBoundedTelescope tmFn 1 fun xs tmBody => do
    let p := xs[0]!
    let args := tmBody.getAppArgs
    if args.size < 2 then return 1
    let some m := countSndChain p args.back! | return 1
    let k := m + 1
    if m == 0 || args.size < k then return 1
    for j in [:m] do
      match asProj0 args[args.size - k + j]! with
      | some inner => if !isSndChain p j inner then return 1
      | none => return 1
    return k

/-- Build a right-nested `Primrec.pair` / `Computable.pair` proof term from concrete subgoal
metavariables `subMVars` (nonempty). -/
private def mkPairProof (isComp : Bool) (subMVars : Array Expr) : MetaM Expr := do
  let pairName := if isComp then ``Computable.pair else ``Primrec.pair
  let mut acc := subMVars.back!
  for i in [1:subMVars.size] do
    let sub := subMVars[subMVars.size - 1 - i]!
    acc ← mkAppM pairName #[sub, acc]
  return acc

/-- Build a right-nested product type `β₁ × (β₂ × ... × β_k)` from nonempty `types`. -/
private def mkRightProdType (types : Array Expr) : MetaM Expr := do
  let mut acc := types.back!
  for i in [1:types.size] do
    let ty := types[types.size - 1 - i]!
    acc ← mkAppM ``Prod #[ty, acc]
  return acc

/-- Try composing against an arbitrary user/context term `tm` by inspecting its elaborated type
head (`Primrec`, `Primrec₂`, `Computable`, `Computable₂`) and matching its target head against
`body.getAppFn` first to avoid expensive failed unifications. Supports arbitrary-arity right-nested
uncurried `Primrec`/`Computable` hypotheses as well as standard 1- and 2-arg forms. -/
private def tryComposeTerm (isComp : Bool) (x body : Expr) (tm : Term) : TacticM Bool := do
  let mvarId ← getMainGoal
  let bodyHead := body.getAppFn
  let saved ← saveState
  let e? ← try
    let e ← withoutRecover (Lean.Elab.Term.elabTerm tm none)
    pure (some e)
  catch _ =>
    pure none
  let some e := e? | do saved.restore; return false
  let ty ← instantiateMVars (← inferType e)
  let cls? := ty.getAppFn.constName?
  let tArgs := ty.getAppArgs
  let matched ← if tArgs.isEmpty then pure false else do
    let tmFn := tArgs.back!
    let tmHead ← lambdaTelescope tmFn fun _ tmBody => pure tmBody.getAppFn
    pure (headsMatch tmHead bodyHead)
  let arity ← if matched then uncurriedArity tArgs.back! else pure 1
  saved.restore
  if !matched then return false
  let liftTm : Term ←
    match isComp, cls? with
    | true, some ``Computable₂ => return ← tryRunTactic (← `(tactic| refine ($tm).comp ?_ ?_))
    | true, some ``Primrec₂ => return ← tryRunTactic (← `(tactic| refine ($tm).to_comp.comp ?_ ?_))
    | false, some ``Primrec₂ => return ← tryRunTactic (← `(tactic| refine ($tm).comp ?_ ?_))
    | true, some ``Computable => pure tm
    | true, some ``Primrec => `(Primrec.to_comp $tm)
    | false, some ``Primrec => pure tm
    | _, _ => return false
  if ← tryRunTactic (← `(tactic| exact $liftTm)) then return true
  if arity ≥ 2 then
    let bodyArgs := body.getAppArgs
    if bodyArgs.size >= arity then
      let saved2 ← saveState
      let ok ← try
        withTransparency .instances do
          let cls := if isComp then ``Computable else ``Primrec
          let argExprs := bodyArgs.extract (bodyArgs.size - arity) bodyArgs.size
          let argFns ← argExprs.mapM fun a => mkLambdaFVars #[x] a
          let argTypes ← argExprs.mapM fun a => inferType a
          mvarId.withContext do
            let subMVars ← argFns.mapM fun g => do
              mkFreshExprSyntheticOpaqueMVar (← mkAppM cls #[g])
            let pairPrf ← mkPairProof isComp subMVars
            let prodTy ← mkRightProdType argTypes
            let target ← instantiateMVars (← mvarId.getType)
            let codTy := target.getAppArgs[1]!
            let tmCls := cls?.get!
            let fnMVar ← mkFreshExprMVar (← mkArrow prodTy codTy)
            let expTy ← mkAppOptM tmCls #[some prodTy, some codTy, none, none, some fnMVar]
            let e' ← withoutRecover (Lean.Elab.Term.elabTerm tm (some expTy))
            Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
            let eLifted ←
              if isComp && tmCls == ``Primrec then mkAppM ``Primrec.to_comp #[e'] else pure e'
            let prf ← mkAppM (if isComp then ``Computable.comp else ``Primrec.comp) #[eLifted, pairPrf]
            if !(← isDefEq (← inferType prf) target) then
              saved2.restore; pure false
            else
              mvarId.assign (← instantiateMVars prf)
              replaceMainGoal (subMVars.map (·.mvarId!)).toList
              pure true
      catch _ =>
        saved2.restore
        pure false
      if ok then return true
  tryRunTactic (← `(tactic| refine ($liftTm).comp ?_))

private def isComputabilityDeclType (ty : Expr) : MetaM Bool := do
  let ty' ← instantiateMVars ty
  let nm? := ty'.getAppFn.constName?
  return nm? == some ``Primrec || nm? == some ``Primrec₂ ||
    nm? == some ``Computable || nm? == some ``Computable₂

/-- Try closing the goal directly from local context or explicit hints before eta-expanding. -/
private def tryDirectClose (isComp : Bool) (hints : Array Term) : TacticM Bool := do
  if ← tryRunTactic (← `(tactic| assumption)) then return true
  for h in hints do
    if ← tryRunTactic (← `(tactic| exact $h)) then return true
    if isComp then
      if ← tryRunTactic (← `(tactic| exact Primrec.to_comp $h)) then return true
      if ← tryRunTactic (← `(tactic| exact Primrec₂.to_comp $h)) then return true
  if isComp then
    let lctx ← getLCtx
    for decl in lctx do
      if !decl.isImplementationDetail && (← isComputabilityDeclType decl.type) then
        let id := mkIdent decl.userName
        if ← tryRunTactic (← `(tactic| exact Primrec.to_comp $id)) then return true
        if ← tryRunTactic (← `(tactic| exact Primrec₂.to_comp $id)) then return true
  return false

/-- Try composing against explicit hints and local hypotheses. -/
private def tryHintsAndContext (isComp : Bool) (x body : Expr)
    (hints : Array Term) : TacticM Bool := do
  for h in hints do
    if ← tryComposeTerm isComp x body h then return true
  let lctx ← getLCtx
  for decl in lctx do
    if !decl.isImplementationDetail && (← isComputabilityDeclType decl.type) then
      let id := mkIdent decl.userName
      if ← tryComposeTerm isComp x body id then return true
  return false

/-- Dispatch a single structural step on the main goal `(Primrec (fun x => body))` or
`(Computable (fun x => body))`. Returns the unfolding budget inherited by each child goal on success. -/
private partial def stepOneGoal (hints : Array Term) (unfoldFuel : Nat) : TacticM (Option Nat) := do
  let remaining (ok : Bool) := if ok then some unfoldFuel else none
  let mvarId ← getMainGoal
  mvarId.withContext do
    let target := (← instantiateMVars (← mvarId.getType)).consumeMData
    let headName? := target.getAppFn.constName?
    -- 1. Normalize `Primrec₂` and `Computable₂` to uncurried unary form
    if headName? == some ``Primrec₂ then
      return remaining (← tryRunTactic (← `(tactic| refine primrec₂_of_uncurry ?_)))
    if headName? == some ``Computable₂ then
      return remaining (← tryRunTactic (← `(tactic| refine computable₂_of_uncurry ?_)))
    let isComp ← match headName? with
      | some ``Primrec => pure false
      | some ``Computable => pure true
      | _ => return none
    let args := target.getAppArgs
    if args.size < 5 then return none
    let fn := args.back!
    -- 2. If `fn` is not a lambda, try direct hypothesis/hint match, otherwise eta-expand
    if !fn.isLambda then
      if ← tryDirectClose isComp hints then
        return some unfoldFuel
      let dom := args[0]!
      let etaFn := Expr.lam `x dom (mkApp fn (.bvar 0)) .default
      let newTarget := mkAppN target.getAppFn (args.set! (args.size - 1) etaFn)
      let mvarId' ← mvarId.replaceTargetDefEq newTarget
      replaceMainGoal [mvarId']
      return some unfoldFuel
    -- 3. Inspect `fun x => body`, zeta- and beta-reducing any `let` / thunk bindings
    lambdaBoundedTelescope fn 1 fun xs rawBody => do
      let x := xs[0]!
      let zBody ← Lean.Meta.zetaReduce rawBody
      let body ← Core.betaReduce zBody
      if body != rawBody then
        let newFn ← mkLambdaFVars #[x] body
        let newTarget := mkAppN target.getAppFn (args.set! (args.size - 1) newFn)
        let mvarId' ← mvarId.replaceTargetDefEq newTarget
        replaceMainGoal [mvarId']
        return some unfoldFuel
      -- Base Case A: `body` does not depend on `x`
      if !body.containsFVar x.fvarId! then
        let id := mkIdent (if isComp then ``Computable.const else ``Primrec.const)
        return remaining (← tryRunTactic (← `(tactic| exact $id _)))
      -- Base Case B: `body == x`
      if body == x then
        let idProof ← mkAppOptM (if isComp then ``Computable.id else ``Primrec.id)
          #[some args[0]!, some args[2]!]
        mvarId.assign idProof
        replaceMainGoal []
        return some unfoldFuel
      -- Primitive projections `.proj` (try explicit hints/context first on `Fin.val` wrappers)
      if let .proj typeName idx inner := body then
        let g ← mkLambdaFVars #[x] inner
        if typeName == ``Prod && idx == 0 then
          return remaining (← applyPrim1 isComp ``Primrec.fst g)
        if typeName == ``Prod && idx == 1 then
          return remaining (← applyPrim1 isComp ``Primrec.snd g)
        if typeName == ``Fin && idx == 0 then
          if ← tryHintsAndContext isComp x body hints then
            return some unfoldFuel
          return remaining (← applyPrim1 isComp ``Primrec.fin_val g)
      let appHead := body.getAppFn
      let appArgs := body.getAppArgs
      if let some cName := appHead.constName? then
        -- 3a. Mode-independent rewrites (`ite`, `Bool.rec`, `Option.elim`, `List.filter`, ...)
        for (opName, thmName) in rewriteTable do
          if cName == opName then
            if ← applyRewrite thmName then return some unfoldFuel
        -- 3b. Decidable propositions `decide P`
        if cName == ``Decidable.decide || cName == ``decide then
          if appArgs.size >= 1 then
            let prop ← Lean.Meta.zetaReduce appArgs[0]!.headBeta
            if let some pName := prop.getAppFn.constName? then
              for (opName, thmName) in decideRewriteTable do
                if pName == opName then
                  if ← applyRewrite thmName then return some unfoldFuel
              let pArgs := prop.getAppArgs
              if pArgs.size >= 2 then
                let g₁ ← mkLambdaFVars #[x] pArgs[pArgs.size - 2]!
                let g₂ ← mkLambdaFVars #[x] pArgs[pArgs.size - 1]!
                for (opName, relName) in decideBinTable do
                  if pName == opName then
                    if ← applyDecideBin isComp relName g₁ g₂ then return some unfoldFuel
        -- 3c. Higher-order & branching combinators
        for (opName, arity, primThm, compThm) in hoTable do
          if cName == opName then
            if ← applyPaired isComp arity primThm compThm then return some unfoldFuel
        -- 3d. 3-argument `Code.evaln`
        if cName == ``Nat.Partrec.Code.evaln then
          let tac ← if isComp then
            `(tactic| refine Nat.Partrec.Code.primrec_evaln.to_comp.comp ((Computable.pair ?_ ?_).pair ?_))
          else
            `(tactic| refine Nat.Partrec.Code.primrec_evaln.comp ((Primrec.pair ?_ ?_).pair ?_))
          if ← tryRunTactic tac then return some unfoldFuel
        -- 3e. `Fin.val`: try explicit hints/context first before projecting `Fin n`
        if cName == ``Fin.val then
          if ← tryHintsAndContext isComp x body hints then return some unfoldFuel
          if appArgs.size >= 1 then
            let g ← mkLambdaFVars #[x] appArgs.back!
            if ← applyPrim1 isComp ``Primrec.fin_val g then return some unfoldFuel
        -- 3f. First-order binary `Primrec₂` table (polymorphic & concrete, both modes)
        if appArgs.size >= 2 then
          let a₁ := appArgs[appArgs.size - 2]!
          let a₂Raw := appArgs[appArgs.size - 1]!
          let a₂ :=
            if (cName == ``HOrElse.hOrElse || cName == ``Option.orElse) &&
                a₂Raw.isLambda && a₂Raw.bindingDomain!.isConstOf ``Unit then
              a₂Raw.bindingBody!.instantiate1 (mkConst ``Unit.unit)
            else
              a₂Raw
          let g₁ ← mkLambdaFVars #[x] a₁
          let g₂ ← mkLambdaFVars #[x] a₂
          for (opName, thmName) in binTable do
            if cName == opName then
              if ← applyPrim2 isComp thmName g₁ g₂ then return some unfoldFuel
        -- 3g. First-order unary `Primrec` table (polymorphic & concrete, both modes)
        if appArgs.size >= 1 then
          let g ← mkLambdaFVars #[x] appArgs.back!
          for (opName, thmName) in unTable do
            if cName == opName then
              if ← applyPrim1 isComp thmName g then return some unfoldFuel
        -- 3h. Explicit hints and local hypotheses before unfolding `cName`
        if ← tryHintsAndContext isComp x body hints then
          return some unfoldFuel
        -- 3i. Controlled unfolding of non-stdlib user-defined functions
        let root := cName.getRoot
        let isStdPrimitive :=
          root == `Nat || root == `List || root == `Option || root == `Bool ||
          root == `Prod || root == `Sum || root == `Encodable || root == `Denumerable ||
          root == `Decidable
        if unfoldFuel > 0 && !isStdPrimitive then
          if ← tryRunTactic (← `(tactic| delta $(mkIdent cName))) then
            return some (unfoldFuel - 1)
          let saved ← saveState
          try
            let mvarId' ← Lean.Meta.unfoldTarget mvarId cName
            replaceMainGoal [mvarId']
            return some (unfoldFuel - 1)
          catch _ =>
            saved.restore
        return none
      else
        if ← tryHintsAndContext isComp x body hints then
          return some unfoldFuel
        return none

/-- Recursively solve all `Primrec` / `Computable` subgoals up to bounded depth. -/
partial def runComputabilityTac (hints : Array Term) (fuel : Nat := 160)
    (unfoldFuel : Nat := 6) : TacticM Unit := do
  if fuel == 0 then
    throwError "computability tactic exceeded recursion depth"
  let goals ← getUnsolvedGoals
  if goals.isEmpty then return
  for g in goals do
    setGoals [g]
    let some remaining ← stepOneGoal hints unfoldFuel |
      throwError m!"computability tactic stuck on goal:\n{← g.getType}"
    let subgoals ← getUnsolvedGoals
    for sg in subgoals do
      setGoals [sg]
      runComputabilityTac hints (fuel - 1) remaining
  setGoals []

end MetaEngine

end SOA.Solomonoff.Tactic

/-- Structural primitive-recursiveness tactic (`Primrec` and `Primrec₂`), accepting optional
auxiliary lemmas `primrec_tac [h₁, h₂]`. -/
syntax "primrec_tac" ("[" term,* "]")? : tactic

/-- Structural computability tactic (`Computable` and `Computable₂`), accepting optional
auxiliary lemmas `computable_tac [h₁, h₂]`. -/
syntax "computable_tac" ("[" term,* "]")? : tactic

private def elabPrimrecTac (hs : Array Lean.Term) : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty := (← Lean.instantiateMVars (← g.getType)).consumeMData
  let fn := ty.getAppFn.constName?
  if fn != some ``Primrec && fn != some ``Primrec₂ then
    Lean.Meta.throwTacticEx `primrec_tac g m!"expected `Primrec` or `Primrec₂` goal, got {ty}"
  SOA.Solomonoff.Tactic.runComputabilityTac hs

private def elabComputableTac (hs : Array Lean.Term) : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty := (← Lean.instantiateMVars (← g.getType)).consumeMData
  let fn := ty.getAppFn.constName?
  if fn == some ``Primrec || fn == some ``Primrec₂ then
    Lean.Meta.throwTacticEx `computable_tac g
      m!"goal is `Primrec`; use `primrec_tac` or convert via `Primrec.to_comp`"
  if fn != some ``Computable && fn != some ``Computable₂ then
    Lean.Meta.throwTacticEx `computable_tac g
      m!"expected `Computable` or `Computable₂` goal, got {ty}"
  SOA.Solomonoff.Tactic.runComputabilityTac hs

elab_rules : tactic
  | `(tactic| primrec_tac) => elabPrimrecTac #[]
  | `(tactic| primrec_tac [$[$hs],*]) => elabPrimrecTac hs
  | `(tactic| computable_tac) => elabComputableTac #[]
  | `(tactic| computable_tac [$[$hs],*]) => elabComputableTac hs

/-! ### 4. Unit Tests -/

section UnitTests

namespace SOA.Solomonoff.Tactic

private def lastOrZero (xs : List ℕ) := xs.getLastD 0
private def lastPair (xs : List ℕ) := (lastOrZero xs, lastOrZero xs.tail)

-- Each branch needs two unfoldings and a native getLastD step.
example : Primrec lastPair := by
  fail_if_success run_tac runComputabilityTac #[] (unfoldFuel := 1)
  run_tac runComputabilityTac #[] (unfoldFuel := 2)

end SOA.Solomonoff.Tactic

-- Arithmetic, projections, `Nat.size`, `Nat.choose`, and constants
example : Primrec (fun p : ℕ × ℕ => (p.1 * p.2 + p.1.size) / (p.2.pred + 2) + p.1.choose 2) := by
  primrec_tac

-- Booleans, decidable comparisons, `cond`, and `ite`
example : Primrec (fun p : ℕ × ℕ =>
    if p.1 ≤ p.2 ∧ p.1 ≠ 0 then
      bif (!decide (p.1 = p.2) && decide (p.1 < 10)) then p.1 + 1 else p.2 % 3
    else 0) := by
  primrec_tac

-- `List`, `Option`, `Sum`, `Encodable`, and `Code.curry`
example (c₀ : Nat.Partrec.Code) : Primrec (fun p : ℕ × List Bool =>
    let xs := (p.2.reverse ++ (List.range p.1).map (fun i => decide (i < p.1))).take (p.2.length + 1)
    let h := xs.headD false
    (Nat.Partrec.Code.curry c₀ (Encodable.encode (Sum.inl h : Bool ⊕ ℕ)),
      (Encodable.decode (α := List Bool) p.1).getD xs.tail)) := by
  primrec_tac

-- Binary `Primrec₂` and nested `List.flatMap` + `List.map`
example : Primrec₂ (fun (n : ℕ) (xs : List Bool) =>
    (List.range n).flatMap fun i => (xs.drop (i + 1)).map fun b => b || decide (i = 0)) := by
  primrec_tac

-- Context hypotheses and `Computable` composition (`Primrec` + `Computable` mixing)
example {f : ℕ → ℕ} {g : List Bool → ℕ}
    (hf : Computable f) (hg : Primrec g) :
    Computable (fun p : List Bool × ℕ =>
      ((Nat.Partrec.Code.evaln p.2 Nat.Partrec.Code.id (f (g p.1))).map fun v => v + 1).getD 0) := by
  computable_tac

-- Additional combinators: `List.IsPrefix`, `List.all`/`any`/`findIdx`/`countP`/`getD`/`getI`/`concat`,
-- `Sum.casesOn`, `List.casesOn`, `List.filterMap`, `List.foldl`, `Nat.findGreatest`, 3-arg uncurried
example : Primrec (fun p : List Bool × List Bool =>
    decide (p.1 <+: p.2) && p.1.all (fun x => !x) && p.2.any id) := by
  primrec_tac

example : Primrec (fun p : List Bool × ℕ =>
    (p.1.concat (p.1.getI p.2)).getD (p.1.findIdx id + p.1.countP id) false) := by
  primrec_tac

example : Primrec (fun p : ℕ ⊕ Bool =>
    (Sum.casesOn p (fun n => n + 1) (fun b => b.toNat) : ℕ)) := by
  primrec_tac

example : Primrec (fun l : List ℕ =>
    (List.casesOn l 0 (fun h _ => h + 1) : ℕ)) := by
  primrec_tac

example : Primrec (fun n : ℕ => Nat.findGreatest (fun k => k * k ≤ n) n) := by
  primrec_tac

example {f : ℕ → ℕ → Option ℕ} (hf : Computable₂ f) :
    Computable (fun p : ℕ × List ℕ =>
      (p.2.filterMap (f p.1)).foldl (fun acc x => acc + x) 0 +
        Nat.findGreatest (fun k => (f p.1 k).isSome) p.1) := by
  computable_tac

example {st : ℕ → ℕ → Bool → Bool} (hst : Primrec fun a : ℕ × ℕ × Bool => st a.1 a.2.1 a.2.2) :
    Primrec (fun p : ℕ × Bool => st p.1 (p.1 + 1) p.2) := by
  primrec_tac

example {st : ℕ → List Bool → Bool} (hst : Computable fun a : ℕ × List Bool => st a.1 a.2) :
    Computable (fun p : (ℕ × List Bool) × ℕ => st p.1.1 (p.1.2.take p.2 ++ [false])) := by
  computable_tac

-- Nested `Option.casesOn` with polymorphic `Primcodable` types (must not unfold `Computable`)
example {W O α : Type} [Primcodable W] [Primcodable O] [Primcodable α]
    {Wd : Unit → List Bool → Option (W × ℕ)} (hWd : Computable₂ Wd)
    {Bd : W → List Bool → Option (Option O × ℕ)} (hBd : Computable₂ Bd)
    {L : O → List Bool → List α} (hL : Computable₂ L) :
    Computable fun p : List Bool =>
      (Option.casesOn (Wd () p) [] fun wk =>
        Option.casesOn (Bd wk.1 (p.drop wk.2)) [] fun oj =>
          Option.casesOn oj.1 [] fun o => L o ((p.drop wk.2).drop oj.2) : List α) := by
  computable_tac

end UnitTests

#print axioms SOA.Solomonoff.Tactic.primrec_nat_size
#print axioms SOA.Solomonoff.Tactic.primrec_nat_choose
#print axioms SOA.Solomonoff.Tactic.primrec_of_fintype
#print axioms SOA.Solomonoff.Tactic.computable_of_fintype
#print axioms SOA.Solomonoff.Tactic.computable_list_map
