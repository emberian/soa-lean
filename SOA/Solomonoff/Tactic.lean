import SOA.Solomonoff.Basic
import Lean

/-!
# Structural Computability Tactics: `primrec_tac` and `computable_tac`

Syntax-directed `TacticM` elaborators that discharge `Primrec`, `Primrec₂`, `Computable`, and
`Computable₂` obligations by structural recursion on the target lambda body, replacing verbose
pointfree De Bruijn combinator chains (`Primrec.nat_add.comp (Primrec.snd.comp ...)`).

## Supported constructs

* **Variables, constants, and `let`-bindings**: identity `fun x => x`, arbitrary `x`-independent
  constants `fun _ => c`, and transparent `let` expressions (via `Meta.zetaReduce`).
* **Products & projections**: `(a, b)`, `.1` (`Prod.fst`), `.2` (`Prod.snd`), `Fin.val`.
* **Natural arithmetic**: `+`, `*`, `-`, `/`, `%`, `^`, `min`, `max`, `Nat.succ`, `Nat.pred`,
  `Nat.div2`, `Nat.bodd`, `Nat.sqrt`, `Nat.size`, `Nat.pair`, `Nat.unpair`, `Nat.choose`.
* **Booleans, decidable predicates & branching**: `!`, `&&`, `||`, `!=` / `xor`, `==` (`BEq.beq`),
  `Bool.toNat`, `decide (_ = _)`, `decide (_ ≠ _)`, `decide (_ < _)`, `decide (_ ≤ _)`,
  `decide (_ > _)`, `decide (_ ≥ _)`, `decide (¬ _)`, `decide (_ ∧ _)`, `decide (_ ∨ _)`,
  `bif ... then ... else ...` (`cond`), and `if ... then ... else ...` (`ite`).
* **`Option`, `Sum`, and `List` operations**: `none`, `some`, `Option.isSome`, `Option.getD`,
  `Option.bind`, `Option.map`, `Option.elim`, `Option.toList`, `<|>`, `Sum.inl`, `Sum.inr`,
  `[]`, `::`, `++`, `List.length`, `List.head?`, `List.headD`, `List.headI`, `List.tail`,
  `List.take`, `List.drop`, `List.reverse`, `List.range`, `List.flatten`, `List.sum`, `l[i]?`,
  `List.idxOf`, `List.map`, `List.flatMap`.
* **Gödel encodings & `Nat.Partrec.Code`**: `Encodable.encode`, `Encodable.decode`,
  `Primcodable.decode₂`, `Denumerable.ofNat`, `Code.curry`, `Code.pair`, `Code.comp`, `Code.prec`,
  `Code.rfind'`, and `Code.evaln`.
* **Context hypotheses, explicit hints, and local definitions**: composes against hypotheses in the
  local context (`hf : Primrec f`, `hg : Computable g`, etc.), optional hint lists
  `primrec_tac [h₁, h₂]` / `computable_tac [h₁, h₂]`, and unfolds user-defined functions up to a
  bounded depth when needed.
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

/-! ### 2. Expected-type-first compositional wrappers for `Primrec` and `Computable` -/

theorem primrec_eta {α σ : Type*} [Primcodable α] [Primcodable σ] {f : α → σ}
    (hf : Primrec fun a => f a) : Primrec f := hf

theorem computable_eta {α σ : Type*} [Primcodable α] [Primcodable σ] {f : α → σ}
    (hf : Computable fun a => f a) : Computable f := hf

theorem primrec₂_of_uncurry {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → β → σ} (hf : Primrec fun p : α × β => f p.1 p.2) : Primrec₂ f := hf.to₂

theorem computable₂_of_uncurry {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → β → σ} (hf : Computable fun p : α × β => f p.1 p.2) : Computable₂ f := hf.to₂

-- Projections and pairs
theorem primrec_fst {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {g : α → β × γ} (hg : Primrec g) : Primrec (fun a => (g a).1) := Primrec.fst.comp hg

theorem computable_fst {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {g : α → β × γ} (hg : Computable g) : Computable (fun a => (g a).1) := Computable.fst.comp hg

theorem primrec_snd {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {g : α → β × γ} (hg : Primrec g) : Primrec (fun a => (g a).2) := Primrec.snd.comp hg

theorem computable_snd {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {g : α → β × γ} (hg : Computable g) : Computable (fun a => (g a).2) := Computable.snd.comp hg

theorem primrec_fin_val {α : Type*} {n : ℕ} [Primcodable α]
    {g : α → Fin n} (hg : Primrec g) : Primrec (fun a => (g a).val) := Primrec.fin_val.comp hg

theorem computable_fin_val {α : Type*} {n : ℕ} [Primcodable α]
    {g : α → Fin n} (hg : Computable g) : Computable (fun a => (g a).val) :=
  Primrec.fin_val.to_comp.comp hg

-- Branching and decidable propositions
theorem primrec_bool_rec {α σ : Type*} [Primcodable α] [Primcodable σ]
    {b : α → Bool} {fls tru : α → σ}
    (hb : Primrec b) (hf : Primrec fls) (ht : Primrec tru) :
    Primrec (fun a => @Bool.rec (fun _ => σ) (fls a) (tru a) (b a)) :=
  (Primrec.cond hb ht hf).of_eq fun a => by cases b a <;> rfl

theorem computable_bool_rec {α σ : Type*} [Primcodable α] [Primcodable σ]
    {b : α → Bool} {fls tru : α → σ}
    (hb : Computable b) (hf : Computable fls) (ht : Computable tru) :
    Computable (fun a => @Bool.rec (fun _ => σ) (fls a) (tru a) (b a)) :=
  (Computable.cond hb ht hf).of_eq fun a => by cases b a <;> rfl

theorem primrec_bool_casesOn {α σ : Type*} [Primcodable α] [Primcodable σ]
    {b : α → Bool} {fls tru : α → σ}
    (hb : Primrec b) (hf : Primrec fls) (ht : Primrec tru) :
    Primrec (fun a => @Bool.casesOn (fun _ => σ) (b a) (fls a) (tru a)) :=
  (Primrec.cond hb ht hf).of_eq fun a => by cases b a <;> rfl

theorem computable_bool_casesOn {α σ : Type*} [Primcodable α] [Primcodable σ]
    {b : α → Bool} {fls tru : α → σ}
    (hb : Computable b) (hf : Computable fls) (ht : Computable tru) :
    Computable (fun a => @Bool.casesOn (fun _ => σ) (b a) (fls a) (tru a)) :=
  (Computable.cond hb ht hf).of_eq fun a => by cases b a <;> rfl

theorem primrec_ite_decide {α σ : Type*} [Primcodable α] [Primcodable σ]
    {p : α → Prop} [DecidablePred p] {f g : α → σ}
    (hp : Primrec fun a => decide (p a)) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => if p a then f a else g a) :=
  (Primrec.cond hp hf hg).of_eq fun a => by by_cases h : p a <;> simp [h]

theorem computable_ite_decide {α σ : Type*} [Primcodable α] [Primcodable σ]
    {p : α → Prop} [DecidablePred p] {f g : α → σ}
    (hp : Computable fun a => decide (p a)) (hf : Computable f) (hg : Computable g) :
    Computable (fun a => if p a then f a else g a) :=
  (Computable.cond hp hf hg).of_eq fun a => by by_cases h : p a <;> simp [h]

theorem primrec_decide_eq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a = g a)) := Primrec.eq.decide.comp hf hg

theorem computable_decide_eq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a = g a)) := Primrec.eq.decide.to_comp.comp hf hg

theorem primrec_decide_ne {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a ≠ g a)) :=
  (Primrec.not.comp (primrec_decide_eq hf hg)).of_eq fun a => by by_cases h : f a = g a <;> simp [h]

theorem computable_decide_ne {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a ≠ g a)) :=
  (Primrec.not.to_comp.comp (computable_decide_eq hf hg)).of_eq fun a => by
    by_cases h : f a = g a <;> simp [h]

theorem primrec_decide_nat_lt {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => decide (f a < g a)) :=
  Primrec.nat_lt.decide.comp hf hg

theorem computable_decide_nat_lt {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun a => decide (f a < g a)) :=
  Primrec.nat_lt.decide.to_comp.comp hf hg

theorem primrec_decide_nat_le {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => decide (f a ≤ g a)) :=
  Primrec.nat_le.decide.comp hf hg

theorem computable_decide_nat_le {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun a => decide (f a ≤ g a)) :=
  Primrec.nat_le.decide.to_comp.comp hf hg

theorem primrec_decide_nat_gt {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => decide (f a > g a)) :=
  primrec_decide_nat_lt hg hf

theorem computable_decide_nat_gt {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun a => decide (f a > g a)) :=
  computable_decide_nat_lt hg hf

theorem primrec_decide_nat_ge {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => decide (f a ≥ g a)) :=
  primrec_decide_nat_le hg hf

theorem computable_decide_nat_ge {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun a => decide (f a ≥ g a)) :=
  computable_decide_nat_le hg hf

theorem primrec_decide_not {α : Type*} [Primcodable α] {p : α → Prop} [DecidablePred p]
    (hp : Primrec fun a => decide (p a)) : Primrec (fun a => decide (¬ p a)) :=
  (Primrec.not.comp hp).of_eq fun a => by by_cases h : p a <;> simp [h]

theorem computable_decide_not {α : Type*} [Primcodable α] {p : α → Prop} [DecidablePred p]
    (hp : Computable fun a => decide (p a)) : Computable (fun a => decide (¬ p a)) :=
  (Primrec.not.to_comp.comp hp).of_eq fun a => by by_cases h : p a <;> simp [h]

theorem primrec_decide_and {α : Type*} [Primcodable α] {p q : α → Prop}
    [DecidablePred p] [DecidablePred q]
    (hp : Primrec fun a => decide (p a)) (hq : Primrec fun a => decide (q a)) :
    Primrec (fun a => decide (p a ∧ q a)) :=
  (Primrec.and.comp hp hq).of_eq fun a => by by_cases hp' : p a <;> by_cases hq' : q a <;> simp [hp', hq']

theorem computable_decide_and {α : Type*} [Primcodable α] {p q : α → Prop}
    [DecidablePred p] [DecidablePred q]
    (hp : Computable fun a => decide (p a)) (hq : Computable fun a => decide (q a)) :
    Computable (fun a => decide (p a ∧ q a)) :=
  (Primrec.and.to_comp.comp hp hq).of_eq fun a => by
    by_cases hp' : p a <;> by_cases hq' : q a <;> simp [hp', hq']

theorem primrec_decide_or {α : Type*} [Primcodable α] {p q : α → Prop}
    [DecidablePred p] [DecidablePred q]
    (hp : Primrec fun a => decide (p a)) (hq : Primrec fun a => decide (q a)) :
    Primrec (fun a => decide (p a ∨ q a)) :=
  (Primrec.or.comp hp hq).of_eq fun a => by by_cases hp' : p a <;> by_cases hq' : q a <;> simp [hp', hq']

theorem computable_decide_or {α : Type*} [Primcodable α] {p q : α → Prop}
    [DecidablePred p] [DecidablePred q]
    (hp : Computable fun a => decide (p a)) (hq : Computable fun a => decide (q a)) :
    Computable (fun a => decide (p a ∨ q a)) :=
  (Primrec.or.to_comp.comp hp hq).of_eq fun a => by
    by_cases hp' : p a <;> by_cases hq' : q a <;> simp [hp', hq']

-- Polymorphic Option, Sum, List, and Encoding wrappers
theorem primrec_encode {α β : Type*} [Primcodable α] [Primcodable β] {f : α → β}
    (hf : Primrec f) : Primrec (fun a => encode (f a)) := Primrec.encode.comp hf

theorem computable_encode {α β : Type*} [Primcodable α] [Primcodable β] {f : α → β}
    (hf : Computable f) : Computable (fun a => encode (f a)) := Computable.encode.comp hf

theorem primrec_decode {α β : Type*} [Primcodable α] [Primcodable β] {f : α → ℕ}
    (hf : Primrec f) : Primrec (fun a => decode (α := β) (f a)) := Primrec.decode.comp hf

theorem computable_decode {α β : Type*} [Primcodable α] [Primcodable β] {f : α → ℕ}
    (hf : Computable f) : Computable (fun a => decode (α := β) (f a)) := Computable.decode.comp hf

theorem primrec_decode₂ {α β : Type*} [Primcodable α] [Primcodable β] {f : α → ℕ}
    (hf : Primrec f) : Primrec (fun a => decode₂ β (f a)) := Primrec.decode₂.comp hf

theorem computable_decode₂ {α β : Type*} [Primcodable α] [Primcodable β] {f : α → ℕ}
    (hf : Computable f) : Computable (fun a => decode₂ β (f a)) :=
  Primrec.decode₂.to_comp.comp hf

theorem primrec_ofNat {α β : Type*} [Primcodable α] [Denumerable β] {f : α → ℕ}
    (hf : Primrec f) : Primrec (fun a => ofNat β (f a)) := (Primrec.ofNat β).comp hf

theorem computable_ofNat {α β : Type*} [Primcodable α] [Denumerable β] {f : α → ℕ}
    (hf : Computable f) : Computable (fun a => ofNat β (f a)) := (Computable.ofNat β).comp hf

theorem primrec_option_some {α β : Type*} [Primcodable α] [Primcodable β] {f : α → β}
    (hf : Primrec f) : Primrec (fun a => some (f a)) := Primrec.option_some.comp hf

theorem computable_option_some {α β : Type*} [Primcodable α] [Primcodable β] {f : α → β}
    (hf : Computable f) : Computable (fun a => some (f a)) := Computable.option_some.comp hf

theorem primrec_option_isSome {α β : Type*} [Primcodable α] [Primcodable β] {f : α → Option β}
    (hf : Primrec f) : Primrec (fun a => (f a).isSome) := Primrec.option_isSome.comp hf

theorem computable_option_isSome {α β : Type*} [Primcodable α] [Primcodable β] {f : α → Option β}
    (hf : Computable f) : Computable (fun a => (f a).isSome) :=
  Primrec.option_isSome.to_comp.comp hf

theorem primrec_option_toList {α β : Type*} [Primcodable α] [Primcodable β] {f : α → Option β}
    (hf : Primrec f) : Primrec (fun a => (f a).toList) := Primrec.optionToList.comp hf

theorem computable_option_toList {α β : Type*} [Primcodable α] [Primcodable β] {f : α → Option β}
    (hf : Computable f) : Computable (fun a => (f a).toList) :=
  Primrec.optionToList.to_comp.comp hf

theorem primrec_option_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Option β} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).getD (g a)) := Primrec.option_getD.comp hf hg

theorem computable_option_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Option β} {g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => (f a).getD (g a)) := Computable.option_getD hf hg

theorem primrec_option_orElse {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → Option β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a <|> g a) := Primrec.option_orElse.comp hf hg

theorem computable_option_orElse {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → Option β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a <|> g a) := Primrec.option_orElse.to_comp.comp hf hg

theorem primrec_option_bind {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → Option β} {g : α → β → Option σ}
    (hf : Primrec f) (hg : Primrec fun p : α × β => g p.1 p.2) :
    Primrec (fun a => (f a).bind (g a)) := Primrec.option_bind hf hg.to₂

theorem computable_option_bind {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → Option β} {g : α → β → Option σ}
    (hf : Computable f) (hg : Computable fun p : α × β => g p.1 p.2) :
    Computable (fun a => (f a).bind (g a)) := Computable.option_bind hf hg.to₂

theorem primrec_option_map {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → Option β} {g : α → β → σ}
    (hf : Primrec f) (hg : Primrec fun p : α × β => g p.1 p.2) :
    Primrec (fun a => (f a).map (g a)) := Primrec.option_map hf hg.to₂

theorem computable_option_map {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → Option β} {g : α → β → σ}
    (hf : Computable f) (hg : Computable fun p : α × β => g p.1 p.2) :
    Computable (fun a => (f a).map (g a)) := Computable.option_map hf hg.to₂

theorem primrec_option_elim {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {o : α → Option β} {f : α → σ} {g : α → β → σ}
    (ho : Primrec o) (hf : Primrec f) (hg : Primrec fun p : α × β => g p.1 p.2) :
    Primrec (fun a => (o a).elim (f a) (g a)) :=
  (Primrec.option_casesOn ho hf hg.to₂).of_eq fun a => by cases o a <;> rfl

theorem computable_option_elim {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {o : α → Option β} {f : α → σ} {g : α → β → σ}
    (ho : Computable o) (hf : Computable f) (hg : Computable fun p : α × β => g p.1 p.2) :
    Computable (fun a => (o a).elim (f a) (g a)) :=
  (Computable.option_casesOn ho hf hg.to₂).of_eq fun a => by cases o a <;> rfl

theorem primrec_sum_inl {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → β} (hf : Primrec f) : Primrec (fun a => (Sum.inl (f a) : β ⊕ γ)) :=
  Primrec.sumInl.comp hf

theorem computable_sum_inl {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → β} (hf : Computable f) : Computable (fun a => (Sum.inl (f a) : β ⊕ γ)) :=
  Computable.sumInl.comp hf

theorem primrec_sum_inr {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → γ} (hf : Primrec f) : Primrec (fun a => (Sum.inr (f a) : β ⊕ γ)) :=
  Primrec.sumInr.comp hf

theorem computable_sum_inr {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → γ} (hf : Computable f) : Computable (fun a => (Sum.inr (f a) : β ⊕ γ)) :=
  Computable.sumInr.comp hf

theorem primrec_list_cons {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} {g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a :: g a) := Primrec.list_cons.comp hf hg

theorem computable_list_cons {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} {g : α → List β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a :: g a) := Computable.list_cons.comp hf hg

theorem primrec_list_append {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a ++ g a) := Primrec.list_append.comp hf hg

theorem computable_list_append {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → List β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a ++ g a) := Computable.list_append.comp hf hg

theorem primrec_list_length {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List β}
    (hf : Primrec f) : Primrec (fun a => (f a).length) := Primrec.list_length.comp hf

theorem computable_list_length {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List β}
    (hf : Computable f) : Computable (fun a => (f a).length) := Computable.list_length.comp hf

theorem primrec_list_head? {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List β}
    (hf : Primrec f) : Primrec (fun a => (f a).head?) := Primrec.list_head?.comp hf

theorem computable_list_head? {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List β}
    (hf : Computable f) : Computable (fun a => (f a).head?) := Primrec.list_head?.to_comp.comp hf

theorem primrec_list_headD_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).headD (g a)) := primrec_list_headD.comp hf hg

theorem computable_list_headD_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => (f a).headD (g a)) := primrec_list_headD.to_comp.comp hf hg

theorem primrec_list_headI {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    {f : α → List β} (hf : Primrec f) : Primrec (fun a => (f a).headI) :=
  Primrec.list_headI.comp hf

theorem computable_list_headI {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    {f : α → List β} (hf : Computable f) : Computable (fun a => (f a).headI) :=
  Primrec.list_headI.to_comp.comp hf

theorem primrec_list_tail {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List β}
    (hf : Primrec f) : Primrec (fun a => (f a).tail) := Primrec.list_tail.comp hf

theorem computable_list_tail {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List β}
    (hf : Computable f) : Computable (fun a => (f a).tail) := Primrec.list_tail.to_comp.comp hf

theorem primrec_list_take {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {f : α → List β} (hn : Primrec n) (hf : Primrec f) :
    Primrec (fun a => (f a).take (n a)) := Primrec.list_take.comp hn hf

theorem computable_list_take {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {f : α → List β} (hn : Computable n) (hf : Computable f) :
    Computable (fun a => (f a).take (n a)) := Primrec.list_take.to_comp.comp hn hf

theorem primrec_list_drop {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {f : α → List β} (hn : Primrec n) (hf : Primrec f) :
    Primrec (fun a => (f a).drop (n a)) := Primrec.list_drop.comp hn hf

theorem computable_list_drop {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {f : α → List β} (hn : Computable n) (hf : Computable f) :
    Computable (fun a => (f a).drop (n a)) := Primrec.list_drop.to_comp.comp hn hf

theorem primrec_list_reverse {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List β}
    (hf : Primrec f) : Primrec (fun a => (f a).reverse) := Primrec.list_reverse.comp hf

theorem computable_list_reverse {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List β}
    (hf : Computable f) : Computable (fun a => (f a).reverse) := Computable.list_reverse.comp hf

theorem primrec_list_flatten {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List (List β)}
    (hf : Primrec f) : Primrec (fun a => (f a).flatten) := Primrec.list_flatten.comp hf

theorem computable_list_flatten {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List (List β)} (hf : Computable f) : Computable (fun a => (f a).flatten) :=
  Primrec.list_flatten.to_comp.comp hf

theorem primrec_list_getElem? {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {i : α → ℕ} (hf : Primrec f) (hi : Primrec i) :
    Primrec (fun a => (f a)[i a]?) := Primrec.list_getElem?.comp hf hi

theorem computable_list_getElem? {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {i : α → ℕ} (hf : Computable f) (hi : Computable i) :
    Computable (fun a => (f a)[i a]?) := Computable.list_getElem?.comp hf hi

theorem primrec_list_idxOf {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {x : α → β} {f : α → List β} (hx : Primrec x) (hf : Primrec f) :
    Primrec (fun a => (f a).idxOf (x a)) := Primrec.list_idxOf.comp hx hf

theorem computable_list_idxOf {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {x : α → β} {f : α → List β} (hx : Computable x) (hf : Computable f) :
    Computable (fun a => (f a).idxOf (x a)) := Primrec.list_idxOf.to_comp.comp hx hf

theorem primrec_beq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a == g a) := Primrec.beq.comp hf hg

theorem computable_beq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => f a == g a) := Primrec.beq.to_comp.comp hf hg

theorem primrec_list_map {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → σ}
    (hf : Primrec f) (hg : Primrec fun p : α × β => g p.1 p.2) :
    Primrec (fun a => (f a).map (g a)) := Primrec.list_map hf hg.to₂

private theorem nat_rec_map_take {β σ : Type*} (l : List β) (h : β → σ) :
    ∀ k ≤ l.length,
      (Nat.rec ([] : List σ) (fun i acc => (l[i]?).elim acc fun b => acc ++ [h b]) k) =
        (l.take k).map h
  | 0, _ => rfl
  | k + 1, hk => by
    change (l[k]?).elim
        (Nat.rec ([] : List σ) (fun i acc => (l[i]?).elim acc fun b => acc ++ [h b]) k)
        (fun b =>
          (Nat.rec ([] : List σ) (fun i acc => (l[i]?).elim acc fun b => acc ++ [h b]) k) ++ [h b]) =
      (l.take (k + 1)).map h
    rw [nat_rec_map_take l h k (by omega), List.getElem?_eq_getElem (by omega), Option.elim_some,
      ← List.take_append_getElem (by omega), List.map_append, List.map_singleton]

theorem computable_list_map {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → σ}
    (hf : Computable f) (hg : Computable fun p : α × β => g p.1 p.2) :
    Computable (fun a => (f a).map (g a)) := by
  have hstep : Computable fun p : α × ℕ × List σ =>
      ((f p.1)[p.2.1]?).elim p.2.2 (fun b => p.2.2 ++ [g p.1 b]) := by
    have ho : Computable fun p : α × ℕ × List σ => (f p.1)[p.2.1]? :=
      Computable.list_getElem?.comp (hf.comp Computable.fst)
        (Computable.fst.comp Computable.snd)
    have hnone : Computable fun p : α × ℕ × List σ => p.2.2 :=
      Computable.snd.comp Computable.snd
    have hsome : Computable fun q : (α × ℕ × List σ) × β =>
        q.1.2.2 ++ [g q.1.1 q.2] :=
      Computable.list_append.comp
        (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (Computable.list_cons.comp
          (hg.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
          (Computable.const []))
    exact computable_option_elim ho hnone hsome
  refine (Computable.nat_rec (Computable.list_length.comp hf) (Computable.const [])
    hstep.to₂).of_eq fun a => ?_
  simpa [List.take_length] using nat_rec_map_take (f a) (g a) (f a).length le_rfl

theorem primrec_list_flatMap {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → List σ}
    (hf : Primrec f) (hg : Primrec fun p : α × β => g p.1 p.2) :
    Primrec (fun a => (f a).flatMap (g a)) := Primrec.list_flatMap hf hg.to₂

theorem computable_list_flatMap {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → List σ}
    (hf : Computable f) (hg : Computable fun p : α × β => g p.1 p.2) :
    Computable (fun a => (f a).flatMap (g a)) :=
  (computable_list_flatten (computable_list_map hf hg)).of_eq fun _ =>
    List.flatMap_def.symm

theorem primrec_list_replicate {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {x : α → β} (hn : Primrec n) (hx : Primrec x) :
    Primrec (fun a => List.replicate (n a) (x a)) :=
  (Primrec.list_map (Primrec.list_range.comp hn) (hx.comp Primrec.fst).to₂).of_eq fun _ => by simp

theorem computable_list_replicate {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {x : α → β} (hn : Computable n) (hx : Computable x) :
    Computable (fun a => List.replicate (n a) (x a)) :=
  ((primrec_list_replicate Primrec.fst Primrec.snd).to₂).to_comp.comp hn hx

theorem primrec_bool_toNat : Primrec Bool.toNat := Primrec.dom_bool Bool.toNat
theorem primrec_bool_bne : Primrec₂ (@bne Bool _) := Primrec.dom_bool₂ bne

theorem primrec_code_evaln {α : Type*} [Primcodable α]
    {k : α → ℕ} {c : α → Nat.Partrec.Code} {n : α → ℕ}
    (hk : Primrec k) (hc : Primrec c) (hn : Primrec n) :
    Primrec (fun a => Nat.Partrec.Code.evaln (k a) (c a) (n a)) :=
  Nat.Partrec.Code.primrec_evaln.comp ((hk.pair hc).pair hn)

theorem computable_code_evaln {α : Type*} [Primcodable α]
    {k : α → ℕ} {c : α → Nat.Partrec.Code} {n : α → ℕ}
    (hk : Computable k) (hc : Computable c) (hn : Computable n) :
    Computable (fun a => Nat.Partrec.Code.evaln (k a) (c a) (n a)) :=
  Nat.Partrec.Code.primrec_evaln.to_comp.comp ((hk.pair hc).pair hn)

/-! ### 3. Syntax-Directed `TacticM` Engine for `primrec_tac` and `computable_tac` -/

section MetaEngine

open Lean Meta
open _root_.Lean.Elab.Tactic

/-- Try running a tactic script cleanly, rolling back both `MetaM` state and message log on
failure (with error recovery disabled so type mismatches throw rather than log). -/
private def tryRunTactic (tac : TSyntax `tactic) : TacticM Bool :=
  tryTactic (withoutRecover (evalTactic tac))

/-- Apply a concrete unary `Primrec` theorem name in either `Primrec` or `Computable` mode. -/
private def applyPrim1 (isComp : Bool) (thm : Name) : TacticM Bool := do
  let id := mkIdent thm
  if isComp then
    tryRunTactic (← `(tactic| refine (Primrec.to_comp $id).comp ?_))
  else
    tryRunTactic (← `(tactic| refine Primrec.comp $id ?_))

/-- Apply a concrete binary `Primrec₂` theorem name in either `Primrec` or `Computable` mode. -/
private def applyPrim2 (isComp : Bool) (thm : Name) : TacticM Bool := do
  let id := mkIdent thm
  if isComp then
    tryRunTactic (← `(tactic| refine (Primrec₂.to_comp $id).comp ?_ ?_))
  else
    tryRunTactic (← `(tactic| refine Primrec₂.comp $id ?_ ?_))

/-- Apply a mode-paired wrapper `(primThm, compThm)` of arity 1, 2, or 3. -/
private def applyPaired1 (isComp : Bool) (primThm compThm : Name) : TacticM Bool := do
  let id := mkIdent (if isComp then compThm else primThm)
  tryRunTactic (← `(tactic| refine $id ?_))

private def applyPaired2 (isComp : Bool) (primThm compThm : Name) : TacticM Bool := do
  let id := mkIdent (if isComp then compThm else primThm)
  tryRunTactic (← `(tactic| refine $id ?_ ?_))

private def applyPaired3 (isComp : Bool) (primThm compThm : Name) : TacticM Bool := do
  let id := mkIdent (if isComp then compThm else primThm)
  tryRunTactic (← `(tactic| refine $id ?_ ?_ ?_))

/-- Try composing against an arbitrary user/context term `tm` by inspecting its elaborated type
head (`Primrec`, `Primrec₂`, `Computable`, `Computable₂`) and matching its target head against
`bodyHead?` first to avoid expensive failed unifications. -/
private def tryComposeTerm (isComp : Bool) (bodyHead? : Option Name) (tm : Term) : TacticM Bool := do
  let some e ← tryTactic? (withoutRecover (elabTerm tm none)) | return false
  let ty ← instantiateMVars (← inferType e)
  let cls? := ty.getAppFn.constName?
  let tArgs := ty.getAppArgs
  if let some bName := bodyHead? then
    if tArgs.size > 0 then
      if let some fName := tArgs.back!.getAppFn.constName? then
        if fName != bName then return false
  if isComp then
    match cls? with
    | some ``Computable₂ =>
      tryRunTactic (← `(tactic| refine Computable₂.comp $tm ?_ ?_))
    | some ``Computable =>
      tryRunTactic (← `(tactic| refine Computable.comp $tm ?_))
    | some ``Primrec₂ =>
      tryRunTactic (← `(tactic| refine (Primrec₂.to_comp $tm).comp ?_ ?_))
    | some ``Primrec =>
      tryRunTactic (← `(tactic| refine (Primrec.to_comp $tm).comp ?_))
    | _ => return false
  else
    match cls? with
    | some ``Primrec₂ =>
      tryRunTactic (← `(tactic| refine Primrec₂.comp $tm ?_ ?_))
    | some ``Primrec =>
      tryRunTactic (← `(tactic| refine Primrec.comp $tm ?_))
    | _ => return false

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
private def tryHintsAndContext (isComp : Bool) (bodyHead? : Option Name)
    (hints : Array Term) : TacticM Bool := do
  for h in hints do
    if ← tryComposeTerm isComp bodyHead? h then return true
  let lctx ← getLCtx
  for decl in lctx do
    if !decl.isImplementationDetail && (← isComputabilityDeclType decl.type) then
      let id := mkIdent decl.userName
      if ← tryComposeTerm isComp bodyHead? id then return true
  return false

/-- Dispatch a single structural step on the main goal `(Primrec (fun x => body))` or
`(Computable (fun x => body))`. Returns `true` if the goal was closed or refined into subgoals. -/
private partial def stepOneGoal (hints : Array Term) (unfoldFuel : Nat) : TacticM Bool := do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let target ← instantiateMVars (← mvarId.getType)
    let headName? := target.getAppFn.constName?
    -- 1. Normalize `Primrec₂` and `Computable₂` to uncurried unary form
    if headName? == some ``Primrec₂ then
      return ← tryRunTactic (← `(tactic| refine primrec₂_of_uncurry ?_))
    if headName? == some ``Computable₂ then
      return ← tryRunTactic (← `(tactic| refine computable₂_of_uncurry ?_))
    let isComp ← match headName? with
      | some ``Primrec => pure false
      | some ``Computable => pure true
      | _ => return false
    let args := target.getAppArgs
    if args.size < 5 then return false
    let fn := args.back!
    -- 2. If `fn` is not a lambda, try direct hypothesis/hint match, otherwise eta-expand
    if !fn.isLambda then
      if ← tryDirectClose isComp hints then
        return true
      return ← tryRunTactic (← `(tactic|
        refine $(mkIdent (if isComp then ``computable_eta else ``primrec_eta)) ?_))
    -- 4. Inspect `fun x => body`, zeta- and beta-reducing any `let` / thunk bindings
    let stepped? ← lambdaBoundedTelescope fn 1 fun xs rawBody => do
      let x := xs[0]!
      let zBody ← Lean.Meta.zetaReduce rawBody
      let body ← Core.betaReduce zBody
      if body != rawBody then
        let newFn ← mkLambdaFVars #[x] body
        let newTarget ← mkAppOptM (if isComp then ``Computable else ``Primrec)
          #[none, none, none, none, some newFn]
        let mvarId' ← mvarId.replaceTargetDefEq newTarget
        replaceMainGoal [mvarId']
        return some true
      -- Base Case A: `body` does not depend on `x`
      if !body.containsFVar x.fvarId! then
        if isComp then
          return some (← tryRunTactic (← `(tactic| exact Computable.const _)))
        else
          return some (← tryRunTactic (← `(tactic| exact Primrec.const _)))
      -- Base Case B: `body == x`
      if body == x then
        if isComp then
          return some (← tryRunTactic (← `(tactic| exact Computable.id)))
        else
          return some (← tryRunTactic (← `(tactic| exact Primrec.id)))
      -- Primitive projections `.proj`
      if let .proj typeName idx _ := body then
        if typeName == ``Prod && idx == 0 then
          return some (← applyPaired1 isComp ``primrec_fst ``computable_fst)
        if typeName == ``Prod && idx == 1 then
          return some (← applyPaired1 isComp ``primrec_snd ``computable_snd)
        if typeName == ``Fin && idx == 0 then
          return some (← applyPaired1 isComp ``primrec_fin_val ``computable_fin_val)
      let appHead := body.getAppFn
      let appArgs := body.getAppArgs
      if let some cName := appHead.constName? then
        -- Branching (`cond`, `bif` = `Bool.rec`, and `ite`)
        if cName == ``cond then
          let id := mkIdent (if isComp then ``Computable.cond else ``Primrec.cond)
          if ← tryRunTactic (← `(tactic| refine $id ?_ ?_ ?_)) then return some true
        if cName == ``Bool.rec then
          if ← applyPaired3 isComp ``primrec_bool_rec ``computable_bool_rec then
            return some true
        if cName == ``Bool.casesOn then
          if ← applyPaired3 isComp ``primrec_bool_casesOn ``computable_bool_casesOn then
            return some true
        if cName == ``ite then
          if ← applyPaired3 isComp ``primrec_ite_decide ``computable_ite_decide then
            return some true
        -- Decidable propositions `decide P`
        if cName == ``Decidable.decide || cName == ``decide then
          if appArgs.size >= 1 then
            let prop ← Lean.Meta.zetaReduce appArgs[0]!.headBeta
            if let some pName := prop.getAppFn.constName? then
              if pName == ``Eq then
                if ← applyPaired2 isComp ``primrec_decide_eq ``computable_decide_eq then
                  return some true
              if pName == ``Ne then
                if ← applyPaired2 isComp ``primrec_decide_ne ``computable_decide_ne then
                  return some true
              if pName == ``LT.lt then
                if ← applyPaired2 isComp ``primrec_decide_nat_lt ``computable_decide_nat_lt then
                  return some true
              if pName == ``LE.le then
                if ← applyPaired2 isComp ``primrec_decide_nat_le ``computable_decide_nat_le then
                  return some true
              if pName == ``GT.gt then
                if ← applyPaired2 isComp ``primrec_decide_nat_gt ``computable_decide_nat_gt then
                  return some true
              if pName == ``GE.ge then
                if ← applyPaired2 isComp ``primrec_decide_nat_ge ``computable_decide_nat_ge then
                  return some true
              if pName == ``Not then
                if ← applyPaired1 isComp ``primrec_decide_not ``computable_decide_not then
                  return some true
              if pName == ``And then
                if ← applyPaired2 isComp ``primrec_decide_and ``computable_decide_and then
                  return some true
              if pName == ``Or then
                if ← applyPaired2 isComp ``primrec_decide_or ``computable_decide_or then
                  return some true
        -- Higher-order Option / List combinators
        if cName == ``List.map then
          if ← applyPaired2 isComp ``primrec_list_map ``computable_list_map then return some true
        if cName == ``List.flatMap then
          if ← applyPaired2 isComp ``primrec_list_flatMap ``computable_list_flatMap then
            return some true
        if cName == ``Option.bind then
          if ← applyPaired2 isComp ``primrec_option_bind ``computable_option_bind then
            return some true
        if cName == ``Option.map then
          if ← applyPaired2 isComp ``primrec_option_map ``computable_option_map then
            return some true
        if cName == ``Option.elim then
          if ← applyPaired3 isComp ``primrec_option_elim ``computable_option_elim then
            return some true
        if cName == ``Bind.bind then
          if ← applyPaired2 isComp ``primrec_option_bind ``computable_option_bind then
            return some true
          if ← applyPaired2 isComp ``primrec_list_flatMap ``computable_list_flatMap then
            return some true
        -- 3-argument `Code.evaln`
        if cName == ``Nat.Partrec.Code.evaln then
          if ← applyPaired3 isComp ``primrec_code_evaln ``computable_code_evaln then
            return some true
        -- Polymorphic expected-type-first wrappers
        if cName == ``Prod.fst then
          if ← applyPaired1 isComp ``primrec_fst ``computable_fst then return some true
        if cName == ``Prod.snd then
          if ← applyPaired1 isComp ``primrec_snd ``computable_snd then return some true
        if cName == ``Prod.mk then
          let id := mkIdent (if isComp then ``Computable.pair else ``Primrec.pair)
          if ← tryRunTactic (← `(tactic| refine $id ?_ ?_)) then return some true
        if cName == ``Fin.val then
          if ← applyPaired1 isComp ``primrec_fin_val ``computable_fin_val then return some true
        if cName == ``Encodable.encode then
          if ← applyPaired1 isComp ``primrec_encode ``computable_encode then return some true
        if cName == ``Encodable.decode then
          if ← applyPaired1 isComp ``primrec_decode ``computable_decode then return some true
        if cName == ``Encodable.decode₂ then
          if ← applyPaired1 isComp ``primrec_decode₂ ``computable_decode₂ then return some true
        if cName == ``Denumerable.ofNat then
          if ← applyPaired1 isComp ``primrec_ofNat ``computable_ofNat then return some true
        if cName == ``Option.some then
          if ← applyPaired1 isComp ``primrec_option_some ``computable_option_some then
            return some true
        if cName == ``Option.isSome then
          if ← applyPaired1 isComp ``primrec_option_isSome ``computable_option_isSome then
            return some true
        if cName == ``Option.toList then
          if ← applyPaired1 isComp ``primrec_option_toList ``computable_option_toList then
            return some true
        if cName == ``Option.getD then
          if ← applyPaired2 isComp ``primrec_option_getD ``computable_option_getD then
            return some true
        if cName == ``HOrElse.hOrElse || cName == ``Option.orElse then
          if ← applyPaired2 isComp ``primrec_option_orElse ``computable_option_orElse then
            return some true
        if cName == ``Sum.inl then
          if ← applyPaired1 isComp ``primrec_sum_inl ``computable_sum_inl then return some true
        if cName == ``Sum.inr then
          if ← applyPaired1 isComp ``primrec_sum_inr ``computable_sum_inr then return some true
        if cName == ``List.cons then
          if ← applyPaired2 isComp ``primrec_list_cons ``computable_list_cons then return some true
        if cName == ``HAppend.hAppend || cName == ``List.append then
          if ← applyPaired2 isComp ``primrec_list_append ``computable_list_append then
            return some true
        if cName == ``List.length then
          if ← applyPaired1 isComp ``primrec_list_length ``computable_list_length then
            return some true
        if cName == ``List.head? then
          if ← applyPaired1 isComp ``primrec_list_head? ``computable_list_head? then
            return some true
        if cName == ``List.headD then
          if ← applyPaired2 isComp ``primrec_list_headD_comp ``computable_list_headD_comp then
            return some true
        if cName == ``List.headI then
          if ← applyPaired1 isComp ``primrec_list_headI ``computable_list_headI then
            return some true
        if cName == ``List.tail then
          if ← applyPaired1 isComp ``primrec_list_tail ``computable_list_tail then return some true
        if cName == ``List.take then
          if ← applyPaired2 isComp ``primrec_list_take ``computable_list_take then return some true
        if cName == ``List.drop then
          if ← applyPaired2 isComp ``primrec_list_drop ``computable_list_drop then return some true
        if cName == ``List.replicate then
          if ← applyPaired2 isComp ``primrec_list_replicate ``computable_list_replicate then
            return some true
        if cName == ``List.reverse then
          if ← applyPaired1 isComp ``primrec_list_reverse ``computable_list_reverse then
            return some true
        if cName == ``List.flatten then
          if ← applyPaired1 isComp ``primrec_list_flatten ``computable_list_flatten then
            return some true
        if cName == ``GetElem?.getElem? then
          if ← applyPaired2 isComp ``primrec_list_getElem? ``computable_list_getElem? then
            return some true
        if cName == ``List.idxOf then
          if ← applyPaired2 isComp ``primrec_list_idxOf ``computable_list_idxOf then
            return some true
        if cName == ``BEq.beq then
          if ← applyPaired2 isComp ``primrec_beq ``computable_beq then return some true
        -- Concrete-type `Nat`, `Bool`, `List`, and `Code` primitives
        let binTable : Array (Name × Name) := #[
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
          (``Bool.xor, ``primrec_bool_bne),
          (``Nat.Partrec.Code.curry, ``Nat.Partrec.Code.primrec₂_curry),
          (``Nat.Partrec.Code.pair, ``Nat.Partrec.Code.primrec₂_pair),
          (``Nat.Partrec.Code.comp, ``Nat.Partrec.Code.primrec₂_comp),
          (``Nat.Partrec.Code.prec, ``Nat.Partrec.Code.primrec₂_prec)
        ]
        for (opName, thmName) in binTable do
          if cName == opName then
            if ← applyPrim2 isComp thmName then return some true
        let unTable : Array (Name × Name) := #[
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
          (``List.range, ``Primrec.list_range),
          (``Nat.Partrec.Code.rfind', ``Nat.Partrec.Code.primrec_rfind')
        ]
        for (opName, thmName) in unTable do
          if cName == opName then
            if ← applyPrim1 isComp thmName then return some true
        if cName == ``List.sum then
          if isComp then
            if ← tryRunTactic (← `(tactic| refine Primrec.to_comp (Primrec.list_sum ?_))) then
              return some true
          else
            if ← tryRunTactic (← `(tactic| refine Primrec.list_sum ?_)) then return some true
        -- Try explicit hints and local hypotheses before unfolding `cName`
        if ← tryHintsAndContext isComp (some cName) hints then
          return some true
        -- Controlled unfolding of non-stdlib user-defined functions (`dsimp only` first to avoid
        -- traversing large `Primcodable` instances, falling back to `unfoldTarget` for eqns)
        let root := cName.getRoot
        let isStdPrimitive :=
          root == `Nat || root == `List || root == `Option || root == `Bool ||
          root == `Prod || root == `Sum || root == `Encodable || root == `Denumerable
        if unfoldFuel > 0 && !isStdPrimitive then
          if ← tryRunTactic (← `(tactic| delta $(mkIdent cName))) then
            return some true
          let saved ← saveState
          try
            let mvarId' ← Lean.Meta.unfoldTarget mvarId cName
            replaceMainGoal [mvarId']
            return some true
          catch _ =>
            saved.restore
        return some false
      else
        if ← tryHintsAndContext isComp none hints then
          return some true
        return some false
    return stepped?.getD false

/-- Recursively solve all `Primrec` / `Computable` subgoals up to bounded depth. -/
partial def runComputabilityTac (hints : Array Term) (fuel : Nat := 80)
    (unfoldFuel : Nat := 6) : TacticM Unit := do
  if fuel == 0 then
    throwError "computability tactic exceeded recursion depth"
  let goals ← getUnsolvedGoals
  if goals.isEmpty then return
  for g in goals do
    setGoals [g]
    let ok ← stepOneGoal hints unfoldFuel
    if !ok then
      throwError m!"computability tactic stuck on goal:\n{← g.getType}"
    let subgoals ← getUnsolvedGoals
    for sg in subgoals do
      setGoals [sg]
      runComputabilityTac hints (fuel - 1) unfoldFuel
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
  let ty ← Lean.instantiateMVars (← g.getType)
  let fn := ty.getAppFn.constName?
  if fn != some ``Primrec && fn != some ``Primrec₂ then
    Lean.Meta.throwTacticEx `primrec_tac g m!"expected `Primrec` or `Primrec₂` goal, got {ty}"
  SOA.Solomonoff.Tactic.runComputabilityTac hs

private def elabComputableTac (hs : Array Lean.Term) : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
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
theorem unitTest_computable_mix {f : ℕ → ℕ} {g : List Bool → ℕ}
    (hf : Computable f) (hg : Primrec g) :
    Computable (fun p : List Bool × ℕ =>
      ((Nat.Partrec.Code.evaln p.2 Nat.Partrec.Code.id (f (g p.1))).map fun v => v + 1).getD 0) := by
  computable_tac

end UnitTests

#print axioms SOA.Solomonoff.Tactic.primrec_nat_size
#print axioms SOA.Solomonoff.Tactic.primrec_nat_choose
#print axioms SOA.Solomonoff.Tactic.computable_list_map
#print axioms unitTest_computable_mix
