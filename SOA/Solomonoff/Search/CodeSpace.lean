import SOA.Solomonoff.Prefix.Bounds
import SOA.Solomonoff.Search.Levin
import SOA.Solomonoff.Tactic

set_option autoImplicit false

/-!
# Polish Code Space, `Code.evaln` Fuel Helpers, and `PrefixMachine.toProgramSpace`

This module defines the prefix-free Polish encoding of `Nat.Partrec.Code` (`treeCode`, `codeLen`),
proves Kraft's inequality over all codes (`codeProgramSpace`), collects reusable `Code.evaln`
composition and finite-register fuel-bound lemmas (`evaln_comp_of_mem`, `Code.exists_evaln_finset`,
`Code.exists_evaln_finset_of_partrec`), and bridges `SOA.Solomonoff.PrefixMachine` to
`SOA.Solomonoff.Search.ProgramSpace` (`PrefixMachine.toProgramSpace`, `KP_le_kt_prefixOutputTask`,
`exists_kt_prefixOutputTask_le_KP_add`, and `kt_comp_le_add`).
-/

namespace SOA.Bounded

open Finset Encodable Denumerable InformationTheory
open Nat.Partrec (Code)
open SOA.Solomonoff SOA.Solomonoff.Search

deriving instance DecidableEq for Nat.Partrec.Code

/-! ### 1. Prefix-free Polish encoding of `Nat.Partrec.Code` -/

/-- Self-delimiting Polish (preorder) binary encoding of `Nat.Partrec.Code`. Each of the 8 AST
constructors is tagged by a 3-bit header followed by the encodings of its subtrees (0, 1, or 2). -/
def treeCode : Code → List Bool
  | .zero => [false, false, false]
  | .succ => [false, false, true]
  | .left => [false, true, false]
  | .right => [false, true, true]
  | .pair cf cg => [true, false, false] ++ treeCode cf ++ treeCode cg
  | .comp cf cg => [true, false, true] ++ treeCode cf ++ treeCode cg
  | .prec cf cg => [true, true, false] ++ treeCode cf ++ treeCode cg
  | .rfind' cf => [true, true, true] ++ treeCode cf

theorem computable_treeCode : Computable treeCode := by
  have hcat (tag : List Bool) :
      Computable₂ fun (_ : Code) (p : Code × Code × List Bool × List Bool) =>
        tag ++ p.2.2.1 ++ p.2.2.2 := by
    computable_tac
  have h := Code.computable_recOn (α := Code) (σ := List Bool) Computable.id
    (Computable.const [false, false, false])
    (Computable.const [false, false, true])
    (Computable.const [false, true, false])
    (Computable.const [false, true, true])
    (hcat [true, false, false])
    (hcat [true, false, true])
    (hcat [true, true, false])
    (show Computable₂ fun (_ : Code) (p : Code × List Bool) =>
      [true, true, true] ++ p.2 by computable_tac)
  refine h.of_eq fun c => ?_
  dsimp only [id]
  induction c with
  | zero | succ | left | right => rfl
  | pair cf cg ihf ihg =>
    dsimp only [treeCode]
    rw [ihf, ihg]
  | comp cf cg ihf ihg =>
    dsimp only [treeCode]
    rw [ihf, ihg]
  | prec cf cg ihf ihg =>
    dsimp only [treeCode]
    rw [ihf, ihg]
  | rfind' cf ihf =>
    dsimp only [treeCode]
    rw [ihf]

/-- Prefix-free bit length of a `Nat.Partrec.Code`. -/
def codeLen (c : Code) : ℕ := (treeCode c).length

@[simp] theorem codeLen_zero : codeLen .zero = 3 := rfl
@[simp] theorem codeLen_succ : codeLen .succ = 3 := rfl
@[simp] theorem codeLen_left : codeLen .left = 3 := rfl
@[simp] theorem codeLen_right : codeLen .right = 3 := rfl
@[simp] theorem codeLen_id : codeLen Code.id = 9 := rfl

@[simp] theorem codeLen_pair (cf cg : Code) :
    codeLen (.pair cf cg) = 3 + codeLen cf + codeLen cg := by
  simp [codeLen, treeCode]; omega

@[simp] theorem codeLen_comp (cf cg : Code) :
    codeLen (.comp cf cg) = 3 + codeLen cf + codeLen cg := by
  simp [codeLen, treeCode]; omega

@[simp] theorem codeLen_prec (cf cg : Code) :
    codeLen (.prec cf cg) = 3 + codeLen cf + codeLen cg := by
  simp [codeLen, treeCode]; omega

@[simp] theorem codeLen_rfind' (cf : Code) :
    codeLen (.rfind' cf) = 3 + codeLen cf := by
  simp [codeLen, treeCode]; omega

theorem three_le_codeLen (c : Code) : 3 ≤ codeLen c := by
  cases c <;> simp [codeLen, treeCode]

/-- Unique-prefix-parsing lemma for `treeCode`: if `treeCode c₁ ++ r₁ = treeCode c₂ ++ r₂`, then
`c₁ = c₂` and `r₁ = r₂`. -/
theorem treeCode_append_inj (c₁ : Code) :
    ∀ (c₂ : Code) (r₁ r₂ : List Bool),
      treeCode c₁ ++ r₁ = treeCode c₂ ++ r₂ → c₁ = c₂ ∧ r₁ = r₂ := by
  induction c₁ with
  | zero =>
    intro c₂ r₁ r₂ h
    cases c₂ <;> simp [treeCode] at h
    exact ⟨rfl, h⟩
  | succ =>
    intro c₂ r₁ r₂ h
    cases c₂ <;> simp [treeCode] at h
    exact ⟨rfl, h⟩
  | left =>
    intro c₂ r₁ r₂ h
    cases c₂ <;> simp [treeCode] at h
    exact ⟨rfl, h⟩
  | right =>
    intro c₂ r₁ r₂ h
    cases c₂ <;> simp [treeCode] at h
    exact ⟨rfl, h⟩
  | pair cf₁ cg₁ ihf ihg =>
    intro c₂ r₁ r₂ h
    cases c₂ <;> simp [treeCode, List.append_assoc] at h
    rename_i cf₂ cg₂
    obtain ⟨rfl, h'⟩ := ihf cf₂ _ _ h
    obtain ⟨rfl, rfl⟩ := ihg cg₂ _ _ h'
    exact ⟨rfl, rfl⟩
  | comp cf₁ cg₁ ihf ihg =>
    intro c₂ r₁ r₂ h
    cases c₂ <;> simp [treeCode, List.append_assoc] at h
    rename_i cf₂ cg₂
    obtain ⟨rfl, h'⟩ := ihf cf₂ _ _ h
    obtain ⟨rfl, rfl⟩ := ihg cg₂ _ _ h'
    exact ⟨rfl, rfl⟩
  | prec cf₁ cg₁ ihf ihg =>
    intro c₂ r₁ r₂ h
    cases c₂ <;> simp [treeCode, List.append_assoc] at h
    rename_i cf₂ cg₂
    obtain ⟨rfl, h'⟩ := ihf cf₂ _ _ h
    obtain ⟨rfl, rfl⟩ := ihg cg₂ _ _ h'
    exact ⟨rfl, rfl⟩
  | rfind' cf₁ ihf =>
    intro c₂ r₁ r₂ h
    cases c₂ <;> simp [treeCode, List.append_assoc] at h
    rename_i cf₂
    obtain ⟨rfl, rfl⟩ := ihf cf₂ _ _ h
    exact ⟨rfl, rfl⟩

theorem treeCode_injective : Function.Injective treeCode := fun c₁ c₂ h =>
  (treeCode_append_inj c₁ c₂ [] [] (by simp [h])).1

theorem isPrefixFree_range_treeCode : IsPrefixFree (Set.range treeCode) := by
  rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ ⟨t, ht⟩
  have h := treeCode_append_inj c₁ c₂ t [] (by simpa using ht)
  rw [h.1]

/-- Finite set of all `Code`s with exact Polish length `codeLen c = l`. -/
def codesExact : ℕ → Finset Code
  | 0 | 1 | 2 => ∅
  | 3 => {Code.zero, Code.succ, Code.left, Code.right}
  | m + 4 =>
    (codesExact (m + 1)).image Code.rfind' ∪
      (univ : Finset (Fin (m + 2))).biUnion fun k =>
        let pairs := codesExact k.val ×ˢ codesExact (m + 1 - k.val)
        pairs.image (fun p => Code.pair p.1 p.2) ∪
          pairs.image (fun p => Code.comp p.1 p.2) ∪
          pairs.image (fun p => Code.prec p.1 p.2)
termination_by l => l

private theorem mem_codesExact {l : ℕ} {c : Code} : c ∈ codesExact l ↔ codeLen c = l := by
  induction l using Nat.strong_induction_on generalizing c with
  | ind l ih =>
    rcases l with _ | _ | _ | _ | m
    · rw [codesExact]; simp; have := three_le_codeLen c; omega
    · rw [codesExact]; simp; have := three_le_codeLen c; omega
    · rw [codesExact]; simp; have := three_le_codeLen c; omega
    · rw [codesExact]
      cases c with
      | zero | succ | left | right => simp
      | rfind' cf => simp; have := three_le_codeLen cf; omega
      | pair cf cg => simp; have := three_le_codeLen cf; omega
      | comp cf cg => simp; have := three_le_codeLen cf; omega
      | prec cf cg => simp; have := three_le_codeLen cf; omega
    · change c ∈ codesExact (m + 4) ↔ codeLen c = m + 4
      rw [codesExact]
      cases c with
      | zero | succ | left | right => simp
      | rfind' cf =>
        simp only [mem_union, mem_image, Code.rfind'.injEq, exists_eq_right, mem_biUnion,
          mem_univ, mem_product, reduceCtorEq, and_false, exists_false,
          or_false, codeLen_rfind']
        rw [ih (m + 1) (by omega)]
        omega
      | pair cf cg =>
        simp only [mem_union, mem_image, reduceCtorEq, and_false, exists_false, false_or,
          mem_biUnion, mem_univ, true_and, mem_product, Prod.exists, Code.pair.injEq, or_false,
          codeLen_pair]
        constructor
        · rintro ⟨k, a, b, ⟨ha, hb⟩, rfl, rfl⟩
          have h1 := (ih k.val (by omega)).1 ha
          have h2 := (ih (m + 1 - k.val) (by omega)).1 hb
          omega
        · intro hlen
          have hcf_lt : codeLen cf < m + 2 := by have := three_le_codeLen cg; omega
          refine ⟨⟨codeLen cf, hcf_lt⟩, cf, cg, ?_, rfl, rfl⟩
          exact ⟨(ih (codeLen cf) (by omega)).2 rfl,
            (ih (m + 1 - codeLen cf) (by omega)).2 (by omega)⟩
      | comp cf cg =>
        simp only [mem_union, mem_image, reduceCtorEq, and_false, exists_false, false_or,
          mem_biUnion, mem_univ, true_and, mem_product, Prod.exists, Code.comp.injEq, or_false,
          codeLen_comp]
        constructor
        · rintro ⟨k, a, b, ⟨ha, hb⟩, rfl, rfl⟩
          have h1 := (ih k.val (by omega)).1 ha
          have h2 := (ih (m + 1 - k.val) (by omega)).1 hb
          omega
        · intro hlen
          have hcf_lt : codeLen cf < m + 2 := by have := three_le_codeLen cg; omega
          refine ⟨⟨codeLen cf, hcf_lt⟩, cf, cg, ?_, rfl, rfl⟩
          exact ⟨(ih (codeLen cf) (by omega)).2 rfl,
            (ih (m + 1 - codeLen cf) (by omega)).2 (by omega)⟩
      | prec cf cg =>
        simp only [mem_union, mem_image, reduceCtorEq, and_false, exists_false, false_or,
          mem_biUnion, mem_univ, true_and, mem_product, Prod.exists, Code.prec.injEq, or_false,
          codeLen_prec]
        constructor
        · rintro ⟨k, a, b, ⟨ha, hb⟩, rfl, rfl⟩
          have h1 := (ih k.val (by omega)).1 ha
          have h2 := (ih (m + 1 - k.val) (by omega)).1 hb
          omega
        · intro hlen
          have hcf_lt : codeLen cf < m + 2 := by have := three_le_codeLen cg; omega
          refine ⟨⟨codeLen cf, hcf_lt⟩, cf, cg, ?_, rfl, rfl⟩
          exact ⟨(ih (codeLen cf) (by omega)).2 rfl,
            (ih (m + 1 - codeLen cf) (by omega)).2 (by omega)⟩

/-- Finite enumeration of all `Code`s with `codeLen c ≤ j`. -/
def codesUpto (j : ℕ) : Finset Code :=
  (Finset.range (j + 1)).biUnion codesExact

theorem mem_codesUpto {j : ℕ} {c : Code} : c ∈ codesUpto j ↔ codeLen c ≤ j := by
  simp only [codesUpto, mem_biUnion, mem_range, mem_codesExact]
  exact ⟨fun ⟨l, hl, heq⟩ => by omega, fun hle => ⟨codeLen c, by omega, rfl⟩⟩

/-- Kraft's inequality for any finite set mapped injectively into a binary prefix-free language. -/
theorem kraft_of_prefixFree_encode {P : Type*} [DecidableEq P] (enc : P → List Bool)
    (henc_inj : Function.Injective enc) (hpf : IsPrefixFree (Set.range enc))
    (s : Finset P) (j : ℕ) (hlen : ∀ p ∈ s, (enc p).length ≤ j) :
    ∑ p ∈ s, 2 ^ (j - (enc p).length) ≤ 2 ^ j := by
  let S : Finset (List Bool) := s.image enc
  have hS_pf : IsPrefixFree (S : Set (List Bool)) := by
    refine hpf.anti ?_
    intro w hw
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨p, rfl⟩
  have hreal := hS_pf.finsetSum_one_div_card_pow_length_le_one
  rw [Fintype.card_bool, Nat.cast_ofNat] at hreal
  rw [Finset.sum_image (fun a _ b _ hab => henc_inj hab)] at hreal
  have hmul := mul_le_mul_of_nonneg_left hreal (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j)
  rw [mul_one, Finset.mul_sum] at hmul
  have hterm : ∀ p ∈ s,
      (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (enc p).length = ((2 ^ (j - (enc p).length) : ℕ) : ℝ) := by
    intro p hp
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hlen p hp)
    rw [hd, Nat.add_sub_cancel_left, pow_add, mul_comm ((2 : ℝ) ^ (enc p).length),
      mul_assoc, ← mul_pow]
    norm_num
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum] at hmul
  exact_mod_cast hmul

/-- `Nat.Partrec.Code` equipped with Polish lengths `codeLen` is a genuine `Search.ProgramSpace`. -/
def codeProgramSpace : ProgramSpace Code where
  len := codeLen
  upto := codesUpto
  mem_upto := mem_codesUpto
  kraft j := kraft_of_prefixFree_encode treeCode treeCode_injective isPrefixFree_range_treeCode
    (codesUpto j) j (fun _ hp => mem_codesUpto.1 hp)

/-! ### 2. `Code.evaln` Composition & Finite-Register Fuel Bounds -/

/-- Exact fuel composition for `Code.comp`: if `cg` outputs `x` on `n` in fuel `k₁` and `cf`
outputs `y` on `x` in fuel `k₂`, then `cf.comp cg` outputs `y` on `n` in fuel `max k₁ k₂`. -/
theorem evaln_comp_of_mem {k₁ k₂ : ℕ} {cf cg : Code} {n x y : ℕ}
    (hg : x ∈ Code.evaln k₁ cg n) (hf : y ∈ Code.evaln k₂ cf x) :
    y ∈ Code.evaln (max k₁ k₂) (Code.comp cf cg) n := by
  have hnk : n < k₁ := Code.evaln_bound hg
  have hpos : 1 ≤ max k₁ k₂ := le_trans (by omega) (le_max_left k₁ k₂)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hpos
  rw [hm, Nat.add_comm 1 m]
  have hnm : n ≤ m := by omega
  have hg' : x ∈ Code.evaln (m + 1) cg n := Code.evaln_mono (by omega) hg
  have hf' : y ∈ Code.evaln (m + 1) cf x := Code.evaln_mono (by omega) hf
  simp [Code.evaln, hnm, Option.bind_eq_some_iff]
  exact ⟨x, hg', hf'⟩

theorem evaln_id {fuel z : ℕ} (hz : z < fuel) : z ∈ Code.evaln fuel Code.id z := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  have hzk : z ≤ k := by omega
  simp [Code.id, Code.evaln, Seq.seq, hzk, Nat.pair_unpair]

theorem evaln_pair_id {k z w : ℕ} {c₁ : Code} (hw : w ∈ Code.evaln k c₁ z) :
    Nat.pair z w ∈ Code.evaln k (Code.pair Code.id c₁) z := by
  have hzk : z < k := Code.evaln_bound hw
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hzm : z ≤ m := by omega
  have hid : Code.evaln (m + 1) Code.id z = some z := evaln_id hzk
  have hw' : Code.evaln (m + 1) c₁ z = some w := hw
  simp [Code.evaln, Seq.seq, hzm, hid, hw']

/-- Given a `Code` computing a total function `f : ℕ → ℕ` (`∀ r, Code.eval c r = Part.some (f r)`),
every finite set of registers `regs : Finset ℕ` admits a uniform `Code.evaln` fuel bound. -/
theorem _root_.Nat.Partrec.Code.exists_evaln_finset {c : Code} {f : ℕ → ℕ}
    (hc : ∀ r, Code.eval c r = Part.some (f r)) (regs : Finset ℕ) :
    ∃ fuel : ℕ, ∀ r ∈ regs, Code.evaln fuel c r = some (f r) := by
  classical
  have hhalt : ∀ r, ∃ k, Code.evaln k c r = some (f r) := fun r =>
    Code.evaln_complete.1 (by rw [hc r]; exact Part.mem_some _)
  refine ⟨regs.sup fun r => Nat.find (hhalt r), fun r hr => ?_⟩
  exact Code.evaln_mono (Finset.le_sup (f := fun r => Nat.find (hhalt r)) hr)
    (Nat.find_spec (hhalt r))

/-- Any total partial-recursive function `f : ℕ → ℕ` is evaluated by a single `Code` uniformly
over any finite register set `regs : Finset ℕ` within a single `Code.evaln` fuel bound. -/
theorem _root_.Nat.Partrec.Code.exists_evaln_finset_of_partrec {f : ℕ → ℕ}
    (hf : Nat.Partrec fun r => Part.some (f r)) (regs : Finset ℕ) :
    ∃ c : Code, (∀ r, Code.eval c r = Part.some (f r)) ∧
      ∃ fuel : ℕ, ∀ r ∈ regs, Code.evaln fuel c r = some (f r) := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 hf
  have hceval : ∀ r, Code.eval c r = Part.some (f r) := fun r => congrFun hc r
  exact ⟨c, hceval, Code.exists_evaln_finset hceval regs⟩

/-! ### 3. Bridging `PrefixMachine` to `Search.ProgramSpace` & Compositional `Kt` Subadditivity -/

/-- All binary words of length at most `j`. -/
def wordsUpto (j : ℕ) : Finset (List Bool) :=
  (Finset.range (j + 1)).biUnion (words Bool)

theorem mem_wordsUpto {j : ℕ} {q : List Bool} : q ∈ wordsUpto j ↔ q.length ≤ j := by
  simp only [wordsUpto, Finset.mem_biUnion, Finset.mem_range, mem_words]
  constructor
  · rintro ⟨l, hl, rfl⟩; omega
  · intro hle; exact ⟨q.length, by omega, rfl⟩

/-- Halting program domain of a `PrefixMachine`. -/
abbrev PrefixMachineDom {α : Type} [Primcodable α] (V : PrefixMachine α) : Type :=
  {q : List Bool // (V.run q).Dom}

open Classical in
/-- Every `PrefixMachine α` canonically forms a `Search.ProgramSpace` on its halting domain
`PrefixMachineDom V`, with Kraft's inequality proved directly from `V.prefixFree`. -/
noncomputable def _root_.SOA.Solomonoff.PrefixMachine.toProgramSpace {α : Type} [Primcodable α]
    (V : PrefixMachine α) : ProgramSpace (PrefixMachineDom V) where
  len p := p.1.length
  upto j := (wordsUpto j).subtype fun q => (V.run q).Dom
  mem_upto := by
    intro j p
    rw [Finset.mem_subtype, mem_wordsUpto]
  kraft j := by
    refine kraft_of_prefixFree_encode Subtype.val Subtype.val_injective ?_
      ((wordsUpto j).subtype fun q => (V.run q).Dom) j ?_
    · refine V.prefixFree.anti ?_
      rintro _ ⟨p, rfl⟩
      exact p.2
    · intro p hp
      exact mem_wordsUpto.1 (Finset.mem_subtype.1 hp)

/-- Search task on `V.toProgramSpace`: find a halting `V`-program outputting `x` within `b` steps
of `Code.evaln` on `V.code`. -/
def prefixOutputTask {α : Type} [Primcodable α] (V : PrefixMachine α) (x : α) :
    Search.Task (PrefixMachineDom V) where
  ok p b := encode x ∈ Code.evaln b V.code (encode p.1)
  mono hbb hp := Code.evaln_mono hbb hp

/-- Prefix Kolmogorov complexity `V.KP x` lower-bounds Levin complexity `kt` on `V.toProgramSpace`. -/
theorem KP_le_kt_prefixOutputTask {α : Type} [Primcodable α] (V : PrefixMachine α) (x : α) :
    V.KP x ≤ kt V.toProgramSpace (prefixOutputTask V x) := by
  rcases eq_or_ne (kt V.toProgramSpace (prefixOutputTask V x)) ⊤ with htop | hne
  · rw [htop]; exact le_top
  · obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 hne
    obtain ⟨p, hp_upto, hok⟩ := kt_le_iff.1 hj.symm.le
    rw [← hj]
    have hev : encode x ∈ Code.eval V.code (encode p.1) := Code.evaln_sound hok
    rw [V.eval_code, Part.mem_map_iff] at hev
    obtain ⟨y, hy, heq⟩ := hev
    obtain rfl := encode_injective heq
    have hlen : p.1.length ≤ j := (V.toProgramSpace.mem_upto).1 hp_upto
    exact (V.KP_le hy).trans (Nat.cast_le.2 hlen)

/-- Conversely, whenever `V.KP x < ⊤`, `kt` on `V.toProgramSpace` exceeds `V.KP x` by at most the
logarithmic `Code.evaln` runtime `⌈log₂ t⌉` of a shortest `V`-program for `x`. -/
theorem exists_kt_prefixOutputTask_le_KP_add {α : Type} [Primcodable α] (V : PrefixMachine α)
    {x : α} (hKP : V.KP x ≠ ⊤) :
    ∃ t : ℕ, 1 ≤ t ∧
      kt V.toProgramSpace (prefixOutputTask V x) ≤ V.KP x + Nat.clog 2 t := by
  obtain ⟨q, hq, hql⟩ := V.exists_eq_KP hKP
  have hdom : (V.run q).Dom := Part.dom_iff_mem.2 ⟨x, hq⟩
  have hcode : encode x ∈ Code.eval V.code (encode q) := by
    rw [V.eval_code]; exact Part.mem_map _ hq
  obtain ⟨s, hs⟩ := Code.evaln_complete.1 hcode
  refine ⟨max s 1, le_max_right s 1, ?_⟩
  have hok : (prefixOutputTask V x).ok ⟨q, hdom⟩ (max s 1) :=
    Code.evaln_mono (le_max_left s 1) hs
  have hkt := kt_le (S := V.toProgramSpace) hok
  rw [← hql]
  simpa [PrefixMachine.toProgramSpace] using hkt

/-- `Code` search task on `codeProgramSpace`: compute target value `y` on input `z` within `b`
units of `Code.evaln` fuel. -/
def codeTargetTask (z y : ℕ) : Search.Task Code where
  ok c b := y ∈ Code.evaln b c z
  mono hbb hc := Code.evaln_mono hbb hc

/-- **Compositional `Kt` subadditivity on `Nat.Partrec.Code.evaln`**:
synthesizing intermediate spore `w` from `z` and then synthesizing `θ` from `⟨z, w⟩` composes into
a single `Code` solving `z → θ` with Levin complexity overhead at most `15` bits. -/
theorem kt_comp_le_add (z w θ : ℕ) :
    kt codeProgramSpace (codeTargetTask z θ) ≤
      kt codeProgramSpace (codeTargetTask z w) +
        kt codeProgramSpace (codeTargetTask (Nat.pair z w) θ) + 15 := by
  rcases eq_or_ne (kt codeProgramSpace (codeTargetTask z w)) ⊤ with hw_top | hw_ne
  · simp [hw_top]
  rcases eq_or_ne (kt codeProgramSpace (codeTargetTask (Nat.pair z w) θ)) ⊤ with hθ_top | hθ_ne
  · simp [hθ_top]
  obtain ⟨j₁, hj₁⟩ := ENat.ne_top_iff_exists.1 hw_ne
  obtain ⟨j₂, hj₂⟩ := ENat.ne_top_iff_exists.1 hθ_ne
  obtain ⟨c₁, b₁, hb₁_ok, hb₁_le⟩ := foundIn_iff.1 (kt_le_iff.1 hj₁.symm.le)
  obtain ⟨c₂, b₂, hb₂_ok, hb₂_le⟩ := foundIn_iff.1 (kt_le_iff.1 hj₂.symm.le)
  rw [← hj₁, ← hj₂]
  let cComp : Code := Code.comp c₂ (Code.pair Code.id c₁)
  have hpair : Nat.pair z w ∈ Code.evaln b₁ (Code.pair Code.id c₁) z := evaln_pair_id hb₁_ok
  have hcomp : θ ∈ Code.evaln (max b₁ b₂) cComp z := evaln_comp_of_mem hpair hb₂_ok
  have hlen : codeProgramSpace.len cComp =
      codeProgramSpace.len c₁ + codeProgramSpace.len c₂ + 15 := by
    change codeLen (Code.comp c₂ (Code.pair Code.id c₁)) = codeLen c₁ + codeLen c₂ + 15
    simp [codeLen_id]
    omega
  have hclog : Nat.clog 2 (max b₁ b₂) ≤ Nat.clog 2 b₁ + Nat.clog 2 b₂ := by
    rcases le_total b₁ b₂ with hle | hle
    · rw [max_eq_right hle]; omega
    · rw [max_eq_left hle]; omega
  refine (kt_le (S := codeProgramSpace) (T := codeTargetTask z θ) hcomp).trans ?_
  rw [hlen]
  exact_mod_cast (by omega :
    codeProgramSpace.len c₁ + codeProgramSpace.len c₂ + 15 + Nat.clog 2 (max b₁ b₂) ≤
      j₁ + j₂ + 15)

end SOA.Bounded

#print axioms SOA.Bounded.codeProgramSpace
#print axioms Nat.Partrec.Code.exists_evaln_finset_of_partrec
#print axioms SOA.Solomonoff.PrefixMachine.toProgramSpace
#print axioms SOA.Bounded.KP_le_kt_prefixOutputTask
#print axioms SOA.Bounded.exists_kt_prefixOutputTask_le_KP_add
#print axioms SOA.Bounded.kt_comp_le_add
