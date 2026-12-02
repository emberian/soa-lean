import SOA.Solomonoff.Prefix.Bounds
import SOA.Solomonoff.Prefix.DescriptionCount
import SOA.Solomonoff.Search.Levin
import SOA.Solomonoff.Pinsker
import SOA.Solomonoff.Tactic

/-!
# Time-Bounded MDL, Epiplexity, Sophistication, and Logical Depth

This module formalizes computationally bounded information theory on real step-counted partial
recursive programs (`Nat.Partrec.Code.evaln`), following Finzi, Qiu, Jiang, Izmailov, Kolter, and
Wilson (*From Entropy to Epiplexity: Rethinking Information for Computationally Bounded
Intelligence*, arXiv:2601.03220, 2026) together with Koppel–Mota sophistication and Bennett's
logical depth.

## Main definitions

* `treeCode`, `codeLen`, `codeProgramSpace`: prefix-free Polish encoding of `Nat.Partrec.Code`
  satisfying Kraft's inequality (`∑_{codeLen c ≤ j} 2^{j - codeLen c} ≤ 2^j`) with exact additive
  composition length `codeLen (c₁.comp c₂) = 3 + codeLen c₁ + codeLen c₂`.
* `TimeBudget`, `runTape`, `IsTimeModel`: step- and `evaln`-fuel-bounded probabilistic models over
  `BitVec n` supporting both normalized dyadic probability evaluation and exact coin-tape sampling
  (`2601.03220`, Definition 7).
* `mdlScore`, `mdlT`, `epiplexity`, `timeEntropy`: two-part time-bounded MDL, epiplexity `S_T(X)`,
  and time-bounded entropy `H_T(X)` (`2601.03220`, Definition 8), with proven existence of the
  lexicographic MDL minimizer (`exists_mdlMinimizer`).
* `heavySet`, `IsTapePRG`: heavy-set distinguishers (`2601.03220`, Definition 21) and
  step-bounded pseudorandom generators.
* `IsCondTimeModel`, `condEpiplexity`, `condTimeEntropy`, `IsOWP`: conditional time-bounded
  information (`2601.03220`, Definition 11) and one-way permutations.
* `soph`, `ktStep`, `timeSoph`: unbounded Koppel sophistication (`2601.03220`, Definition 27) and
  naive time-bounded sophistication (`2601.03220`, Definition 28).
* `treePrefixMachine`, `logicalDepth`, `Prog`, `progKP`, `progLogicalDepth`:
  Bennett's logical depth on `Nat.Partrec.Code.evaln` and seeded code-plus-data programs.

## Main results

* `epiplexity_add_timeEntropy_le`, `timeEntropy_uniform_bounds`:
  **Lemmas 15 & 16** of `2601.03220` (`S_T(X) + H_T(X) ≤ n + c`, `n ≤ H_T(U_n) ≤ n + c`,
  `S_T(U_n) ≤ c`), proved via an explicit constant-size `Code` implementing `U_n`.
* `prob_heavySet_ge_half`, `uniform_heavySet_le`: **Lemmas 22 & 23** of `2601.03220`.
* `timeEntropy_prg_gt`, `timeEntropy_prg_sub_uniform_gt`, `epiplexity_prg_lt`:
  **Theorems 9, 12, 17, 18, and 19** of `2601.03220` — deterministic PRGs strictly create
  time-bounded entropy (`H_T(G(U_k)) - H_T(U_k) > n - k - n ε - c`) while keeping epiplexity
  `O(1)` (`S_T(G(U_k)) < c + n ε`).
* `isTapePRG_parityPRG`, `not_isTapePRG_parityPRG_four`: **unconditional non-vacuity and
  sharpness** — the 3-bit parity generator `BitVec 2 → BitVec 3` is an exact `(evalSteps = 3,
  ε = 0)`-PRG against all `Code.evaln` distinguishers (at most 2 adaptive bit queries), while 1
  additional step (`evalSteps = 4`) breaks it with advantage `1 / 2`.
* `owp_breaks_symmetry_of_information`, `owp_violates_bayes`: **Theorem 25 & Corollary 26** of
  `2601.03220` — one-way permutations break time-bounded symmetry of information and force every
  forward-accurate bidirectional model to violate Bayes' rule.
* `timeSoph_le_const`, `partialSoph_le_const`, `timeSoph_zero_eq_top`: **`2601.03220` Lemma 29**
  — naive time-bounded sophistication collapses to `O(1)` via a single total clocked universal
  interpreter, paired with sharpness proofs showing why totality is essential in unbounded
  sophistication and why the paper's proof condition `c ≥ |p_tl|` cannot be dropped at `c = 0`.
* `logicalDepth_map_le`, `logicalDepth_slow_growth`, `card_deep_seeds_lt`: **Bennett's
  Slow-Growth Laws** (deterministic and seeded/probabilistic) on `Nat.Partrec.Code.evaln`.

## References

* M. Finzi, S. Qiu, Y. Jiang, P. Izmailov, J. Z. Kolter, A. G. Wilson, *From Entropy to
  Epiplexity: Rethinking Information for Computationally Bounded Intelligence*, arXiv:2601.03220v2
  (2026), §§2–5, Appendices A.1–A.6.
* M. Koppel, *Structure*, in *The Universal Turing Machine: A Half-Century Survey* (1988), 435–452.
* C. H. Bennett, *Logical depth and physical complexity*, ibid. (1988), 227–257, Lemma 2.
-/

namespace SOA.Bounded

open Finset Real Encodable Denumerable InformationTheory
open Nat.Partrec (Code)
open SOA.Solomonoff SOA.Solomonoff.Search

deriving instance DecidableEq for Nat.Partrec.Code

/-- Canonical equivalence `BitVec n ≃ Fin (2 ^ n)`. -/
def bitVecEquivFin (n : ℕ) : BitVec n ≃ Fin (2 ^ n) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv _ := by simp
  right_inv _ := by simp

/-- Computable `Fintype` instance on `BitVec n` via `bitVecEquivFin`. -/
scoped instance instFintypeBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2 ^ n)) (bitVecEquivFin n).symm

@[simp] theorem card_bitVec (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
  rw [Fintype.card_congr (bitVecEquivFin n), Fintype.card_fin]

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

/-- Prefix-free bit length of a `Nat.Partrec.Code`. -/
def codeLen (c : Code) : ℕ := (treeCode c).length

@[simp] theorem codeLen_zero : codeLen .zero = 3 := rfl
@[simp] theorem codeLen_succ : codeLen .succ = 3 := rfl
@[simp] theorem codeLen_left : codeLen .left = 3 := rfl
@[simp] theorem codeLen_right : codeLen .right = 3 := rfl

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

/-! ### 2. Step-counted query-and-emit execution on `Nat.Partrec.Code.evaln` -/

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

/-- Resource budget `(evalSteps, sampleSteps, fuel)` for time-bounded probabilistic models on
`Nat.Partrec.Code.evaln`. -/
structure TimeBudget where
  evalSteps : ℕ
  sampleSteps : ℕ
  fuel : ℕ
  deriving DecidableEq

namespace TimeBudget

/-- Single-parameter time budget `(T, T, T)`. -/
def uniform (T : ℕ) : TimeBudget := ⟨T, T, T⟩

instance : LE TimeBudget where
  le b₁ b₂ := b₁.evalSteps ≤ b₂.evalSteps ∧ b₁.sampleSteps ≤ b₂.sampleSteps ∧ b₁.fuel ≤ b₂.fuel

theorem le_refl (b : TimeBudget) : b ≤ b := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem le_trans {b₁ b₂ b₃ : TimeBudget} (h₁₂ : b₁ ≤ b₂) (h₂₃ : b₂ ≤ b₃) : b₁ ≤ b₃ :=
  ⟨Nat.le_trans h₁₂.1 h₂₃.1, Nat.le_trans h₁₂.2.1 h₂₃.2.1, Nat.le_trans h₁₂.2.2 h₂₃.2.2⟩

end TimeBudget

/-- Read-only bit-tape representation of `x : BitVec n` (`false` out of bounds). -/
def wordTape {n : ℕ} (x : BitVec n) (i : ℕ) : Bool :=
  if i < n then x.getLsbD i else false

/-- Execute `c : Code` for up to `steps` rounds, each bounded by `Code.evaln fuel`, interacting
with bit-tape `tape : ℕ → Bool` and output bit accumulator `acc : List Bool`:
* `out.unpair.1 % 4 = 0`: halt and return `(acc, out.unpair.2)`;
* `out.unpair.1 % 4 = 1`: query `tape (out.unpair.1 / 4)` and pass `Nat.pair bit out.unpair.2`;
* `out.unpair.1 % 4 = 2`: append `false` to `acc` and continue at `out.unpair.2`;
* `out.unpair.1 % 4 = 3`: append `true` to `acc` and continue at `out.unpair.2`. -/
def runTape : ℕ → ℕ → Code → (ℕ → Bool) → ℕ → List Bool → Option (List Bool × ℕ)
  | 0, _, _, _, _, _ => none
  | s + 1, fuel, c, tape, reg, acc =>
    match Code.evaln fuel c reg with
    | none => none
    | some out =>
      let tag := out.unpair.1
      let next := out.unpair.2
      if tag % 4 = 0 then
        some (acc, next)
      else if tag % 4 = 1 then
        runTape s fuel c tape (Nat.pair (tape (tag / 4)).toNat next) acc
      else if tag % 4 = 2 then
        runTape s fuel c tape next (acc ++ [false])
      else
        runTape s fuel c tape next (acc ++ [true])

/-- `runTape` is monotone in both round count `steps` and `Code.evaln` fuel. -/
theorem runTape_mono {s₁ s₂ f₁ f₂ : ℕ} {c : Code} {tape : ℕ → Bool} {reg : ℕ} {acc : List Bool}
    {res : List Bool × ℕ} (hs : s₁ ≤ s₂) (hf : f₁ ≤ f₂)
    (h : runTape s₁ f₁ c tape reg acc = some res) :
    runTape s₂ f₂ c tape reg acc = some res := by
  induction s₁ generalizing s₂ reg acc with
  | zero => simp [runTape] at h
  | succ s₁ ih =>
    obtain ⟨s₂', rfl⟩ : ∃ s₂', s₂ = s₂' + 1 := ⟨s₂ - 1, by omega⟩
    have hs' : s₁ ≤ s₂' := by omega
    simp only [runTape] at h ⊢
    rcases hev : Code.evaln f₁ c reg with _ | out
    · rw [hev] at h; simp at h
    · rw [hev] at h
      have hev₂ : Code.evaln f₂ c reg = some out := Code.evaln_mono hf hev
      rw [hev₂]
      dsimp only at h ⊢
      split_ifs at h ⊢
      · exact h
      · exact ih hs' h
      · exact ih hs' h
      · exact ih hs' h

/-- Convert a `List Bool` of length `n` into a `BitVec n` (`i`-th LSB is `l.getD i false`). -/
def listToBitVec (n : ℕ) (l : List Bool) : BitVec n :=
  (BitVec.ofBoolListLE ((List.range n).map fun i => l.getD i false)).cast (by simp)

theorem getLsbD_listToBitVec {n : ℕ} (l : List Bool) {i : ℕ} (hi : i < n) :
    (listToBitVec n l).getLsbD i = l.getD i false := by
  have hlen : i < ((List.range n).map fun j => l.getD j false).length := by simp [hi]
  rw [listToBitVec, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp

theorem listToBitVec_wordTape {n : ℕ} (x : BitVec n) :
    listToBitVec n ((List.range n).map (wordTape x)) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_listToBitVec _ hi]
  simp [List.getD_eq_getElem?_getD, hi, wordTape]

/-- Dyadic probability output of `c` on `x : BitVec n` under budget `b` (`0` if non-halting). -/
noncomputable def modelProb (b : TimeBudget) (n : ℕ) (c : Code) (x : BitVec n) : ℝ :=
  match runTape b.evalSteps b.fuel c (wordTape x) (Nat.pair 2 n) [] with
  | none => 0
  | some (_, out) => (out.unpair.1 : ℝ) / (2 : ℝ) ^ out.unpair.2

/-- Sampled `n`-bit output of `c` on coin string `u : BitVec m` under budget `b`. -/
def modelSample (b : TimeBudget) (n : ℕ) {m : ℕ} (c : Code) (u : BitVec m) : Option (BitVec n) :=
  match runTape b.sampleSteps b.fuel c (wordTape u) (Nat.pair 3 (Nat.pair 0 n)) [] with
  | none => none
  | some (bits, _) => if bits.length = n then some (listToBitVec n bits) else none

/-- **`T`-time probabilistic model (`2601.03220`, Definition 7)** on `BitVec n`:
1. On every `x : BitVec n`, `c` halts within `(b.evalSteps, b.fuel)` outputting a dyadic
   probability `modelProb b n c x ≥ 0` with `∑ x, modelProb b n c x = 1`;
2. For some coin count `m ≤ b.sampleSteps`, `c` halts within `(b.sampleSteps, b.fuel)` on every
   `u : BitVec m` producing `y : BitVec n` whose exact pushforward under uniform `u ~ U_m` equals
   `modelProb b n c`. -/
def IsTimeModel (b : TimeBudget) (n : ℕ) (c : Code) : Prop :=
  (∀ x : BitVec n, (runTape b.evalSteps b.fuel c (wordTape x) (Nat.pair 2 n) []).isSome) ∧
  (∑ x : BitVec n, modelProb b n c x = 1) ∧
  ∃ m ≤ b.sampleSteps,
    (∀ u : BitVec m, (modelSample b n c u).isSome) ∧
    ∀ x : BitVec n,
      (((univ.filter fun u : BitVec m => modelSample b n c u = some x).card : ℝ) /
        (2 : ℝ) ^ m) = modelProb b n c x

theorem modelProb_nonneg (b : TimeBudget) (n : ℕ) (c : Code) (x : BitVec n) :
    0 ≤ modelProb b n c x := by
  unfold modelProb
  rcases runTape b.evalSteps b.fuel c (wordTape x) (Nat.pair 2 n) [] with _ | ⟨_, out⟩
  · exact le_rfl
  · dsimp only; positivity

theorem modelProb_le_one {b : TimeBudget} {n : ℕ} {c : Code} (h : IsTimeModel b n c)
    (x : BitVec n) : modelProb b n c x ≤ 1 := by
  rw [← h.2.1]
  exact Finset.single_le_sum (fun y _ => modelProb_nonneg b n c y) (Finset.mem_univ x)

theorem IsTimeModel.mono {b₁ b₂ : TimeBudget} {n : ℕ} {c : Code} (hb : b₁ ≤ b₂)
    (h : IsTimeModel b₁ n c) :
    IsTimeModel b₂ n c ∧ ∀ x, modelProb b₂ n c x = modelProb b₁ n c x := by
  have hprob_eq : ∀ x : BitVec n, modelProb b₂ n c x = modelProb b₁ n c x := by
    intro x
    obtain ⟨res, hres⟩ := Option.isSome_iff_exists.1 (h.1 x)
    have hres₂ := runTape_mono hb.1 hb.2.2 hres
    simp [modelProb, hres, hres₂]
  refine ⟨⟨?_, ?_, ?_⟩, hprob_eq⟩
  · intro x
    obtain ⟨res, hres⟩ := Option.isSome_iff_exists.1 (h.1 x)
    exact Option.isSome_iff_exists.2 ⟨res, runTape_mono hb.1 hb.2.2 hres⟩
  · simp_rw [hprob_eq]; exact h.2.1
  · obtain ⟨m, hm, hsamp_dom, hsamp_eq⟩ := h.2.2
    have hsamp_congr : ∀ u : BitVec m, modelSample b₂ n c u = modelSample b₁ n c u := by
      intro u
      have hdom := hsamp_dom u
      unfold modelSample at hdom ⊢
      rcases hr : runTape b₁.sampleSteps b₁.fuel c (wordTape u) (Nat.pair 3 (Nat.pair 0 n)) []
        with _ | ⟨bits, out⟩
      · rw [hr] at hdom; simp at hdom
      · rw [runTape_mono hb.2.1 hb.2.2 hr]
    refine ⟨m, hm.trans hb.2.1, fun u => by rw [hsamp_congr]; exact hsamp_dom u, fun x => ?_⟩
    simp_rw [hsamp_congr, hprob_eq]
    exact hsamp_eq x

/-! ### 3. Explicit constant-size uniform distribution model (`unifCode`) -/

/-- Primitive recursive step transition implementing `Unif(BitVec n)` in both evaluation (`mode = 2`)
and coin-tape sampling (`mode = 3`, query return `0` or `1`). -/
def unifStepFn (reg : ℕ) : ℕ :=
  let mode := reg.unpair.1
  let pay := reg.unpair.2
  if mode = 2 then
    Nat.pair 0 (Nat.pair 1 pay)
  else if mode = 3 then
    let i := pay.unpair.1
    let n := pay.unpair.2
    if n ≤ i then Nat.pair 0 0
    else Nat.pair (4 * i + 1) (Nat.pair i n)
  else if mode = 0 then
    let i := pay.unpair.1
    let n := pay.unpair.2
    Nat.pair 2 (Nat.pair 3 (Nat.pair (i + 1) n))
  else
    let i := pay.unpair.1
    let n := pay.unpair.2
    Nat.pair 3 (Nat.pair 3 (Nat.pair (i + 1) n))

theorem primrec_unifStepFn : Primrec unifStepFn := by
  primrec_tac

/-- Fixed constant-size `Nat.Partrec.Code` computing `unifStepFn`. -/
noncomputable def unifCode : Code :=
  Classical.choose (Code.exists_code.1 (Partrec.nat_iff.1 primrec_unifStepFn.to_comp.partrec))

theorem eval_unifCode (r : ℕ) : Code.eval unifCode r = Part.some (unifStepFn r) := by
  have h := Classical.choose_spec
    (Code.exists_code.1 (Partrec.nat_iff.1 primrec_unifStepFn.to_comp.partrec))
  exact congrFun h r

/-- Constant prefix-free length `c_1` of the uniform distribution code (`O(1)`, independent of `n`). -/
noncomputable def unifModelConst : ℕ := codeLen unifCode

private theorem unifCode_halting (r : ℕ) :
    ∃ k, Code.evaln k unifCode r = some (unifStepFn r) :=
  Code.evaln_complete.1 (by rw [eval_unifCode]; exact Part.mem_some _)

/-- Exact `Code.evaln` fuel needed by `unifCode` on register `r`. -/
noncomputable def unifRegFuel (r : ℕ) : ℕ :=
  Nat.find (unifCode_halting r)

theorem evaln_unifCode_of_le {r fuel : ℕ} (hf : unifRegFuel r ≤ fuel) :
    Code.evaln fuel unifCode r = some (unifStepFn r) :=
  Code.evaln_mono hf (Nat.find_spec (unifCode_halting r))

/-- Reachable registers of `unifCode` on dimension `n`, and their maximum `evaln` fuel. -/
noncomputable def unifFuelBound (n : ℕ) : ℕ :=
  let regs : Finset ℕ :=
    {Nat.pair 2 n} ∪
      (Finset.range (n + 1)).biUnion fun i =>
        {Nat.pair 3 (Nat.pair i n), Nat.pair 0 (Nat.pair i n), Nat.pair 1 (Nat.pair i n)}
  regs.sup unifRegFuel

/-- Canonical polynomial-step budget on which `unifCode` implements `Unif(BitVec n)`. -/
noncomputable def unifBudget (n : ℕ) : TimeBudget :=
  ⟨1, 2 * n + 1, unifFuelBound n⟩

private theorem unifRegFuel_le_bound_eval (n : ℕ) :
    unifRegFuel (Nat.pair 2 n) ≤ unifFuelBound n := by
  unfold unifFuelBound
  exact Finset.le_sup (by simp)

private theorem unifRegFuel_le_bound_loop {n i : ℕ} (hi : i ≤ n) (m : ℕ)
    (hm : m = 3 ∨ m = 0 ∨ m = 1) :
    unifRegFuel (Nat.pair m (Nat.pair i n)) ≤ unifFuelBound n := by
  unfold unifFuelBound
  refine Finset.le_sup ?_
  rw [Finset.mem_union]
  refine Or.inr (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega), ?_⟩)
  rcases hm with rfl | rfl | rfl <;> simp

private theorem runTape_unif_sample_loop (n : ℕ) {fuel : ℕ} (hf : unifFuelBound n ≤ fuel)
    (tape : ℕ → Bool) :
    ∀ k ≤ n, ∀ acc : List Bool,
      runTape (2 * k + 1) fuel unifCode tape (Nat.pair 3 (Nat.pair (n - k) n)) acc =
        some (acc ++ ((List.range k).map fun j => tape (n - k + j)), 0) := by
  intro k hk
  induction k with
  | zero =>
    intro acc
    have hreg : unifRegFuel (Nat.pair 3 (Nat.pair n n)) ≤ fuel :=
      (unifRegFuel_le_bound_loop le_rfl 3 (.inl rfl)).trans hf
    simp only [Nat.sub_zero, runTape,
      evaln_unifCode_of_le hreg, unifStepFn, Nat.unpair_pair, le_rfl, ↓reduceIte]
    simp
  | succ k ih =>
    intro acc
    set i := n - (k + 1) with hi_def
    have hi_lt : i < n := by omega
    have hi_le : i ≤ n := hi_lt.le
    have hreg3 : unifRegFuel (Nat.pair 3 (Nat.pair i n)) ≤ fuel :=
      (unifRegFuel_le_bound_loop hi_le 3 (.inl rfl)).trans hf
    have hstep1 : Code.evaln fuel unifCode (Nat.pair 3 (Nat.pair i n)) =
        some (Nat.pair (4 * i + 1) (Nat.pair i n)) := by
      rw [evaln_unifCode_of_le hreg3]
      simp [unifStepFn, Nat.not_le.2 hi_lt]
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [h2, runTape, hstep1]
    simp only [Nat.unpair_pair, show (4 * i + 1) % 4 = 1 by omega,
      show (4 * i + 1) / 4 = i by omega, one_ne_zero, ↓reduceIte]
    have hnext_i : i + 1 = n - k := by omega
    cases hb : tape i
    · have hreg0 : unifRegFuel (Nat.pair 0 (Nat.pair i n)) ≤ fuel :=
        (unifRegFuel_le_bound_loop hi_le 0 (.inr (.inl rfl))).trans hf
      have hstep2 : Code.evaln fuel unifCode (Nat.pair 0 (Nat.pair i n)) =
          some (Nat.pair 2 (Nat.pair 3 (Nat.pair (i + 1) n))) := by
        rw [evaln_unifCode_of_le hreg0]; simp [unifStepFn]
      rw [Bool.toNat_false, runTape, hstep2]
      simp only [Nat.unpair_pair, show (2 : ℕ) % 4 = 2 by decide, OfNat.ofNat_ne_zero,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hnext_i]
      rw [ih (by omega) (acc ++ [false])]
      have hmap_eq : List.map (fun j => tape (n - k + j)) (List.range k) =
          List.map ((fun j => tape (i + j)) ∘ Nat.succ) (List.range k) :=
        List.map_congr_left fun a _ => by rw [Function.comp_apply]; exact congrArg tape (by omega)
      rw [List.append_assoc, List.range_succ_eq_map, List.singleton_append, List.map_cons,
        Nat.add_zero, hb, List.map_map, hmap_eq]
    · have hreg1 : unifRegFuel (Nat.pair 1 (Nat.pair i n)) ≤ fuel :=
        (unifRegFuel_le_bound_loop hi_le 1 (.inr (.inr rfl))).trans hf
      have hstep2 : Code.evaln fuel unifCode (Nat.pair 1 (Nat.pair i n)) =
          some (Nat.pair 3 (Nat.pair 3 (Nat.pair (i + 1) n))) := by
        rw [evaln_unifCode_of_le hreg1]; simp [unifStepFn]
      rw [Bool.toNat_true, runTape, hstep2]
      simp only [Nat.unpair_pair, show (3 : ℕ) % 4 = 3 by decide, OfNat.ofNat_ne_zero,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hnext_i]
      rw [ih (by omega) (acc ++ [true])]
      have hmap_eq : List.map (fun j => tape (n - k + j)) (List.range k) =
          List.map ((fun j => tape (i + j)) ∘ Nat.succ) (List.range k) :=
        List.map_congr_left fun a _ => by rw [Function.comp_apply]; exact congrArg tape (by omega)
      rw [List.append_assoc, List.range_succ_eq_map, List.singleton_append, List.map_cons,
        Nat.add_zero, hb, List.map_map, hmap_eq]

/-- **`unifCode` is a valid `b`-time probabilistic model on `BitVec n`** whenever
`unifBudget n ≤ b`, evaluating `modelProb b n unifCode x = 2^{-n}` and sampling `u ↦ u`. -/
theorem isTimeModel_unifCode {n : ℕ} {b : TimeBudget} (hb : unifBudget n ≤ b) :
    IsTimeModel b n unifCode ∧ ∀ x : BitVec n, modelProb b n unifCode x = (2 : ℝ)⁻¹ ^ n := by
  suffices h0 : IsTimeModel (unifBudget n) n unifCode ∧
      ∀ x : BitVec n, modelProb (unifBudget n) n unifCode x = (2 : ℝ)⁻¹ ^ n by
    obtain ⟨hm, hp⟩ := h0
    obtain ⟨hm', hpeq⟩ := hm.mono hb
    exact ⟨hm', fun x => (hpeq x).trans (hp x)⟩
  have heval : ∀ x : BitVec n,
      runTape 1 (unifFuelBound n) unifCode (wordTape x) (Nat.pair 2 n) [] =
        some ([], Nat.pair 1 n) := by
    intro x
    have hreg := unifRegFuel_le_bound_eval n
    simp [runTape, evaln_unifCode_of_le hreg, unifStepFn]
  have hprob : ∀ x : BitVec n, modelProb (unifBudget n) n unifCode x = (2 : ℝ)⁻¹ ^ n := by
    intro x
    simp [modelProb, unifBudget, heval x, one_div, inv_pow]
  have hsamp : ∀ u : BitVec n, modelSample (unifBudget n) n unifCode u = some u := by
    intro u
    unfold modelSample unifBudget
    dsimp only
    have hloop := runTape_unif_sample_loop n le_rfl (wordTape u) n le_rfl []
    simp only [Nat.sub_self, List.nil_append, zero_add] at hloop
    rw [hloop]
    simp [listToBitVec_wordTape]
  refine ⟨⟨fun x => by simp [unifBudget, heval x], ?_, n, ?_, ?_, ?_⟩, hprob⟩
  · simp_rw [hprob]
    rw [Finset.sum_const, card_univ, card_bitVec, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  · simp [unifBudget]; omega
  · intro u; simp [hsamp u]
  · intro x
    simp_rw [hsamp, Option.some.injEq]
    rw [Finset.filter_eq', ite_eq_left (Finset.mem_univ x), Finset.card_singleton, Nat.cast_one,
      hprob x, one_div, inv_pow]

/-! ### 4. Finite Distributions, Two-Part MDL, Epiplexity, and Time-Bounded Entropy -/

/-- A probability mass function on a finite type `α`. -/
structure Dist (α : Type*) [Fintype α] where
  pmf : α → ℝ
  nonneg : ∀ x, 0 ≤ pmf x
  sum_eq_one : ∑ x, pmf x = 1

namespace Dist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Probability of a finite event `S : Finset α` under `X`. -/
def probSet (X : Dist α) (S : Finset α) : ℝ := ∑ x ∈ S, X.pmf x

/-- Expected value `E_{x ~ X}[f x]`. -/
def expect (X : Dist α) (f : α → ℝ) : ℝ := ∑ x, X.pmf x * f x

/-- Uniform distribution on `BitVec n`. -/
noncomputable def uniform (n : ℕ) : Dist (BitVec n) where
  pmf _ := (2 : ℝ)⁻¹ ^ n
  nonneg _ := by positivity
  sum_eq_one := by
    rw [Finset.sum_const, card_univ, card_bitVec, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]

/-- Pushforward distribution `f(X)` along a deterministic map `f : α → β`. -/
noncomputable def map [DecidableEq β] (f : α → β) (X : Dist α) : Dist β where
  pmf y := ∑ x ∈ univ.filter (fun x => f x = y), X.pmf x
  nonneg _ := Finset.sum_nonneg fun x _ => X.nonneg x
  sum_eq_one :=
    (Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f)
      (fun _ _ => Finset.mem_univ _) X.pmf).trans X.sum_eq_one

theorem expect_map [DecidableEq β] (f : α → β) (X : Dist α) (g : β → ℝ) :
    (X.map f).expect g = X.expect (g ∘ f) := by
  unfold expect map
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => ?_
  rw [Function.comp_apply, (Finset.mem_filter.1 hx).2]

theorem map_bijective_uniform {n : ℕ} {f : BitVec n → BitVec n}
    (hf : Function.Bijective f) : (Dist.uniform n).map f = Dist.uniform n := by
  have hext : ((Dist.uniform n).map f).pmf = (Dist.uniform n).pmf := by
    funext y
    obtain ⟨x, rfl⟩ := hf.2 y
    have hflt : (univ.filter fun x' : BitVec n => f x' = f x) = {x} := by
      ext x'; simp [hf.1.eq_iff]
    simp [Dist.map, hflt, Dist.uniform]
  cases h₁ : (Dist.uniform n).map f
  cases h₂ : Dist.uniform n
  rw [h₁, h₂] at hext
  congr

@[ext] theorem ext {X Y : Dist α} (h : ∀ x, X.pmf x = Y.pmf x) : X = Y := by
  cases X; cases Y; simp only [mk.injEq]; funext x; exact h x

/-- Convert a finite distribution `Dist α` into Mathlib's `PMF α`. -/
noncomputable def toPMF (X : Dist α) : PMF α :=
  PMF.ofFintype (fun x => ENNReal.ofReal (X.pmf x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => X.nonneg x), X.sum_eq_one, ENNReal.ofReal_one])

@[simp] theorem toPMF_apply (X : Dist α) (x : α) : X.toPMF x = ENNReal.ofReal (X.pmf x) := rfl

@[simp] theorem toReal_toPMF (X : Dist α) (x : α) : (X.toPMF x).toReal = X.pmf x :=
  ENNReal.toReal_ofReal (X.nonneg x)

/-- Convert Mathlib's `PMF α` on a finite type into `Dist α`. -/
noncomputable def ofPMF (p : PMF α) : Dist α where
  pmf x := (p x).toReal
  nonneg _ := ENNReal.toReal_nonneg
  sum_eq_one := by
    have hsum : ∑ x : α, p x = 1 := by simpa using p.tsum_coe
    rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x), hsum, ENNReal.toReal_one]

@[simp] theorem ofPMF_pmf (p : PMF α) (x : α) : (ofPMF p).pmf x = (p x).toReal := rfl

/-- Canonical equivalence `Dist α ≃ PMF α` on any finite type `α`. -/
noncomputable def equivPMF (α : Type*) [Fintype α] : Dist α ≃ PMF α where
  toFun := toPMF
  invFun := ofPMF
  left_inv X := ext fun x => ENNReal.toReal_ofReal (X.nonneg x)
  right_inv p := PMF.ext fun x => ENNReal.ofReal_toReal (p.apply_ne_top x)

theorem expect_eq_sum_toPMF (X : Dist α) (f : α → ℝ) :
    X.expect f = ∑ x, (X.toPMF x).toReal * f x := by
  unfold expect
  refine Finset.sum_congr rfl fun x _ => by rw [toReal_toPMF]

theorem expect_ofPMF (p : PMF α) (f : α → ℝ) :
    (ofPMF p).expect f = ∑ x, (p x).toReal * f x := rfl

end Dist

/-- Shannon entropy `H(X) = ∑_x X(x) log₂ (1 / X(x))` in bits. -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (X : Dist α) : ℝ :=
  ∑ x, if X.pmf x = 0 then 0 else X.pmf x * (-Real.logb 2 (X.pmf x))

/-- Cross-entropy `E_{x ~ X}[-log₂ q(x)]` in bits. -/
noncomputable def crossEntropy {α : Type*} [Fintype α] (X : Dist α) (q : α → ℝ) : ℝ :=
  ∑ x, X.pmf x * (-Real.logb 2 (q x))

/-- Base-2 Kullback–Leibler divergence `KL(P ‖ Q) = ∑_x P(x) log₂(P(x) / Q(x))`. -/
noncomputable def klDiv2 {α : Type*} [Fintype α] (P : Dist α) (Q : α → ℝ) : ℝ :=
  ∑ x, P.pmf x * Real.logb 2 (P.pmf x / Q x)

theorem crossEntropy_eq_shannon_add_kl {α : Type*} [Fintype α] (P : Dist α) {Q : α → ℝ}
    (hQ : ∀ x, 0 < P.pmf x → 0 < Q x) :
    crossEntropy P Q = shannonEntropy P + klDiv2 P Q := by
  unfold crossEntropy shannonEntropy klDiv2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (P.nonneg x).eq_or_lt with h0 | hpos
  · simp [← h0]
  · rw [ite_eq_right hpos.ne']
    have hqx := hQ x hpos
    simp only [Real.logb, Real.log_div hpos.ne' hqx.ne']
    ring

theorem klDiv2_nonneg {α : Type*} [Fintype α] (P : Dist α) {Q : α → ℝ}
    (hQ0 : ∀ x, 0 ≤ Q x) (hQ1 : ∑ x, Q x ≤ 1) (hQpos : ∀ x, 0 < P.pmf x → 0 < Q x) :
    0 ≤ klDiv2 P Q := by
  unfold klDiv2
  simp only [Real.logb, div_eq_mul_inv _ (Real.log 2), ← mul_assoc, ← Finset.sum_mul]
  refine mul_nonneg ?_ (inv_nonneg.2 (Real.log_nonneg (by norm_num)))
  exact SOA.Solomonoff.sum_mul_log_div_nonneg (fun x _ => P.nonneg x) (fun x _ => hQ0 x)
    (fun x _ => hQpos x) (by rwa [P.sum_eq_one])

/-- **Gibbs' inequality in bits**: `H(X) ≤ E_{x ~ X}[-log₂ Q(x)]`. -/
theorem shannonEntropy_le_crossEntropy {α : Type*} [Fintype α] (P : Dist α) {Q : α → ℝ}
    (hQ0 : ∀ x, 0 ≤ Q x) (hQ1 : ∑ x, Q x ≤ 1) (hQpos : ∀ x, 0 < P.pmf x → 0 < Q x) :
    shannonEntropy P ≤ crossEntropy P Q := by
  rw [crossEntropy_eq_shannon_add_kl P hQpos]
  linarith [klDiv2_nonneg P hQ0 hQ1 hQpos]

/-- **Pinsker's inequality in bits (`pinsker_klDiv2`)**, bridging `Dist` / `klDiv2` directly to
`SOA.Solomonoff.sq_sum_abs_sub_le_two_mul_sum_mul_log`: for any finite distribution `P : Dist α`
and subprobability reference `Q` (`Q ≥ 0`, `∑ Q ≤ 1`, `Q > 0` on `supp P`),
`2 * (∑ x, |P.pmf x - Q x|) ^ 2 ≤ (4 * Real.log 2) * klDiv2 P Q`. -/
theorem pinsker_klDiv2 {α : Type*} [Fintype α] (P : Dist α) {Q : α → ℝ}
    (hQ0 : ∀ x, 0 ≤ Q x) (hQ1 : ∑ x, Q x ≤ 1) (hQpos : ∀ x, 0 < P.pmf x → 0 < Q x) :
    2 * (∑ x, |P.pmf x - Q x|) ^ 2 ≤ (4 * Real.log 2) * klDiv2 P Q := by
  have hp := SOA.Solomonoff.sq_sum_abs_sub_le_two_mul_sum_mul_log
    P.nonneg P.sum_eq_one hQ0 hQ1 hQpos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkl : ∑ x, P.pmf x * Real.log (P.pmf x / Q x) = Real.log 2 * klDiv2 P Q := by
    unfold klDiv2
    simp only [Real.logb, div_eq_mul_inv _ (Real.log 2), ← mul_assoc, ← Finset.sum_mul]
    rw [mul_comm (Real.log 2), mul_assoc, mul_inv_cancel₀ hlog2.ne', mul_one]
  linarith

theorem shannonEntropy_uniform (n : ℕ) : shannonEntropy (Dist.uniform n) = n := by
  unfold shannonEntropy Dist.uniform
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have hlog : -Real.logb 2 ((2 : ℝ)⁻¹ ^ n) = n := by
    rw [inv_pow, Real.logb_inv, neg_neg, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one]
  simp only [hpos.ne', ↓reduceIte, hlog]
  rw [Finset.sum_const, card_univ, card_bitVec, nsmul_eq_mul, ← mul_assoc,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]

theorem crossEntropy_nonneg {α : Type*} [Fintype α] (X : Dist α) {Q : α → ℝ}
    (hQpos : ∀ x, 0 < X.pmf x → 0 < Q x) (hQ1 : ∀ x, Q x ≤ 1) :
    0 ≤ crossEntropy X Q := by
  refine Finset.sum_nonneg fun x _ => ?_
  rcases (X.nonneg x).eq_or_lt with h0 | hpos
  · simp [← h0]
  · refine mul_nonneg hpos.le (neg_nonneg.2 ?_)
    exact Real.logb_nonpos (by norm_num) (hQpos x hpos).le (hQ1 x)

/-- Admissible `b`-time models for `X`: `b`-time probabilistic models assigning positive
probability to the support of `X` (preventing `Real.log 0 = 0` artifacts). -/
def AdmissibleModel (b : TimeBudget) {n : ℕ} (X : Dist (BitVec n)) (c : Code) : Prop :=
  IsTimeModel b n c ∧ ∀ x : BitVec n, 0 < X.pmf x → 0 < modelProb b n c x

theorem admissibleModel_unifCode {n : ℕ} {b : TimeBudget} (hb : unifBudget n ≤ b)
    (X : Dist (BitVec n)) : AdmissibleModel b X unifCode := by
  obtain ⟨hm, hp⟩ := isTimeModel_unifCode hb
  exact ⟨hm, fun x _ => by rw [hp x]; positivity⟩

theorem AdmissibleModel.mono {b₁ b₂ : TimeBudget} {n : ℕ} {X : Dist (BitVec n)} {c : Code}
    (hb : b₁ ≤ b₂) (h : AdmissibleModel b₁ X c) :
    AdmissibleModel b₂ X c ∧ ∀ x, modelProb b₂ n c x = modelProb b₁ n c x := by
  obtain ⟨hm', hpeq⟩ := h.1.mono hb
  exact ⟨⟨hm', fun x hx => by rw [hpeq x]; exact h.2 x hx⟩, hpeq⟩

/-- Two-part MDL objective `|P| + E_{x ~ X}[-log₂ P(x)]` (`2601.03220`, Definitions 6 & 8). -/
noncomputable def mdlScore (b : TimeBudget) {n : ℕ} (X : Dist (BitVec n)) (c : Code) : ℝ :=
  (codeLen c : ℝ) + crossEntropy X (modelProb b n c)

theorem codeLen_le_mdlScore {b : TimeBudget} {n : ℕ} {X : Dist (BitVec n)} {c : Code}
    (hc : AdmissibleModel b X c) : (codeLen c : ℝ) ≤ mdlScore b X c := by
  unfold mdlScore
  linarith [crossEntropy_nonneg X hc.2 (fun x => modelProb_le_one hc.1 x)]

open Classical in
/-- **Existence of the MDL-optimal `b`-time probabilistic model** (`2601.03220`, Definition 8,
Eq. (3)), breaking ties by smallest `codeLen`. Because `crossEntropy ≥ 0` and `codesUpto j` is
finite for every `j`, the global minimum over the infinite class `AdmissibleModel b X` is achieved
on a finite search set. -/
theorem exists_mdlMinimizer {n : ℕ} {b : TimeBudget} (X : Dist (BitVec n))
    (hne : ∃ c₀, AdmissibleModel b X c₀) :
    ∃ cStar : Code, AdmissibleModel b X cStar ∧
      (∀ c, AdmissibleModel b X c → mdlScore b X cStar ≤ mdlScore b X c) ∧
      (∀ c, AdmissibleModel b X c → mdlScore b X c ≤ mdlScore b X cStar →
        codeLen cStar ≤ codeLen c) := by
  obtain ⟨c₀, hc₀⟩ := hne
  set J : ℕ := Nat.floor (mdlScore b X c₀) + codeLen c₀
  have hJ : mdlScore b X c₀ ≤ J := by
    have h0 : 0 ≤ mdlScore b X c₀ :=
      le_trans (by positivity) (codeLen_le_mdlScore hc₀)
    have hfl := (Nat.lt_floor_add_one (mdlScore b X c₀)).le
    have h3 := three_le_codeLen c₀
    have hc3 : (1 : ℝ) ≤ codeLen c₀ := by exact_mod_cast (by omega : 1 ≤ codeLen c₀)
    push_cast [J]
    linarith
  let cand : Finset Code := (codesUpto J).filter (AdmissibleModel b X)
  have hc₀_mem : c₀ ∈ cand := by
    refine Finset.mem_filter.2 ⟨mem_codesUpto.2 ?_, hc₀⟩
    have : (codeLen c₀ : ℝ) ≤ J := (codeLen_le_mdlScore hc₀).trans hJ
    exact_mod_cast this
  have hcand_ne : cand.Nonempty := ⟨c₀, hc₀_mem⟩
  obtain ⟨m₁, hm₁_mem, hm₁_min⟩ := cand.exists_min_image (mdlScore b X) hcand_ne
  let best := cand.filter fun c => mdlScore b X c ≤ mdlScore b X m₁
  have hbest_ne : best.Nonempty := ⟨m₁, Finset.mem_filter.2 ⟨hm₁_mem, le_rfl⟩⟩
  obtain ⟨cStar, hcStar_best, hcStar_len⟩ := best.exists_min_image codeLen hbest_ne
  have hcStar_cand : cStar ∈ cand := (Finset.mem_filter.1 hcStar_best).1
  have hcStar_adm : AdmissibleModel b X cStar := (Finset.mem_filter.1 hcStar_cand).2
  have hcStar_score_le_m₁ : mdlScore b X cStar ≤ mdlScore b X m₁ :=
    (Finset.mem_filter.1 hcStar_best).2
  have hcStar_score_eq : mdlScore b X cStar = mdlScore b X m₁ :=
    le_antisymm hcStar_score_le_m₁ (hm₁_min cStar hcStar_cand)
  have hStar_le_c₀ : mdlScore b X cStar ≤ mdlScore b X c₀ :=
    hcStar_score_eq.trans_le (hm₁_min c₀ hc₀_mem)
  refine ⟨cStar, hcStar_adm, ?_, ?_⟩
  · intro c hc
    by_cases hle : codeLen c ≤ J
    · exact hcStar_score_eq.trans_le (hm₁_min c (Finset.mem_filter.2 ⟨mem_codesUpto.2 hle, hc⟩))
    · have hgt : (J : ℝ) < codeLen c := by exact_mod_cast not_le.1 hle
      exact (hStar_le_c₀.trans hJ).trans (hgt.le.trans (codeLen_le_mdlScore hc))
  · intro c hc hsc
    have hclen : codeLen c ≤ J := by
      have : (codeLen c : ℝ) ≤ J :=
        (codeLen_le_mdlScore hc).trans (hsc.trans (hStar_le_c₀.trans hJ))
      exact_mod_cast this
    have hc_best : c ∈ best := Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨mem_codesUpto.2 hclen, hc⟩, hsc.trans hcStar_score_le_m₁⟩
    exact hcStar_len c hc_best

open Classical in
/-- Canonical MDL-minimizing `b`-time model for `X` (`unifCode` fallback if vacuous). -/
noncomputable def mdlOptModel (b : TimeBudget) {n : ℕ} (X : Dist (BitVec n)) : Code :=
  if h : ∃ c₀, AdmissibleModel b X c₀ then Classical.choose (exists_mdlMinimizer X h)
  else unifCode

/-- **Epiplexity `S_b(X)` (`2601.03220`, Definition 8)**: bit length of the MDL-optimal `b`-time
probabilistic model for `X`. -/
noncomputable def epiplexity (b : TimeBudget) {n : ℕ} (X : Dist (BitVec n)) : ℕ :=
  codeLen (mdlOptModel b X)

/-- **Time-bounded entropy `H_b(X)` (`2601.03220`, Definition 8)**: expected code length of `X`
under the MDL-optimal `b`-time probabilistic model. -/
noncomputable def timeEntropy (b : TimeBudget) {n : ℕ} (X : Dist (BitVec n)) : ℝ :=
  crossEntropy X (modelProb b n (mdlOptModel b X))

/-- Total time-bounded MDL `MDL_b(X) = S_b(X) + H_b(X)`. -/
noncomputable def mdlT (b : TimeBudget) {n : ℕ} (X : Dist (BitVec n)) : ℝ :=
  mdlScore b X (mdlOptModel b X)

theorem epiplexity_add_timeEntropy (b : TimeBudget) {n : ℕ} (X : Dist (BitVec n)) :
    (epiplexity b X : ℝ) + timeEntropy b X = mdlT b X := rfl

theorem mdlOptModel_spec {n : ℕ} {b : TimeBudget} (X : Dist (BitVec n))
    (hne : ∃ c₀, AdmissibleModel b X c₀) :
    AdmissibleModel b X (mdlOptModel b X) ∧
      (∀ c, AdmissibleModel b X c → mdlT b X ≤ mdlScore b X c) ∧
      (∀ c, AdmissibleModel b X c → mdlScore b X c ≤ mdlT b X → epiplexity b X ≤ codeLen c) := by
  classical
  have h := Classical.choose_spec (exists_mdlMinimizer X hne)
  have heq : mdlOptModel b X = Classical.choose (exists_mdlMinimizer X hne) := by
    unfold mdlOptModel; exact dite_eq_left hne
  simpa only [mdlT, epiplexity, heq] using h

/-- **Compute monotonicity (`2601.03220`, Basic Property 3)**: increasing the compute budget can
only decrease total time-bounded MDL `MDL_b(X)`. -/
theorem mdlT_anti {n : ℕ} {b₁ b₂ : TimeBudget} (hb : b₁ ≤ b₂) (X : Dist (BitVec n))
    (hne : ∃ c₀, AdmissibleModel b₁ X c₀) :
    mdlT b₂ X ≤ mdlT b₁ X := by
  obtain ⟨hadm₁, -, -⟩ := mdlOptModel_spec X hne
  obtain ⟨hadm₂, hpeq⟩ := hadm₁.mono hb
  obtain ⟨-, hmin₂, -⟩ := mdlOptModel_spec X ⟨_, hadm₂⟩
  refine (hmin₂ (mdlOptModel b₁ X) hadm₂).trans_eq ?_
  unfold mdlT mdlScore crossEntropy
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hpeq x]

/-- **Gibbs lower bound (`2601.03220`, Basic Property 2, left)**: `H(X) ≤ H_b(X)`. -/
theorem shannonEntropy_le_timeEntropy {n : ℕ} {b : TimeBudget} (hb : unifBudget n ≤ b)
    (X : Dist (BitVec n)) : shannonEntropy X ≤ timeEntropy b X := by
  obtain ⟨hadm, -, -⟩ := mdlOptModel_spec X ⟨unifCode, admissibleModel_unifCode hb X⟩
  exact shannonEntropy_le_crossEntropy X (modelProb_nonneg b n _) (le_of_eq hadm.1.2.1) hadm.2

/-- **`2601.03220`, Lemma 15 (Maximum expected description length)**: for every random variable `X`
on `BitVec n` and budget `unifBudget n ≤ b`, `S_b(X) + H_b(X) ≤ n + unifModelConst`. -/
theorem epiplexity_add_timeEntropy_le {n : ℕ} {b : TimeBudget} (hb : unifBudget n ≤ b)
    (X : Dist (BitVec n)) :
    (epiplexity b X : ℝ) + timeEntropy b X ≤ n + unifModelConst := by
  rw [epiplexity_add_timeEntropy]
  obtain ⟨-, hmin, -⟩ := mdlOptModel_spec X ⟨unifCode, admissibleModel_unifCode hb X⟩
  refine (hmin unifCode (admissibleModel_unifCode hb X)).trans ?_
  obtain ⟨-, hp⟩ := isTimeModel_unifCode hb
  unfold mdlScore unifModelConst crossEntropy
  have hlog : ∀ x : BitVec n, -Real.logb 2 (modelProb b n unifCode x) = n := by
    intro x
    rw [hp x, inv_pow, Real.logb_inv, neg_neg, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
  simp_rw [hlog, ← Finset.sum_mul, X.sum_eq_one, one_mul]
  linarith

/-- **`2601.03220`, Lemma 16 (Time-bounded entropy and epiplexity of the uniform distribution)**:
`n ≤ H_b(U_n) ≤ n + c` and `S_b(U_n) ≤ c`, so uniform random noise has maximal time-bounded
entropy and `O(1)` epiplexity. -/
theorem timeEntropy_uniform_bounds {n : ℕ} {b : TimeBudget} (hb : unifBudget n ≤ b) :
    (n : ℝ) ≤ timeEntropy b (Dist.uniform n) ∧
      timeEntropy b (Dist.uniform n) ≤ n + unifModelConst ∧
      epiplexity b (Dist.uniform n) ≤ unifModelConst := by
  have hlow : (n : ℝ) ≤ timeEntropy b (Dist.uniform n) := by
    have := shannonEntropy_le_timeEntropy hb (Dist.uniform n)
    rwa [shannonEntropy_uniform] at this
  have htot := epiplexity_add_timeEntropy_le hb (Dist.uniform n)
  have hep_nonneg : (0 : ℝ) ≤ epiplexity b (Dist.uniform n) := Nat.cast_nonneg _
  have hep_le : (epiplexity b (Dist.uniform n) : ℝ) ≤ unifModelConst := by linarith
  exact ⟨hlow, by linarith, by exact_mod_cast hep_le⟩

/-! ### 5. Heavy-Set Bounds (Lemmas 22 & 23) and PRG Epiplexity (Theorems 9, 12, 17–19) -/

open Classical in
/-- **`2601.03220`, Definition 21 (Heavy set)**: `A_{Q, t} = {z : Q(z) ≥ 2^{-2(m + t)}}`. -/
noncomputable def heavySet {n : ℕ} (Q : BitVec n → ℝ) (m t : ℝ) : Finset (BitVec n) :=
  univ.filter fun z => (2 : ℝ) ^ (-(2 * (m + t))) ≤ Q z

/-- **`2601.03220`, Lemma 22**: if `H(P) = m` and `KL(P ‖ Q) ≤ t` (`0 < m + t`, `0 < Q ≤ 1` on
`supp(P)`), then `P(A_{Q, t}) ≥ 1 / 2`. -/
theorem prob_heavySet_ge_half {n : ℕ} (P : Dist (BitVec n)) {Q : BitVec n → ℝ} {m t : ℝ}
    (hm : shannonEntropy P = m) (hkl : klDiv2 P Q ≤ t) (hmt : 0 < m + t)
    (hQpos : ∀ z, 0 < P.pmf z → 0 < Q z) (hQ1 : ∀ z, Q z ≤ 1) :
    (1 / 2 : ℝ) ≤ P.probSet (heavySet Q m t) := by
  classical
  have hce : crossEntropy P Q ≤ m + t := by
    rw [crossEntropy_eq_shannon_add_kl P hQpos, hm]; linarith
  set A := heavySet Q m t
  set Ac := univ.filter fun z : BitVec n => ¬ ((2 : ℝ) ^ (-(2 * (m + t))) ≤ Q z)
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (BitVec n)))
    (p := fun z => (2 : ℝ) ^ (-(2 * (m + t))) ≤ Q z) P.pmf
  have hAc_bound : (∑ z ∈ Ac, P.pmf z) * (2 * (m + t)) ≤ crossEntropy P Q := by
    calc (∑ z ∈ Ac, P.pmf z) * (2 * (m + t))
        = ∑ z ∈ Ac, P.pmf z * (2 * (m + t)) := Finset.sum_mul _ _ _
      _ ≤ ∑ z ∈ Ac, P.pmf z * (-Real.logb 2 (Q z)) := by
          refine Finset.sum_le_sum fun z hz => ?_
          rcases (P.nonneg z).eq_or_lt with h0 | hpos
          · simp [← h0]
          · have hlt : Q z < (2 : ℝ) ^ (-(2 * (m + t))) := not_le.1 (Finset.mem_filter.1 hz).2
            have hlog : Real.logb 2 (Q z) ≤ -(2 * (m + t)) := by
              calc Real.logb 2 (Q z)
                  ≤ Real.logb 2 ((2 : ℝ) ^ (-(2 * (m + t)))) :=
                    Real.logb_le_logb_of_le (by norm_num) (hQpos z hpos) hlt.le
                _ = -(2 * (m + t)) := Real.logb_rpow (by norm_num) (by norm_num)
            exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
      _ ≤ crossEntropy P Q := by
          unfold crossEntropy
          refine Finset.sum_le_univ_sum_of_nonneg fun z => ?_
          rcases (P.nonneg z).eq_or_lt with h0 | hpos
          · simp [← h0]
          · exact mul_nonneg hpos.le
              (neg_nonneg.2 (Real.logb_nonpos (by norm_num) (hQpos z hpos).le (hQ1 z)))
  have hAc_le_half : ∑ z ∈ Ac, P.pmf z ≤ 1 / 2 := by
    have : (∑ z ∈ Ac, P.pmf z) * (2 * (m + t)) ≤ (1 / 2 : ℝ) * (2 * (m + t)) := by linarith
    exact le_of_mul_le_mul_right this (by linarith)
  unfold Dist.probSet
  rw [P.sum_eq_one] at hsplit
  change (∑ z ∈ A, P.pmf z) + (∑ z ∈ Ac, P.pmf z) = 1 at hsplit
  change 1 / 2 ≤ ∑ z ∈ A, P.pmf z
  linarith

/-- **`2601.03220`, Lemma 23**: under `U_n`, `U_n(A_{Q, t}) ≤ 2^{-(n - 2(m + t))}`. -/
theorem uniform_heavySet_le {n : ℕ} {Q : BitVec n → ℝ} (hQ0 : ∀ z, 0 ≤ Q z)
    (hQ1 : ∑ z, Q z ≤ 1) (m t : ℝ) :
    (Dist.uniform n).probSet (heavySet Q m t) ≤ (2 : ℝ) ^ (-((n : ℝ) - 2 * (m + t))) := by
  classical
  set A := heavySet Q m t
  have hcard : (A.card : ℝ) * (2 : ℝ) ^ (-(2 * (m + t))) ≤ 1 := by
    calc (A.card : ℝ) * (2 : ℝ) ^ (-(2 * (m + t)))
        = ∑ _z ∈ A, (2 : ℝ) ^ (-(2 * (m + t))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ A, Q z := Finset.sum_le_sum fun z hz => (Finset.mem_filter.1 hz).2
      _ ≤ ∑ z : BitVec n, Q z := Finset.sum_le_univ_sum_of_nonneg hQ0
      _ ≤ 1 := hQ1
  unfold Dist.probSet Dist.uniform
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul]
  have hpow_n : ((2 : ℝ)⁻¹ ^ n : ℝ) = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, Real.rpow_neg (by norm_num)]
  rw [hpow_n]
  have hrhs : (2 : ℝ) ^ (-((n : ℝ) - 2 * (m + t))) =
      (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (2 * (m + t)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; ring
  rw [hrhs]
  have hA : (A.card : ℝ) ≤ (2 : ℝ) ^ (2 * (m + t)) := by
    have hmul := mul_le_mul_of_nonneg_right hcard
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * (m + t)))
    rw [mul_assoc, ← Real.rpow_add (by norm_num)] at hmul
    simpa using hmul
  calc (A.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ))
      ≤ (2 : ℝ) ^ (2 * (m + t)) * (2 : ℝ) ^ (-(n : ℝ)) :=
        mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (2 * (m + t)) := mul_comm _ _

/-- A `steps`-round `Code.evaln` pseudorandom generator `G : BitVec k → BitVec n` (`k < n`) with
distinguishing advantage at most `ε` against all `steps`-round `runTape` tests. -/
def IsTapePRG {k n : ℕ} (steps : ℕ) (ε : ℝ) (G : BitVec k → BitVec n) : Prop :=
  k < n ∧ 0 ≤ ε ∧
  ∀ (fuel : ℕ) (c : Code) (reg : ℕ) (pred : Option (List Bool × ℕ) → Bool),
    |((Dist.uniform k).map G).expect
        (fun x => if pred (runTape steps fuel c (wordTape x) reg []) then 1 else 0) -
      (Dist.uniform n).expect
        (fun x => if pred (runTape steps fuel c (wordTape x) reg []) then 1 else 0)| ≤ ε

private theorem sum_Icc_gt_le_of_nonneg {z : ℝ} (hz : 0 ≤ z) (m : ℕ) :
    (∑ u ∈ Finset.Icc 1 m, if (u : ℝ) < z then (1 : ℝ) else 0) ≤ z := by
  induction m with
  | zero => simp [hz]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    by_cases hlt : ((m + 1 : ℕ) : ℝ) < z
    · rw [ite_eq_left hlt]
      have hle1 : ∑ u ∈ Finset.Icc 1 m, (if (u : ℝ) < z then (1 : ℝ) else 0) ≤ m := by
        calc ∑ u ∈ Finset.Icc 1 m, (if (u : ℝ) < z then (1 : ℝ) else 0)
            ≤ ∑ _u ∈ Finset.Icc 1 m, (1 : ℝ) :=
              Finset.sum_le_sum fun u _ => by split_ifs <;> norm_num
          _ = m := by simp
      push_cast at hlt
      linarith
    · rw [ite_eq_right hlt, add_zero]
      exact ih

private theorem sum_inv_two_pow_Icc_lt_one (m : ℕ) :
    ∑ t ∈ Finset.Icc 1 m, (2 : ℝ)⁻¹ ^ t < 1 := by
  have heq : ∀ k : ℕ, ∑ t ∈ Finset.Icc 1 k, (2 : ℝ)⁻¹ ^ t = 1 - (2 : ℝ)⁻¹ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
      ring
  rw [heq m]
  have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  linarith

/-- **`2601.03220`, Theorem 17 (PRGs have nearly maximal time-bounded entropy)**:
for any `(b.evalSteps, ε)`-PRG `G : BitVec k → BitVec n` (`1 ≤ n`, `unifBudget n ≤ b`),
`n - 2 - n * ε < H_b(G(U_k))`. -/
theorem timeEntropy_prg_gt {k n : ℕ} {b : TimeBudget} {ε : ℝ} {G : BitVec k → BitVec n}
    (hn : 1 ≤ n) (hb : unifBudget n ≤ b) (hprg : IsTapePRG b.evalSteps ε G) :
    (n : ℝ) - 2 - n * ε < timeEntropy b ((Dist.uniform k).map G) := by
  classical
  set Y := (Dist.uniform k).map G
  obtain ⟨hadm, -, -⟩ := mdlOptModel_spec Y ⟨unifCode, admissibleModel_unifCode hb Y⟩
  set cStar := mdlOptModel b Y
  set P := modelProb b n cStar
  have hpt : ∀ x : BitVec n, 0 < Y.pmf x →
      ((n - 1 : ℕ) : ℝ) -
        (∑ t ∈ Finset.Icc 1 (n - 1), if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0) ≤
          -Real.logb 2 (P x) := by
    intro x hx
    have hPx_pos : 0 < P x := hadm.2 x hx
    have hPx_le1 : P x ≤ 1 := modelProb_le_one hadm.1 x
    set z := -Real.logb 2 (P x)
    have hz0 : 0 ≤ z := neg_nonneg.2 (Real.logb_nonpos (by norm_num) hPx_pos.le hPx_le1)
    have hlayer := sum_Icc_gt_le_of_nonneg hz0 (n - 1)
    have hrewrite :
        (∑ u ∈ Finset.Icc 1 (n - 1), if (u : ℝ) < z then (1 : ℝ) else 0) =
          ((n - 1 : ℕ) : ℝ) -
            ∑ t ∈ Finset.Icc 1 (n - 1), if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0 := by
      have hcomp : ∀ u ∈ Finset.Icc 1 (n - 1),
          (if (u : ℝ) < z then (1 : ℝ) else 0) =
            1 - (if (2 : ℝ)⁻¹ ^ u ≤ P x then (1 : ℝ) else 0) := by
        intro u _
        have hiff : ¬ ((u : ℝ) < z) ↔ (2 : ℝ)⁻¹ ^ u ≤ P x := by
          rw [not_lt]
          dsimp [z]
          constructor
          · intro hle
            have h1 : -(u : ℝ) ≤ Real.logb 2 (P x) := by linarith
            have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
            rw [Real.rpow_logb (by norm_num) (by norm_num) hPx_pos,
              Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow] at h2
            exact h2
          · intro hpow
            have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ u := by positivity
            have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpow_pos hpow
            rw [inv_pow, Real.logb_inv, Real.logb_pow,
              Real.logb_self_eq_one (by norm_num), mul_one] at hlog
            linarith
        by_cases hu : (u : ℝ) < z
        · have hnot : ¬ (2 : ℝ)⁻¹ ^ u ≤ P x := fun h => absurd hu (hiff.2 h)
          rw [ite_eq_left hu, ite_eq_right hnot, sub_zero]
        · rw [ite_eq_right hu, ite_eq_left (hiff.1 hu), sub_self]
      rw [Finset.sum_congr rfl hcomp, Finset.sum_sub_distrib, Finset.sum_const,
        Nat.card_Icc, show n - 1 + 1 - 1 = n - 1 by omega, nsmul_eq_mul, mul_one]
      congr 1
      refine Finset.sum_bij (fun u _ => n - u) ?_ ?_ ?_ ?_
      · intro u hu; have := Finset.mem_Icc.1 hu; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      · intro u₁ hu₁ u₂ hu₂ h
        have := Finset.mem_Icc.1 hu₁; have := Finset.mem_Icc.1 hu₂; omega
      · intro t ht
        have := Finset.mem_Icc.1 ht
        exact ⟨n - t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro u hu
        have := Finset.mem_Icc.1 hu
        rw [show n - (n - u) = u by omega]
    linarith
  have hthresh : ∀ t ∈ Finset.Icc 1 (n - 1),
      Y.expect (fun x => if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0) ≤
        (2 : ℝ)⁻¹ ^ t + ε := by
    intro t ht
    let pred : Option (List Bool × ℕ) → Bool := fun o =>
      match o with
      | none => false
      | some (_, out) =>
          @decide ((2 : ℝ)⁻¹ ^ (n - t) ≤ (out.unpair.1 : ℝ) / (2 : ℝ) ^ out.unpair.2)
            (Classical.propDecidable _)
    have hind : ∀ x : BitVec n,
        (if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0) =
          (if pred (runTape b.evalSteps b.fuel cStar (wordTape x) (Nat.pair 2 n) [])
           then 1 else 0) := by
      intro x
      obtain ⟨⟨bits, out⟩, hr⟩ := Option.isSome_iff_exists.1 (hadm.1.1 x)
      simp [P, modelProb, pred, hr, @decide_eq_true_eq _ (Classical.propDecidable _)]
    set At := univ.filter fun x : BitVec n => (2 : ℝ)⁻¹ ^ (n - t) ≤ P x
    have hcard_At : (At.card : ℝ) * (2 : ℝ)⁻¹ ^ (n - t) ≤ 1 := by
      calc (At.card : ℝ) * (2 : ℝ)⁻¹ ^ (n - t)
          = ∑ _x ∈ At, (2 : ℝ)⁻¹ ^ (n - t) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ At, P x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 hx).2
        _ ≤ ∑ x : BitVec n, P x := Finset.sum_le_univ_sum_of_nonneg (modelProb_nonneg b n cStar)
        _ = 1 := hadm.1.2.1
    have hunif_le : (Dist.uniform n).expect
        (fun x => if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0) ≤ (2 : ℝ)⁻¹ ^ t := by
      unfold Dist.expect Dist.uniform
      dsimp only
      have hsum_At : (∑ x : BitVec n,
          (2 : ℝ)⁻¹ ^ n * (if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0)) =
            (2 : ℝ)⁻¹ ^ n * At.card := by
        rw [← Finset.mul_sum, Finset.sum_boole]
      rw [hsum_At]
      have ht_le : t ≤ n := by have := (Finset.mem_Icc.1 ht).2; omega
      have hsplit_pow : (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ t * (2 : ℝ)⁻¹ ^ (n - t) := by
        rw [← pow_add, show t + (n - t) = n by omega]
      rw [hsplit_pow, mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ (n - t))]
      calc (2 : ℝ)⁻¹ ^ t * ((At.card : ℝ) * (2 : ℝ)⁻¹ ^ (n - t))
          ≤ (2 : ℝ)⁻¹ ^ t * 1 := mul_le_mul_of_nonneg_left hcard_At (by positivity)
        _ = (2 : ℝ)⁻¹ ^ t := mul_one _
    have hadv := hprg.2.2 b.fuel cStar (Nat.pair 2 n) pred
    simp_rw [← hind] at hadv
    linarith [(abs_le.1 hadv).2]
  have hexp_ge :
      ((n - 1 : ℕ) : ℝ) -
        ∑ t ∈ Finset.Icc 1 (n - 1),
          Y.expect (fun x => if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0) ≤
        timeEntropy b Y := by
    unfold timeEntropy crossEntropy
    have hsum_pt :
        ∑ x : BitVec n, Y.pmf x *
            (((n - 1 : ℕ) : ℝ) -
              ∑ t ∈ Finset.Icc 1 (n - 1), if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0) ≤
          ∑ x : BitVec n, Y.pmf x * (-Real.logb 2 (P x)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rcases (Y.nonneg x).eq_or_lt with h0 | hpos
      · simp [← h0]
      · exact mul_le_mul_of_nonneg_left (hpt x hpos) hpos.le
    refine le_trans ?_ hsum_pt
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Y.sum_eq_one, one_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl
  have hsum_thresh :
      ∑ t ∈ Finset.Icc 1 (n - 1),
          Y.expect (fun x => if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0) <
        1 + (n : ℝ) * ε := by
    calc ∑ t ∈ Finset.Icc 1 (n - 1),
            Y.expect (fun x => if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0)
        ≤ ∑ t ∈ Finset.Icc 1 (n - 1), ((2 : ℝ)⁻¹ ^ t + ε) := Finset.sum_le_sum hthresh
      _ = (∑ t ∈ Finset.Icc 1 (n - 1), (2 : ℝ)⁻¹ ^ t) + ((n - 1 : ℕ) : ℝ) * ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            show n - 1 + 1 - 1 = n - 1 by omega, nsmul_eq_mul]
      _ < 1 + (n : ℝ) * ε := by
          have hgeom := sum_inv_two_pow_Icc_lt_one (n - 1)
          have hε0 := hprg.2.1
          have hn1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
          have hmulε : ((n - 1 : ℕ) : ℝ) * ε ≤ (n : ℝ) * ε :=
            mul_le_mul_of_nonneg_right hn1 hε0
          linarith
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  linarith

/-- **`2601.03220`, Theorems 12 & 18 (Deterministic creation of time-bounded entropy)**:
applying a deterministic PRG `G : BitVec k → BitVec n` to `U_k` strictly increases time-bounded
entropy by at least `n - k - n * ε - (unifModelConst + 2)`. -/
theorem timeEntropy_prg_sub_uniform_gt {k n : ℕ} {b bSeed : TimeBudget} {ε : ℝ}
    {G : BitVec k → BitVec n} (hn : 1 ≤ n) (hb : unifBudget n ≤ b)
    (hbSeed : unifBudget k ≤ bSeed) (hprg : IsTapePRG b.evalSteps ε G) :
    (n : ℝ) - k - n * ε - (unifModelConst + 2) <
      timeEntropy b ((Dist.uniform k).map G) - timeEntropy bSeed (Dist.uniform k) := by
  have hG := timeEntropy_prg_gt hn hb hprg
  have hUk := (timeEntropy_uniform_bounds hbSeed).2.1
  linarith

/-- **`2601.03220`, Theorems 9 & 19 (CSPRNGs have `O(1)` epiplexity)**:
pseudorandom streams carry essentially zero learnable structural information (`S_b(G(U_k)) <
unifModelConst + 2 + n * ε`), despite being generated from compact deterministic seeds. -/
theorem epiplexity_prg_lt {k n : ℕ} {b : TimeBudget} {ε : ℝ} {G : BitVec k → BitVec n}
    (hn : 1 ≤ n) (hb : unifBudget n ≤ b) (hprg : IsTapePRG b.evalSteps ε G) :
    (epiplexity b ((Dist.uniform k).map G) : ℝ) < (unifModelConst + 2) + n * ε := by
  have htot := epiplexity_add_timeEntropy_le hb ((Dist.uniform k).map G)
  have hH := timeEntropy_prg_gt hn hb hprg
  linarith

/-! ### 6. Unconditional Concrete Non-Vacuity & Sharpness: The 3-Bit Parity PRG -/

/-- Concrete generator `parityPRG : BitVec 2 → BitVec 3`, `(b₀, b₁) ↦ (b₀, b₁, b₀ ^^ b₁)`. -/
def parityPRG (s : BitVec 2) : BitVec 3 :=
  BitVec.ofBoolListLE [s.getLsbD 0, s.getLsbD 1, bne (s.getLsbD 0) (s.getLsbD 1)]

/-- Pairwise independence of `parityPRG`: for ANY indices `i₁, i₂ : ℕ` and bits `v₁, v₂ : Bool`,
`parityPRG(U_2)` and `U_3` have identical joint marginal probability on `(tape i₁, tape i₂)`. -/
theorem parityPRG_two_query_marginal (i₁ i₂ : ℕ) (v₁ v₂ : Bool) :
    ((Dist.uniform 2).map parityPRG).expect
        (fun x => if wordTape x i₁ = v₁ ∧ wordTape x i₂ = v₂ then 1 else 0) =
      (Dist.uniform 3).expect
        (fun x => if wordTape x i₁ = v₁ ∧ wordTape x i₂ = v₂ then 1 else 0) := by
  rw [Dist.expect_map]
  unfold Dist.expect Dist.uniform
  dsimp only [Function.comp_apply]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hclamp : ∀ (x : BitVec 3) (j : ℕ), wordTape x j = wordTape x (min j 3) := by
    intro x j
    rcases lt_or_ge j 3 with hj | hj
    · rw [min_eq_left hj.le]
    · rw [min_eq_right hj]; simp [wordTape, not_lt.2 hj]
  simp_rw [hclamp _ i₁, hclamp _ i₂]
  set j₁ := min i₁ 3
  set j₂ := min i₂ 3
  have hj₁ : j₁ < 4 := by omega
  have hj₂ : j₂ < 4 := by omega
  let f₁ : Fin 4 := ⟨j₁, hj₁⟩
  let f₂ : Fin 4 := ⟨j₂, hj₂⟩
  change (2 : ℝ)⁻¹ ^ 2 *
      (∑ s : BitVec 2, if wordTape (parityPRG s) f₁.val = v₁ ∧
          wordTape (parityPRG s) f₂.val = v₂ then (1 : ℝ) else 0) =
    (2 : ℝ)⁻¹ ^ 3 *
      (∑ x : BitVec 3, if wordTape x f₁.val = v₁ ∧ wordTape x f₂.val = v₂ then (1 : ℝ) else 0)
  simp only [Finset.sum_boole]
  have hcard_fin : ∀ (a₁ a₂ : Fin 4) (b₁ b₂ : Bool),
      2 * (univ.filter fun s : BitVec 2 =>
          wordTape (parityPRG s) a₁.val = b₁ ∧ wordTape (parityPRG s) a₂.val = b₂).card =
        (univ.filter fun x : BitVec 3 =>
          wordTape x a₁.val = b₁ ∧ wordTape x a₂.val = b₂).card := by
    decide
  have hreal : (2 : ℝ) * ((univ.filter fun s : BitVec 2 =>
        wordTape (parityPRG s) f₁.val = v₁ ∧ wordTape (parityPRG s) f₂.val = v₂).card : ℝ) =
      ((univ.filter fun x : BitVec 3 =>
        wordTape x f₁.val = v₁ ∧ wordTape x f₂.val = v₂).card : ℝ) := by
    exact_mod_cast hcard_fin f₁ f₂ v₁ v₂
  linarith

private theorem runTape_one_congr (fuel : ℕ) (c : Code) (t₁ t₂ : ℕ → Bool) (reg : ℕ)
    (acc : List Bool) :
    runTape 1 fuel c t₁ reg acc = runTape 1 fuel c t₂ reg acc := by
  simp only [runTape]

private theorem exists_one_query_runTape_two (fuel : ℕ) (c : Code) (reg : ℕ) (acc : List Bool) :
    ∃ idx : ℕ, ∀ t₁ t₂ : ℕ → Bool, t₁ idx = t₂ idx →
      runTape 2 fuel c t₁ reg acc = runTape 2 fuel c t₂ reg acc := by
  rcases hev : Code.evaln fuel c reg with _ | out
  · exact ⟨0, fun _ _ _ => by simp [runTape, hev]⟩
  · refine ⟨out.unpair.1 / 4, fun t₁ t₂ h => ?_⟩
    rw [runTape, runTape, hev]
    dsimp only
    split_ifs
    · rfl
    · rw [h]; exact runTape_one_congr fuel c t₁ t₂ _ _
    · exact runTape_one_congr fuel c t₁ t₂ _ _
    · exact runTape_one_congr fuel c t₁ t₂ _ _

private theorem exists_two_queries_runTape_three (fuel : ℕ) (c : Code) (reg : ℕ) (acc : List Bool) :
    ∃ (i₁ : ℕ) (i₂ : Bool → ℕ), ∀ t₁ t₂ : ℕ → Bool,
      t₁ i₁ = t₂ i₁ → t₁ (i₂ (t₁ i₁)) = t₂ (i₂ (t₁ i₁)) →
        runTape 3 fuel c t₁ reg acc = runTape 3 fuel c t₂ reg acc := by
  rcases hev : Code.evaln fuel c reg with _ | out
  · exact ⟨0, fun _ => 0, fun _ _ _ _ => by simp [runTape, hev]⟩
  · obtain ⟨idx_f, hf⟩ := exists_one_query_runTape_two fuel c
      (Nat.pair false.toNat out.unpair.2) acc
    obtain ⟨idx_t, ht⟩ := exists_one_query_runTape_two fuel c
      (Nat.pair true.toNat out.unpair.2) acc
    obtain ⟨idx_2, h2_eq⟩ := exists_one_query_runTape_two fuel c out.unpair.2 (acc ++ [false])
    obtain ⟨idx_3, h3_eq⟩ := exists_one_query_runTape_two fuel c out.unpair.2 (acc ++ [true])
    by_cases h0 : out.unpair.1 % 4 = 0
    · exact ⟨0, fun _ => 0, fun _ _ _ _ => by rw [runTape, runTape, hev]; simp [h0]⟩
    by_cases h1 : out.unpair.1 % 4 = 1
    · refine ⟨out.unpair.1 / 4, fun b => if b then idx_t else idx_f, fun t₁ t₂ hb₁ hb₂ => ?_⟩
      rw [runTape, runTape, hev]
      simp only [h1, one_ne_zero, ↓reduceIte]
      rw [← hb₁]
      cases hval : t₁ (out.unpair.1 / 4)
      · rw [hval] at hb₂; exact hf t₁ t₂ hb₂
      · rw [hval] at hb₂; exact ht t₁ t₂ hb₂
    by_cases h2 : out.unpair.1 % 4 = 2
    · refine ⟨idx_2, fun _ => idx_2, fun t₁ t₂ hb₁ _ => ?_⟩
      rw [runTape, runTape, hev]
      simp only [h2, OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      exact h2_eq t₁ t₂ hb₁
    · refine ⟨idx_3, fun _ => idx_3, fun t₁ t₂ hb₁ _ => ?_⟩
      rw [runTape, runTape, hev]
      simp only [h0, h1, h2, ↓reduceIte]
      exact h3_eq t₁ t₂ hb₁

/-- **Unconditional Non-Vacuity**: `parityPRG : BitVec 2 → BitVec 3` is a `(steps = 3, ε = 0)`-PRG
against *every* `Code.evaln` distinguisher (of any fuel and any code length), with zero axioms. -/
theorem isTapePRG_parityPRG : IsTapePRG 3 0 parityPRG := by
  refine ⟨by decide, le_rfl, fun fuel c reg pred => ?_⟩
  obtain ⟨i₁, i₂, hdet⟩ := exists_two_queries_runTape_three fuel c reg []
  let canonicalTape (v₁ v₂ : Bool) : ℕ → Bool := fun j =>
    if j = i₁ then v₁ else if j = i₂ v₁ then v₂ else false
  have hpart : ∀ (D : Dist (BitVec 3)),
      D.expect (fun x => if pred (runTape 3 fuel c (wordTape x) reg []) then (1 : ℝ) else 0) =
        ∑ v₁ : Bool, ∑ v₂ : Bool,
          (if i₂ v₁ = i₁ ∧ v₂ ≠ v₁ then 0
           else
             let cell := D.expect
               (fun x => if wordTape x i₁ = v₁ ∧ wordTape x (i₂ v₁) = v₂ then (1 : ℝ) else 0)
             let val : ℝ :=
               if pred (runTape 3 fuel c (canonicalTape v₁ v₂) reg []) then 1 else 0
             cell * val) := by
    intro D
    unfold Dist.expect
    simp_rw [Finset.sum_mul]
    have hpt : ∀ x : BitVec 3,
        D.pmf x * (if pred (runTape 3 fuel c (wordTape x) reg []) then (1 : ℝ) else 0) =
          ∑ v₁ : Bool, ∑ v₂ : Bool,
            if i₂ v₁ = i₁ ∧ v₂ ≠ v₁ then 0
            else
              (D.pmf x * (if wordTape x i₁ = v₁ ∧ wordTape x (i₂ v₁) = v₂ then (1 : ℝ) else 0)) *
                (if pred (runTape 3 fuel c (canonicalTape v₁ v₂) reg []) then 1 else 0) := by
      intro x
      set b₁ := wordTape x i₁
      set b₂ := wordTape x (i₂ b₁)
      rw [Fintype.sum_eq_single b₁, Fintype.sum_eq_single b₂]
      · have hnot : ¬ (i₂ b₁ = i₁ ∧ b₂ ≠ b₁) := by
          rintro ⟨heq, hne⟩; exact hne (by dsimp [b₁, b₂]; rw [heq])
        have hboth : wordTape x i₁ = b₁ ∧ wordTape x (i₂ b₁) = b₂ := ⟨rfl, rfl⟩
        rw [ite_eq_right hnot, ite_eq_left hboth, mul_one]
        have hc1 : canonicalTape b₁ b₂ i₁ = wordTape x i₁ := by simp [canonicalTape, b₁]
        have hc2 : canonicalTape b₁ b₂ (i₂ b₁) = wordTape x (i₂ b₁) := by
          by_cases heq : i₂ b₁ = i₁
          · simp [canonicalTape, heq, b₁]
          · simp [canonicalTape, heq, b₂]
        have hrun := hdet (wordTape x) (canonicalTape b₁ b₂) hc1.symm (by simpa [b₁] using hc2.symm)
        rw [hrun]
      · intro v₂ hv₂
        by_cases hcond : i₂ b₁ = i₁ ∧ v₂ ≠ b₁
        · simp [hcond]
        · simp [hcond, b₂, hv₂.symm]
      · intro v₁ hv₁
        refine Finset.sum_eq_zero fun v₂ _ => ?_
        by_cases hcond : i₂ v₁ = i₁ ∧ v₂ ≠ v₁
        · simp [hcond]
        · simp [hcond, b₁, hv₁.symm]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₂ _ => ?_
    by_cases hcond : i₂ v₁ = i₁ ∧ v₂ ≠ v₁
    · simp [hcond]
    · simp only [hcond, ↓reduceIte, ← Finset.sum_mul]
  rw [hpart ((Dist.uniform 2).map parityPRG), hpart (Dist.uniform 3)]
  have heq_sums :
      (∑ v₁ : Bool, ∑ v₂ : Bool,
        if i₂ v₁ = i₁ ∧ v₂ ≠ v₁ then (0 : ℝ)
        else ((Dist.uniform 2).map parityPRG).expect
            (fun x => if wordTape x i₁ = v₁ ∧ wordTape x (i₂ v₁) = v₂ then 1 else 0) *
          (if pred (runTape 3 fuel c (canonicalTape v₁ v₂) reg []) then 1 else 0)) =
      (∑ v₁ : Bool, ∑ v₂ : Bool,
        if i₂ v₁ = i₁ ∧ v₂ ≠ v₁ then (0 : ℝ)
        else (Dist.uniform 3).expect
            (fun x => if wordTape x i₁ = v₁ ∧ wordTape x (i₂ v₁) = v₂ then 1 else 0) *
          (if pred (runTape 3 fuel c (canonicalTape v₁ v₂) reg []) then 1 else 0)) := by
    refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
    rw [parityPRG_two_query_marginal i₁ (i₂ v₁) v₁ v₂]
  dsimp only
  rw [heq_sums, sub_self, abs_zero]

/-- Non-vacuity corollary: at budget `b = ⟨3, 7, unifFuelBound 3⟩`, `parityPRG(U_2)` has
`H_b(parityPRG(U_2)) > 1` and `S_b(parityPRG(U_2)) < unifModelConst + 2` unconditionally. -/
theorem parityPRG_epiplexity_and_entropy :
    let b : TimeBudget := ⟨3, 7, unifFuelBound 3⟩
    (1 : ℝ) < timeEntropy b ((Dist.uniform 2).map parityPRG) ∧
      (epiplexity b ((Dist.uniform 2).map parityPRG) : ℝ) < unifModelConst + 2 := by
  intro b
  have hb : unifBudget 3 ≤ b := ⟨by decide, by decide, le_rfl⟩
  have h1 := timeEntropy_prg_gt (by decide : 1 ≤ 3) hb isTapePRG_parityPRG
  have h2 := epiplexity_prg_lt (by decide : 1 ≤ 3) hb isTapePRG_parityPRG
  norm_num at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- 4-step transition function reading `x[0], x[1], x[2]` and outputting `x[0] ^^ x[1] ^^ x[2]`. -/
def parityDistStep (reg : ℕ) : ℕ :=
  let st := reg.unpair.1
  let acc := reg.unpair.2
  if st = 10 then
    Nat.pair 1 20
  else if acc = 20 then
    Nat.pair 5 (30 + st)
  else if acc = 30 ∨ acc = 31 then
    let xor01 := (acc - 30 + st) % 2
    Nat.pair 9 (40 + xor01)
  else
    let xor012 := (acc - 40 + st) % 2
    Nat.pair 0 xor012

theorem primrec_parityDistStep : Primrec parityDistStep := by
  primrec_tac

/-- **Sharpness Test**: 1 additional step (`evalSteps = 4`, allowing 3 bit queries) breaks
`parityPRG` with distinguishing advantage `1 / 2` (so `IsTapePRG 4 ε parityPRG` is false for all
`ε < 1 / 2`). -/
theorem not_isTapePRG_parityPRG_four {ε : ℝ} (hε : ε < 1 / 2) :
    ¬ IsTapePRG 4 ε parityPRG := by
  intro hprg
  obtain ⟨cD, hcD⟩ := Code.exists_code.1 (Partrec.nat_iff.1 primrec_parityDistStep.to_comp.partrec)
  have hev : ∀ r, Code.eval cD r = Part.some (parityDistStep r) := fun r => congrFun hcD r
  let regs : Finset ℕ := {Nat.pair 10 0, Nat.pair 0 20, Nat.pair 1 20,
    Nat.pair 0 30, Nat.pair 1 30, Nat.pair 0 31, Nat.pair 1 31,
    Nat.pair 0 40, Nat.pair 1 40, Nat.pair 0 41, Nat.pair 1 41}
  classical
  let f : ℕ → ℕ := fun r =>
    Nat.find (Code.evaln_complete.1 (by rw [hev r]; exact Part.mem_some _))
  set fuel := regs.sup f
  have hstep : ∀ r ∈ regs, Code.evaln fuel cD r = some (parityDistStep r) := fun r hr => by
    have hex : ∃ k, parityDistStep r ∈ Code.evaln k cD r :=
      Code.evaln_complete.1 (by rw [hev r]; exact Part.mem_some _)
    exact Code.evaln_mono (Finset.le_sup hr) (Nat.find_spec hex)
  have hrun : ∀ x : BitVec 3,
      runTape 4 fuel cD (wordTape x) (Nat.pair 10 0) [] =
        some ([], (bne (bne (x.getLsbD 0) (x.getLsbD 1)) (x.getLsbD 2)).toNat) := by
    intro x
    have hr0 : Code.evaln fuel cD (Nat.pair 10 0) = some (Nat.pair 1 20) := by
      rw [hstep _ (by simp [regs])]; simp [parityDistStep]
    rw [runTape, hr0]
    simp only [Nat.unpair_pair, show (1 : ℕ) % 4 = 1 by decide,
      show (1 : ℕ) / 4 = 0 by decide, one_ne_zero, ↓reduceIte, wordTape,
      show (0 : ℕ) < 3 by decide]
    cases b0 : x.getLsbD 0 <;> cases b1 : x.getLsbD 1 <;> cases b2 : x.getLsbD 2
    all_goals
      simp only [Bool.toNat_false, Bool.toNat_true]
      rw [runTape, hstep _ (by simp [regs])]
      simp only [parityDistStep, Nat.unpair_pair]
      norm_num
      simp only [wordTape, show (1 : ℕ) < 3 by decide, ↓reduceIte, b1,
        Bool.toNat_false, Bool.toNat_true]
      rw [runTape, hstep _ (by simp [regs])]
      simp only [parityDistStep, Nat.unpair_pair]
      norm_num
      simp only [wordTape, show (2 : ℕ) < 3 by decide, ↓reduceIte, b2,
        Bool.toNat_false, Bool.toNat_true]
      rw [runTape, hstep _ (by simp [regs])]
      simp [parityDistStep]
  let pred : Option (List Bool × ℕ) → Bool := fun o =>
    match o with
    | some (_, 0) => true
    | _ => false
  have hadv := hprg.2.2 fuel cD (Nat.pair 10 0) pred
  have hG_one : ((Dist.uniform 2).map parityPRG).expect
      (fun x => if pred (runTape 4 fuel cD (wordTape x) (Nat.pair 10 0) []) then (1 : ℝ) else 0) =
        1 := by
    rw [Dist.expect_map]
    unfold Dist.expect Dist.uniform
    dsimp only [Function.comp_apply]
    simp_rw [hrun]
    have hp0 : ∀ s : BitVec 2,
        bne (bne ((parityPRG s).getLsbD 0) ((parityPRG s).getLsbD 1))
          ((parityPRG s).getLsbD 2) = false := by
      intro s; revert s; decide
    simp_rw [hp0]
    simp only [Bool.toNat_false, pred, ↓reduceIte, mul_one]
    rw [Finset.sum_const, card_univ, card_bitVec]
    norm_num
  have hU_half : (Dist.uniform 3).expect
      (fun x => if pred (runTape 4 fuel cD (wordTape x) (Nat.pair 10 0) []) then (1 : ℝ) else 0) =
        1 / 2 := by
    unfold Dist.expect Dist.uniform
    dsimp only
    simp_rw [hrun]
    rw [← Finset.mul_sum, Finset.sum_boole]
    have hcard4 : (univ.filter fun x : BitVec 3 =>
        pred (some ([], (bne (bne (x.getLsbD 0) (x.getLsbD 1))
          (x.getLsbD 2)).toNat)) = true).card = 4 := by
      decide
    rw [hcard4]
    norm_num
  rw [hG_one, hU_half] at hadv
  norm_num at hadv
  linarith

/-! ### 7. Conditional Epiplexity & One-Way Permutations (Theorem 25 & Corollary 26) -/

/-- Concatenate two bitvectors `x : BitVec m` and `y : BitVec n` onto a single bit-tape. -/
def pairTape {m n : ℕ} (x : BitVec m) (y : BitVec n) (i : ℕ) : Bool :=
  if i < m then x.getLsbD i else if i < m + n then y.getLsbD (i - m) else false

/-- Conditional probability `P(y | x)` evaluated by `c` under budget `b`. -/
noncomputable def condModelProb (b : TimeBudget) (m n : ℕ) (c : Code)
    (x : BitVec m) (y : BitVec n) : ℝ :=
  match runTape b.evalSteps b.fuel c (pairTape x y) (Nat.pair 2 (Nat.pair m n)) [] with
  | none => 0
  | some (_, out) => (out.unpair.1 : ℝ) / (2 : ℝ) ^ out.unpair.2

/-- Conditional sampler `Sample(x, u)` producing `y : BitVec n` from condition `x` and coins `u`. -/
def condModelSample (b : TimeBudget) (m n : ℕ) {r : ℕ} (c : Code)
    (x : BitVec m) (u : BitVec r) : Option (BitVec n) :=
  match runTape b.sampleSteps b.fuel c (pairTape x u) (Nat.pair 3 (Nat.pair 0 n)) [] with
  | none => none
  | some (bits, _) => if bits.length = n then some (listToBitVec n bits) else none

/-- **`b`-time conditional probabilistic model `P(Y | X)` (`2601.03220`, Definition 11)**. -/
def IsCondTimeModel (b : TimeBudget) (m n : ℕ) (c : Code) : Prop :=
  (∀ (x : BitVec m) (y : BitVec n),
    (runTape b.evalSteps b.fuel c (pairTape x y) (Nat.pair 2 (Nat.pair m n)) []).isSome) ∧
  (∀ x : BitVec m, ∑ y : BitVec n, condModelProb b m n c x y = 1) ∧
  ∃ r ≤ b.sampleSteps,
    (∀ (x : BitVec m) (u : BitVec r), (condModelSample b m n c x u).isSome) ∧
    ∀ (x : BitVec m) (y : BitVec n),
      (((univ.filter fun u : BitVec r => condModelSample b m n c x u = some y).card : ℝ) /
        (2 : ℝ) ^ r) = condModelProb b m n c x y

theorem condModelProb_nonneg (b : TimeBudget) (m n : ℕ) (c : Code) (x : BitVec m) (y : BitVec n) :
    0 ≤ condModelProb b m n c x y := by
  unfold condModelProb
  rcases runTape b.evalSteps b.fuel c (pairTape x y) (Nat.pair 2 (Nat.pair m n)) []
    with _ | ⟨_, out⟩
  · exact le_rfl
  · dsimp only; positivity

theorem condModelProb_le_one {b : TimeBudget} {m n : ℕ} {c : Code} (h : IsCondTimeModel b m n c)
    (x : BitVec m) (y : BitVec n) : condModelProb b m n c x y ≤ 1 := by
  rw [← h.2.1 x]
  exact Finset.single_le_sum (fun y' _ => condModelProb_nonneg b m n c x y') (Finset.mem_univ y)

/-- Admissible conditional `b`-time models for a joint distribution `XY` on `BitVec m × BitVec n`. -/
def AdmissibleCondModel (b : TimeBudget) {m n : ℕ} (XY : Dist (BitVec m × BitVec n))
    (c : Code) : Prop :=
  IsCondTimeModel b m n c ∧ ∀ xy : BitVec m × BitVec n,
    0 < XY.pmf xy → 0 < condModelProb b m n c xy.1 xy.2

/-- Conditional cross-entropy `E_{(x, y) ~ XY}[-log₂ P(y | x)]`. -/
noncomputable def condCrossEntropy {m n : ℕ} (XY : Dist (BitVec m × BitVec n))
    (P : BitVec m → BitVec n → ℝ) : ℝ :=
  ∑ xy : BitVec m × BitVec n, XY.pmf xy * (-Real.logb 2 (P xy.1 xy.2))

/-- Conditional two-part MDL objective `|P| + E_{(x, y) ~ XY}[-log₂ P(y | x)]`. -/
noncomputable def condMdlScore (b : TimeBudget) {m n : ℕ} (XY : Dist (BitVec m × BitVec n))
    (c : Code) : ℝ :=
  (codeLen c : ℝ) + condCrossEntropy XY (condModelProb b m n c)

theorem exists_condMdlMinimizer {m n : ℕ} {b : TimeBudget} (XY : Dist (BitVec m × BitVec n))
    (hne : ∃ c₀, AdmissibleCondModel b XY c₀) :
    ∃ cStar : Code, AdmissibleCondModel b XY cStar ∧
      ∀ c, AdmissibleCondModel b XY c → condMdlScore b XY cStar ≤ condMdlScore b XY c := by
  classical
  obtain ⟨c₀, hc₀⟩ := hne
  have hce_nonneg : ∀ c, AdmissibleCondModel b XY c →
      0 ≤ condCrossEntropy XY (condModelProb b m n c) := by
    intro c hc
    refine Finset.sum_nonneg fun xy _ => ?_
    rcases (XY.nonneg xy).eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact mul_nonneg hpos.le (neg_nonneg.2
        (Real.logb_nonpos (by norm_num) (hc.2 xy hpos).le (condModelProb_le_one hc.1 xy.1 xy.2)))
  set J : ℕ := Nat.floor (condMdlScore b XY c₀) + codeLen c₀
  have hJ : condMdlScore b XY c₀ ≤ J := by
    have h0 : 0 ≤ condMdlScore b XY c₀ := by
      unfold condMdlScore; linarith [hce_nonneg c₀ hc₀]
    have hfl := (Nat.lt_floor_add_one (condMdlScore b XY c₀)).le
    have h3 := three_le_codeLen c₀
    have hc3 : (1 : ℝ) ≤ codeLen c₀ := by exact_mod_cast (by omega : 1 ≤ codeLen c₀)
    push_cast [J]; linarith
  let cand : Finset Code := (codesUpto J).filter (AdmissibleCondModel b XY)
  have hc₀_mem : c₀ ∈ cand := Finset.mem_filter.2 ⟨mem_codesUpto.2 (by
    have : (codeLen c₀ : ℝ) ≤ J := by
      unfold condMdlScore at hJ; linarith [hce_nonneg c₀ hc₀]
    exact_mod_cast this), hc₀⟩
  obtain ⟨cStar, hcStar_mem, hcStar_min⟩ := cand.exists_min_image (condMdlScore b XY) ⟨c₀, hc₀_mem⟩
  refine ⟨cStar, (Finset.mem_filter.1 hcStar_mem).2, fun c hc => ?_⟩
  by_cases hle : codeLen c ≤ J
  · exact hcStar_min c (Finset.mem_filter.2 ⟨mem_codesUpto.2 hle, hc⟩)
  · have hgt : (J : ℝ) < codeLen c := by exact_mod_cast not_le.1 hle
    have hle_c : (codeLen c : ℝ) ≤ condMdlScore b XY c := by
      unfold condMdlScore; linarith [hce_nonneg c hc]
    exact ((hcStar_min c₀ hc₀_mem).trans hJ).trans (hgt.le.trans hle_c)

open Classical in
/-- Canonical conditional MDL minimizer for `XY`. -/
noncomputable def condMdlOptModel (b : TimeBudget) {m n : ℕ}
    (XY : Dist (BitVec m × BitVec n)) : Code :=
  if h : ∃ c₀, AdmissibleCondModel b XY c₀ then Classical.choose (exists_condMdlMinimizer XY h)
  else unifCode

/-- Conditional epiplexity `S_b(Y | X)` (`2601.03220`, Definition 11). -/
noncomputable def condEpiplexity (b : TimeBudget) {m n : ℕ}
    (XY : Dist (BitVec m × BitVec n)) : ℕ :=
  codeLen (condMdlOptModel b XY)

/-- Conditional time-bounded entropy `H_b(Y | X)` (`2601.03220`, Definition 11). -/
noncomputable def condTimeEntropy (b : TimeBudget) {m n : ℕ}
    (XY : Dist (BitVec m × BitVec n)) : ℝ :=
  condCrossEntropy XY (condModelProb b m n (condMdlOptModel b XY))

/-- Forward joint distribution `(X, f(X))` for `X ~ Unif(BitVec n)`. -/
noncomputable def forwardGraphDist {n : ℕ} (f : BitVec n → BitVec n) :
    Dist (BitVec n × BitVec n) :=
  (Dist.uniform n).map fun x => (x, f x)

/-- Reverse joint distribution `(f(X), X)` for `X ~ Unif(BitVec n)` (conditioning `X` on `f(X)`). -/
noncomputable def reverseGraphDist {n : ℕ} (f : BitVec n → BitVec n) :
    Dist (BitVec n × BitVec n) :=
  (Dist.uniform n).map fun x => (f x, x)

/-- **`(b, δ)`-One-Way Permutation** on `BitVec n`. -/
structure IsOWP (b : TimeBudget) (δ : ℝ) {n : ℕ} (f : BitVec n → BitVec n) where
  bijective : Function.Bijective f
  delta_pos : 0 < δ
  cFwd : Code
  fwd_model : IsCondTimeModel b n n cFwd
  fwd_exact : ∀ x : BitVec n, condModelProb b n n cFwd x (f x) = 1
  rev_nonempty : ∃ c₀, AdmissibleCondModel b (reverseGraphDist f) c₀
  hard_invert : ∀ c : Code, IsCondTimeModel b n n c →
    (Dist.uniform n).expect (fun x => condModelProb b n n c (f x) x) ≤ δ

/-- Jensen lower bound for negative binary logarithm: `log₂ (1 / E[ϕ]) ≤ E[-log₂ ϕ]` for any
strictly positive `ϕ` under a distribution `X`. -/
theorem logb_inv_expect_le_expect_neg_logb {α : Type*} [Fintype α] (X : Dist α) {ϕ : α → ℝ}
    (hϕ : ∀ x, 0 < ϕ x) :
    Real.logb 2 (1 / X.expect ϕ) ≤ X.expect (fun x => -Real.logb 2 (ϕ x)) := by
  have hμ_pos : 0 < X.expect ϕ := by
    unfold Dist.expect
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, 0 < X.pmf x₀ := by
      by_contra hcon; push Not at hcon
      have := Finset.sum_nonpos (s := (univ : Finset α)) fun x _ => hcon x
      linarith [X.sum_eq_one]
    exact Finset.sum_pos' (fun x _ => mul_nonneg (X.nonneg x) (hϕ x).le)
      ⟨x₀, Finset.mem_univ _, mul_pos hx₀ (hϕ x₀)⟩
  set μ := X.expect ϕ
  have hpt : ∀ x : α, X.pmf x * (Real.log (ϕ x) - Real.log μ) ≤ X.pmf x * (ϕ x / μ - 1) := by
    intro x
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hϕ x) hμ_pos)
    rw [Real.log_div (hϕ x).ne' hμ_pos.ne'] at hlog
    exact mul_le_mul_of_nonneg_left hlog (X.nonneg x)
  have hsum := Finset.sum_le_sum (s := (univ : Finset α)) fun x _ => hpt x
  have hrhs : ∑ x : α, X.pmf x * (ϕ x / μ - 1) = 0 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, div_eq_mul_inv, ← mul_assoc,
      ← Finset.sum_mul, X.sum_eq_one]
    change μ * μ⁻¹ - 1 = 0
    rw [mul_inv_cancel₀ hμ_pos.ne', sub_self]
  rw [hrhs] at hsum
  have hlhs : ∑ x : α, X.pmf x * (Real.log (ϕ x) - Real.log μ) =
      (∑ x : α, X.pmf x * Real.log (ϕ x)) - Real.log μ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, X.sum_eq_one, one_mul]
  rw [hlhs] at hsum
  have hneg_log : -Real.log μ ≤ ∑ x : α, X.pmf x * (-Real.log (ϕ x)) := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]; linarith
  have hdiv := div_le_div_of_nonneg_right hneg_log (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  rw [Real.logb, one_div, Real.log_inv]
  refine hdiv.trans_eq ?_
  unfold Dist.expect
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Real.logb]; ring

/-- **`2601.03220`, Theorem 25 (One-Way Permutations Break Time-Bounded Symmetry of Information)**:
for a `(b, δ)`-one-way permutation `f : BitVec n → BitVec n` (`X = U_n`, `Y = f(X)`), whenever
`log₂(1 / δ) > unifModelConst + codeLen f.cFwd + Δ`,
`H_b(X | Y) + H_b(Y) > H_b(Y | X) + H_b(X) + Δ`. -/
theorem owp_breaks_symmetry_of_information {n : ℕ} {b : TimeBudget} {δ Δ : ℝ}
    {f : BitVec n → BitVec n} (hb : unifBudget n ≤ b) (howp : IsOWP b δ f)
    (hgap : unifModelConst + codeLen howp.cFwd + Δ < Real.logb 2 (1 / δ)) :
    condTimeEntropy b (forwardGraphDist f) + timeEntropy b (Dist.uniform n) + Δ <
      condTimeEntropy b (reverseGraphDist f) + timeEntropy b ((Dist.uniform n).map f) := by
  have hY_eq : (Dist.uniform n).map f = Dist.uniform n := Dist.map_bijective_uniform howp.bijective
  have hHY : (n : ℝ) ≤ timeEntropy b ((Dist.uniform n).map f) := by
    rw [hY_eq]; exact (timeEntropy_uniform_bounds hb).1
  have hHX : timeEntropy b (Dist.uniform n) ≤ n + unifModelConst :=
    (timeEntropy_uniform_bounds hb).2.1
  have hfwd_adm : AdmissibleCondModel b (forwardGraphDist f) howp.cFwd := by
    refine ⟨howp.fwd_model, fun xy hxy => ?_⟩
    unfold forwardGraphDist Dist.map at hxy
    have hne : (univ.filter fun x : BitVec n => (x, f x) = xy).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hxy
    obtain ⟨x, hx⟩ := hne
    obtain rfl : (x, f x) = xy := (Finset.mem_filter.1 hx).2
    rw [howp.fwd_exact x]
    exact zero_lt_one
  have hHY_given_X : condTimeEntropy b (forwardGraphDist f) ≤ codeLen howp.cFwd := by
    have hex : ∃ c₀, AdmissibleCondModel b (forwardGraphDist f) c₀ := ⟨howp.cFwd, hfwd_adm⟩
    have hspec := Classical.choose_spec (exists_condMdlMinimizer (forwardGraphDist f) hex)
    have hopt_eq : condMdlOptModel b (forwardGraphDist f) =
        Classical.choose (exists_condMdlMinimizer (forwardGraphDist f) hex) := by
      unfold condMdlOptModel; exact dite_eq_left hex
    have hle := hspec.2 howp.cFwd hfwd_adm
    rw [← hopt_eq] at hle
    have hloss_zero : condCrossEntropy (forwardGraphDist f)
        (condModelProb b n n howp.cFwd) = 0 := by
      unfold condCrossEntropy
      change (forwardGraphDist f).expect
        (fun xy => -Real.logb 2 (condModelProb b n n howp.cFwd xy.1 xy.2)) = 0
      rw [forwardGraphDist, Dist.expect_map]
      unfold Dist.expect
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [Function.comp_apply, howp.fwd_exact x]
    unfold condMdlScore at hle
    rw [hloss_zero, add_zero] at hle
    have hpos_len : (0 : ℝ) ≤ codeLen (condMdlOptModel b (forwardGraphDist f)) :=
      Nat.cast_nonneg _
    unfold condTimeEntropy
    linarith
  have hspec_rev := Classical.choose_spec
    (exists_condMdlMinimizer (reverseGraphDist f) howp.rev_nonempty)
  have hopt_rev_eq : condMdlOptModel b (reverseGraphDist f) =
      Classical.choose (exists_condMdlMinimizer (reverseGraphDist f) howp.rev_nonempty) := by
    unfold condMdlOptModel; exact dite_eq_left howp.rev_nonempty
  set cRev := condMdlOptModel b (reverseGraphDist f)
  have hcRev_adm : AdmissibleCondModel b (reverseGraphDist f) cRev := by
    rw [show cRev = Classical.choose (exists_condMdlMinimizer (reverseGraphDist f) howp.rev_nonempty)
      from hopt_rev_eq]
    exact hspec_rev.1
  have hϕ_pos : ∀ x : BitVec n, 0 < condModelProb b n n cRev (f x) x := by
    intro x
    refine hcRev_adm.2 (f x, x) ?_
    unfold reverseGraphDist Dist.map
    dsimp only
    have hmem : x ∈ univ.filter (fun x' : BitVec n => (f x', x') = (f x, x)) := by simp
    refine Finset.sum_pos' (fun x' _ => (Dist.uniform n).nonneg x') ⟨x, hmem, ?_⟩
    unfold Dist.uniform; positivity
  have hexp_rev : condTimeEntropy b (reverseGraphDist f) =
      (Dist.uniform n).expect (fun x => -Real.logb 2 (condModelProb b n n cRev (f x) x)) := by
    unfold condTimeEntropy condCrossEntropy
    change (reverseGraphDist f).expect
      (fun xy => -Real.logb 2 (condModelProb b n n cRev xy.1 xy.2)) = _
    rw [reverseGraphDist, Dist.expect_map]
    rfl
  have hjensen := logb_inv_expect_le_expect_neg_logb (Dist.uniform n) hϕ_pos
  have hinv_le : (Dist.uniform n).expect (fun x => condModelProb b n n cRev (f x) x) ≤ δ :=
    howp.hard_invert cRev hcRev_adm.1
  have hμ_pos : 0 < (Dist.uniform n).expect (fun x => condModelProb b n n cRev (f x) x) := by
    unfold Dist.expect Dist.uniform
    dsimp only
    exact Finset.sum_pos (fun x _ => mul_pos (by positivity) (hϕ_pos x)) Finset.univ_nonempty
  have hlog_ge : Real.logb 2 (1 / δ) ≤
      Real.logb 2 (1 / (Dist.uniform n).expect (fun x => condModelProb b n n cRev (f x) x)) := by
    refine Real.logb_le_logb_of_le (by norm_num) (one_div_pos.2 howp.delta_pos) ?_
    exact one_div_le_one_div_of_le hμ_pos hinv_le
  have hHX_given_Y : Real.logb 2 (1 / δ) ≤ condTimeEntropy b (reverseGraphDist f) := by
    rw [hexp_rev]; exact hlog_ge.trans hjensen
  linarith

/-- **`2601.03220`, Corollary 26 (One-Way Permutations Force Violations of Bayes' Rule)**. -/
theorem owp_violates_bayes {n : ℕ} {b : TimeBudget} {δ ε : ℝ} {f : BitVec n → BitVec n}
    (howp : IsOWP b δ f)
    {P₁ P₂ : BitVec n → ℝ} {P₂₁ : BitVec n → BitVec n → ℝ} {cRev : Code}
    (hP₁_pos : ∀ x, 0 < P₁ x)
    (hP₂_nonneg : ∀ y, 0 ≤ P₂ y) (hP₂_sum : ∑ y, P₂ y = 1) (hP₂_pos : ∀ y, 0 < P₂ y)
    (hP₂₁_pos : ∀ x, 0 < P₂₁ x (f x))
    (hcRev : IsCondTimeModel b n n cRev)
    (hcRev_pos : ∀ x, 0 < condModelProb b n n cRev (f x) x)
    (hfwd₁ : crossEntropy (Dist.uniform n) P₁ ≤ n + ε)
    (hfwd₂ : (Dist.uniform n).expect (fun x => -Real.logb 2 (P₂₁ x (f x))) ≤ ε) :
    ∃ x : BitVec n,
      δ⁻¹ * (2 : ℝ) ^ (-(2 * ε)) * (P₂ (f x) * condModelProb b n n cRev (f x) x) ≤
        P₁ x * P₂₁ x (f x) := by
  have hP₂_ce : (n : ℝ) ≤ (Dist.uniform n).expect (fun x => -Real.logb 2 (P₂ (f x))) := by
    have heq : (Dist.uniform n).expect (fun x => -Real.logb 2 (P₂ (f x))) =
        crossEntropy ((Dist.uniform n).map f) P₂ := by
      unfold crossEntropy
      change _ = ((Dist.uniform n).map f).expect (fun y => -Real.logb 2 (P₂ y))
      rw [Dist.expect_map]; rfl
    rw [heq, Dist.map_bijective_uniform howp.bijective]
    have := shannonEntropy_le_crossEntropy (Dist.uniform n) hP₂_nonneg hP₂_sum.le
      (fun y _ => hP₂_pos y)
    rwa [shannonEntropy_uniform] at this
  have hjensen := logb_inv_expect_le_expect_neg_logb (Dist.uniform n) hcRev_pos
  have hinv := howp.hard_invert cRev hcRev
  have hμ_pos : 0 < (Dist.uniform n).expect (fun x => condModelProb b n n cRev (f x) x) := by
    unfold Dist.expect Dist.uniform; dsimp only
    exact Finset.sum_pos (fun x _ => mul_pos (by positivity) (hcRev_pos x)) Finset.univ_nonempty
  have hrev_ce : Real.logb 2 (1 / δ) ≤
      (Dist.uniform n).expect (fun x => -Real.logb 2 (condModelProb b n n cRev (f x) x)) := by
    refine le_trans ?_ hjensen
    exact Real.logb_le_logb_of_le (by norm_num) (one_div_pos.2 howp.delta_pos)
      (one_div_le_one_div_of_le hμ_pos hinv)
  let ratio : BitVec n → ℝ := fun x =>
    (P₁ x * P₂₁ x (f x)) / (P₂ (f x) * condModelProb b n n cRev (f x) x)
  have hratio_pos : ∀ x, 0 < ratio x := fun x =>
    div_pos (mul_pos (hP₁_pos x) (hP₂₁_pos x)) (mul_pos (hP₂_pos (f x)) (hcRev_pos x))
  have hexp_ratio :
      Real.logb 2 (1 / δ) - 2 * ε ≤ (Dist.uniform n).expect (fun x => Real.logb 2 (ratio x)) := by
    have hpt : ∀ x : BitVec n,
        Real.logb 2 (ratio x) =
          (-Real.logb 2 (P₂ (f x))) + (-Real.logb 2 (condModelProb b n n cRev (f x) x)) -
            (-Real.logb 2 (P₁ x)) - (-Real.logb 2 (P₂₁ x (f x))) := by
      intro x
      dsimp [ratio]
      have hnum : 0 < P₁ x * P₂₁ x (f x) := mul_pos (hP₁_pos x) (hP₂₁_pos x)
      have hden : 0 < P₂ (f x) * condModelProb b n n cRev (f x) x :=
        mul_pos (hP₂_pos (f x)) (hcRev_pos x)
      simp only [Real.logb, Real.log_div hnum.ne' hden.ne',
        Real.log_mul (hP₁_pos x).ne' (hP₂₁_pos x).ne',
        Real.log_mul (hP₂_pos (f x)).ne' (hcRev_pos x).ne']
      ring
    unfold Dist.expect at hP₂_ce hrev_ce hfwd₂ ⊢
    unfold crossEntropy at hfwd₁
    have hlin : (∑ x : BitVec n, (Dist.uniform n).pmf x * Real.logb 2 (ratio x)) =
        (∑ x, (Dist.uniform n).pmf x * (-Real.logb 2 (P₂ (f x)))) +
          (∑ x, (Dist.uniform n).pmf x * (-Real.logb 2 (condModelProb b n n cRev (f x) x))) -
          (∑ x, (Dist.uniform n).pmf x * (-Real.logb 2 (P₁ x))) -
          (∑ x, (Dist.uniform n).pmf x * (-Real.logb 2 (P₂₁ x (f x)))) := by
      simp_rw [hpt, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  obtain ⟨x, hx⟩ : ∃ x : BitVec n, Real.logb 2 (1 / δ) - 2 * ε ≤ Real.logb 2 (ratio x) := by
    by_contra hcon
    push Not at hcon
    have hlt : (Dist.uniform n).expect (fun x => Real.logb 2 (ratio x)) <
        Real.logb 2 (1 / δ) - 2 * ε := by
      unfold Dist.expect
      calc ∑ x : BitVec n, (Dist.uniform n).pmf x * Real.logb 2 (ratio x)
          < ∑ x : BitVec n, (Dist.uniform n).pmf x * (Real.logb 2 (1 / δ) - 2 * ε) := by
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => ?_
            refine mul_lt_mul_of_pos_left (hcon x) ?_
            unfold Dist.uniform; positivity
        _ = Real.logb 2 (1 / δ) - 2 * ε := by
            rw [← Finset.sum_mul, (Dist.uniform n).sum_eq_one, one_mul]
    linarith
  refine ⟨x, ?_⟩
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hx
  rw [Real.rpow_logb (by norm_num) (by norm_num) (hratio_pos x),
    sub_eq_add_neg, Real.rpow_add (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.2 howp.delta_pos), one_div] at hpow
  have hden_pos : 0 < P₂ (f x) * condModelProb b n n cRev (f x) x :=
    mul_pos (hP₂_pos (f x)) (hcRev_pos x)
  exact (le_div_iff₀ hden_pos).1 hpow

/-! ### 8. Koppel Sophistication and `2601.03220` Lemma 29 Collapse -/

section Sophistication

variable {α : Type} [Primcodable α]

/-- A `Nat.Partrec.Code` `p` is a *total model* over `α` if on every binary data string `d`, `p`
halts and outputs a valid `encode y`. -/
def IsTotalModelCode (α : Type) [Primcodable α] (p : Code) : Prop :=
  ∀ d : List Bool, ∃ y : α, encode y ∈ Code.eval p (encode d)

/-- Unbounded **Koppel sophistication (`2601.03220`, Definition 27)** at significance `c`. -/
noncomputable def soph (V : PrefixMachine α) (c : ℕ) (x : α) : ℕ∞ :=
  sInf ((fun p : Code => (codeLen p : ℕ∞)) ''
    { p : Code | IsTotalModelCode α p ∧
      ∃ d : List Bool, encode x ∈ Code.eval p (encode d) ∧
        (codeLen p + d.length : ℕ∞) ≤ V.KP x + c })

/-- Partial (non-total) two-part model complexity: dropping `IsTotalModelCode` from `soph`. -/
noncomputable def partialSoph (V : PrefixMachine α) (c : ℕ) (x : α) : ℕ∞ :=
  sInf ((fun p : Code => (codeLen p : ℕ∞)) ''
    { p : Code | ∃ d : List Bool, encode x ∈ Code.eval p (encode d) ∧
      (codeLen p + d.length : ℕ∞) ≤ V.KP x + c })

/-- `t`-bounded prefix complexity `K^t(x)` on `V` via `Nat.Partrec.Code.evaln`. -/
noncomputable def ktStep (V : PrefixMachine α) (t : ℕ) (x : α) : ℕ∞ :=
  sInf ((fun q : List Bool => (q.length : ℕ∞)) ''
    {q | Code.evaln t V.code (encode q) = some (encode x)})

theorem KP_le_ktStep (V : PrefixMachine α) (t : ℕ) (x : α) : V.KP x ≤ ktStep V t x := by
  refine le_sInf ?_
  rintro _ ⟨q, hq, rfl⟩
  have hmem : encode x ∈ Code.eval V.code (encode q) := Code.evaln_sound hq
  rw [V.eval_code, Part.mem_map_iff] at hmem
  obtain ⟨y, hy, heq⟩ := hmem
  obtain rfl := encode_injective heq
  exact V.KP_le hy

/-- **Naive time-bounded sophistication (`2601.03220`, Definition 28)**: replacing `K(x)` by
`ktStep V t x` (`K^t(x)`). -/
noncomputable def timeSoph (V : PrefixMachine α) (t c : ℕ) (x : α) : ℕ∞ :=
  sInf ((fun p : Code => (codeLen p : ℕ∞)) ''
    { p : Code | IsTotalModelCode α p ∧
      ∃ d : List Bool, encode x ∈ Code.eval p (encode d) ∧
        (codeLen p + d.length : ℕ∞) ≤ ktStep V t x + c })

/-- **`2601.03220`, Lemma 29 (`timeSoph_le_const`)**: naive time-bounded sophistication collapses
to `O(1)`! For every prefix machine `V`, inhabited alphabet `α`, and fuel bound `t`, there is a
constant `C_t` (the code length of a single total `t`-clocked universal interpreter plus `1`) such
that for every `c ≥ C_t` and every `x : α`, `timeSoph V t c x ≤ C_t`. -/
theorem timeSoph_le_const [Inhabited α] (V : PrefixMachine α) (t : ℕ) :
    ∃ C_t : ℕ, ∀ c ≥ C_t, ∀ x : α, timeSoph V t c x ≤ C_t := by
  let f_tl : List Bool → α := fun d =>
    bif (d.head?.getD false) then
      ((Code.evaln t V.code (encode d.tail)).bind decode).getD default
    else
      (decode (α := α) (natOfBits d.tail)).getD default
  have hcomp_f : Computable f_tl := by
    computable_tac [primrec_natOfBits]
  have hpart : Nat.Partrec fun n : ℕ =>
      Part.some (encode (f_tl ((decode (α := List Bool) n).getD []))) :=
    Partrec.nat_iff.1
      (Computable.encode.comp
        (hcomp_f.comp (Computable.option_getD Computable.decode (Computable.const [])))).partrec
  obtain ⟨p_tl, hp_tl⟩ := Code.exists_code.1 hpart
  have heval_tl : ∀ d : List Bool, Code.eval p_tl (encode d) = Part.some (encode (f_tl d)) := by
    intro d
    have := congrFun hp_tl (encode d)
    simpa [encodek] using this
  have htot : IsTotalModelCode α p_tl := fun d => ⟨f_tl d, by rw [heval_tl]; exact Part.mem_some _⟩
  refine ⟨codeLen p_tl + 1, fun c hc x => ?_⟩
  have hstep : (codeLen p_tl : ℕ∞) ≤ (codeLen p_tl + 1 : ℕ) :=
    Nat.cast_le.2 (Nat.le_succ (codeLen p_tl))
  refine le_trans (sInf_le ?_) hstep
  by_cases hkt : ktStep V t x = ⊤
  · refine ⟨p_tl, ⟨htot, false :: (encode x).bits, ?_, by simp [hkt]⟩, rfl⟩
    rw [heval_tl]
    simp [f_tl, natOfBits_bits, encodek]
  · have hne : ((fun q : List Bool => (q.length : ℕ∞)) ''
        {q | Code.evaln t V.code (encode q) = some (encode x)}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hkt (by rw [ktStep, hempty, _root_.sInf_empty])
    obtain ⟨qStar, hqStar_ev, hqStar_len⟩ := csInf_mem hne
    have hqStar_ev' : Code.evaln t V.code (encode qStar) = some (encode x) := hqStar_ev
    have hqStar_len' : (qStar.length : ℕ∞) = ktStep V t x := hqStar_len
    refine ⟨p_tl, ⟨htot, true :: qStar, ?_, ?_⟩, rfl⟩
    · rw [heval_tl]
      simp [f_tl, hqStar_ev', encodek]
    · rw [List.length_cons]
      lift ktStep V t x to ℕ using hkt with K hK
      have hK_eq : qStar.length = K := by exact_mod_cast hqStar_len'
      rw [hK_eq]
      exact_mod_cast (by omega : codeLen p_tl + (K + 1) ≤ K + c)

/-- **Sharpness 1 (Why totality is crucial in unbounded `soph`, `2601.03220` §A.6)**: if totality
is dropped (`partialSoph`), on any optimal prefix machine `V`, `V.code` itself acts as an
`O(1)`-size non-total universal model for every `x : α`. -/
theorem partialSoph_le_const {V : PrefixMachine α} (hV : V.Optimal) :
    ∀ c ≥ codeLen V.code, ∀ x : α, partialSoph V c x ≤ codeLen V.code := by
  intro c hc x
  refine sInf_le ⟨V.code, ?_, rfl⟩
  obtain ⟨q, hq, hql⟩ := V.exists_eq_KP (hV.KP_lt_top x).ne
  refine ⟨q, ?_, ?_⟩
  · rw [V.eval_code]
    exact Part.mem_map _ hq
  · rw [← hql]
    have hc' : (codeLen V.code : ℕ∞) ≤ c := by exact_mod_cast hc
    calc (codeLen V.code + q.length : ℕ∞)
        = (q.length : ℕ∞) + codeLen V.code := add_comm _ _
      _ ≤ (q.length : ℕ∞) + c := by gcongr

/-- **Sharpness 2 (Why `c ≥ |p_tl|` in `2601.03220` Lemma 29's proof cannot be dropped at `c = 0`)**:
on `PrefixMachine.pure a` (`K^t(a) = 0`), since every `Nat.Partrec.Code` has `codeLen p ≥ 3 > 0`,
no `(p, d)` satisfies `|p| + |d| ≤ K^t(a) + 0`, so `timeSoph (pure a) t 0 a = ⊤`. -/
theorem timeSoph_zero_eq_top (a : α) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, timeSoph (PrefixMachine.pure a) t 0 a = ⊤ := by
  have hmem : encode a ∈ Code.eval (PrefixMachine.pure a).code (encode ([] : List Bool)) := by
    rw [(PrefixMachine.pure a).eval_code]
    exact Part.mem_map _ (by simp [PrefixMachine.pure])
  obtain ⟨t₀, ht₀⟩ := Code.evaln_complete.1 hmem
  refine ⟨t₀, fun t ht => ?_⟩
  have hkt0 : ktStep (PrefixMachine.pure a) t a = 0 := by
    refine le_antisymm ?_ bot_le
    exact csInf_le' ⟨[], Code.evaln_mono ht ht₀, rfl⟩
  rw [timeSoph, hkt0]
  have hempty : { p : Code | IsTotalModelCode α p ∧
      ∃ d : List Bool, encode a ∈ Code.eval p (encode d) ∧
        (codeLen p + d.length : ℕ∞) ≤ (0 : ℕ∞) + (0 : ℕ) } = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, zero_add, Nat.cast_zero, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, d, -, hle⟩
    have h3 := three_le_codeLen p
    have h0 : codeLen p + d.length ≤ 0 := by exact_mod_cast hle
    omega
  rw [hempty, Set.image_empty, _root_.sInf_empty]

end Sophistication

/-! ### 9. Bennett Logical Depth and the Slow-Growth Laws -/

section LogicalDepth

theorem computable_treeCode : Computable treeCode := by
  have h := Code.computable_recOn (α := Code) (σ := List Bool) Computable.id
    (Computable.const [false, false, false])
    (Computable.const [false, false, true])
    (Computable.const [false, true, false])
    (Computable.const [false, true, true])
    ((Computable.list_append.comp
      (Computable.list_append.comp (Computable.const [true, false, false])
        (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))).to₂)
    ((Computable.list_append.comp
      (Computable.list_append.comp (Computable.const [true, false, true])
        (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))).to₂)
    ((Computable.list_append.comp
      (Computable.list_append.comp (Computable.const [true, true, false])
        (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))).to₂)
    ((Computable.list_append.comp (Computable.const [true, true, true])
      (Computable.snd.comp Computable.snd)).to₂)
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

/-- Stage `k = ⟨idx, fuel⟩` of the Polish-code prefix machine on `q : List Bool`. -/
def treeMachineStage (α : Type) [Primcodable α] (q : List Bool) (k : ℕ) : Option α :=
  let c := ofNat Code k.unpair.1
  bif decide (treeCode c = q) then
    (Code.evaln k.unpair.2 c 0).bind (decode₂ α)
  else none

theorem treeMachineStage_unique {α : Type} [Primcodable α] {q : List Bool} {k₁ k₂ : ℕ} {x₁ x₂ : α}
    (h₁ : treeMachineStage α q k₁ = some x₁) (h₂ : treeMachineStage α q k₂ = some x₂) :
    x₁ = x₂ := by
  unfold treeMachineStage at h₁ h₂
  by_cases hc₁ : treeCode (ofNat Code k₁.unpair.1) = q <;>
    by_cases hc₂ : treeCode (ofNat Code k₂.unpair.1) = q
  · simp only [hc₁, hc₂, decide_true, Bool.cond_true, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨v₁, hv₁, hx₁⟩ := h₁
    obtain ⟨v₂, hv₂, hx₂⟩ := h₂
    have hsame : ofNat Code k₁.unpair.1 = ofNat Code k₂.unpair.1 :=
      treeCode_injective (hc₁.trans hc₂.symm)
    rw [hsame] at hv₁
    obtain rfl := Part.mem_unique (Code.evaln_sound hv₁) (Code.evaln_sound hv₂)
    exact Option.some_injective _ (hx₁.symm.trans hx₂)
  · simp [hc₂] at h₂
  · simp [hc₁] at h₁
  · simp [hc₁] at h₁

theorem computable₂_treeMachineStage (α : Type) [Primcodable α] :
    Computable₂ (treeMachineStage α) := by
  computable_tac [computable_treeCode]

/-- `PrefixMachine α` of Polish-encoded `Nat.Partrec.Code` programs executed on input `0`. -/
def treePrefixMachine (α : Type) [Primcodable α] : PrefixMachine α where
  run q := Nat.rfindOpt (treeMachineStage α q)
  prefixFree := by
    refine isPrefixFree_range_treeCode.anti ?_
    intro q hq
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 hq
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hx
    unfold treeMachineStage at hk
    by_cases hc : treeCode (ofNat Code k.unpair.1) = q
    · exact ⟨ofNat Code k.unpair.1, hc⟩
    · simp [hc] at hk
  comp := Partrec.rfindOpt (computable₂_treeMachineStage α)

theorem mem_treePrefixMachine_iff {α : Type} [Primcodable α] {q : List Bool} {x : α} :
    x ∈ (treePrefixMachine α).run q ↔
      ∃ c : Code, treeCode c = q ∧ encode x ∈ Code.eval c 0 := by
  change x ∈ Nat.rfindOpt (treeMachineStage α q) ↔ _
  rw [SOA.Solomonoff.mem_rfindOpt_of_unique (fun h₁ h₂ => treeMachineStage_unique h₁ h₂)]
  constructor
  · rintro ⟨k, hk⟩
    unfold treeMachineStage at hk
    by_cases hc : treeCode (ofNat Code k.unpair.1) = q
    · simp only [hc, decide_true, Bool.cond_true, Option.bind_eq_some_iff] at hk
      obtain ⟨v, hv, hdec⟩ := hk
      rw [mem_decode₂.1 hdec]
      exact ⟨ofNat Code k.unpair.1, hc, Code.evaln_sound hv⟩
    · simp [hc] at hk
  · rintro ⟨c, rfl, hev⟩
    obtain ⟨s, hs⟩ := Code.evaln_complete.1 hev
    have hs' : Code.evaln s c 0 = some (encode x) := hs
    refine ⟨Nat.pair (encode c) s, ?_⟩
    unfold treeMachineStage
    simp [ofNat_encode, hs']

theorem KP_treePrefixMachine_le {α : Type} [Primcodable α] {c : Code} {x : α}
    (h : encode x ∈ Code.eval c 0) :
    (treePrefixMachine α).KP x ≤ codeLen c :=
  (treePrefixMachine α).KP_le (mem_treePrefixMachine_iff.2 ⟨c, rfl, h⟩)

/-- **Bennett Logical Depth (`logicalDepth`)** on `Nat.Partrec.Code.evaln` at significance `s`:
the minimum `evaln` fuel required by any Polish-encoded code `p` of length `≤ KP(x) + s` to
output `encode x` on input `0`. -/
noncomputable def logicalDepth {α : Type} [Primcodable α] (s : ℕ) (x : α) : ℕ∞ :=
  sInf ((fun fuel : ℕ => (fuel : ℕ∞)) ''
    { fuel : ℕ | ∃ p : Code,
      Code.evaln fuel p 0 = some (encode x) ∧
        (codeLen p : ℕ∞) ≤ (treePrefixMachine α).KP x + s })

theorem logicalDepth_anti {α : Type} [Primcodable α] {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (x : α) :
    logicalDepth s₂ x ≤ logicalDepth s₁ x := by
  refine sInf_le_sInf ?_
  rintro _ ⟨fuel, ⟨p, hp, hlen⟩, rfl⟩
  have hs' : (s₁ : ℕ∞) ≤ s₂ := by exact_mod_cast hs
  exact ⟨fuel, ⟨p, hp, hlen.trans (by gcongr)⟩, rfl⟩

theorem logicalDepth_lt_top {α : Type} [Primcodable α] (s : ℕ) (x : α) :
    logicalDepth s x < ⊤ := by
  have hKP_ne : (treePrefixMachine α).KP x ≠ ⊤ := by
    have hconst : encode x ∈ Code.eval (Code.const (encode x)) 0 := by simp [Code.eval_const]
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (KP_treePrefixMachine_le hconst)
  obtain ⟨q, hq, hql⟩ := (treePrefixMachine α).exists_eq_KP hKP_ne
  obtain ⟨p, rfl, hev⟩ := mem_treePrefixMachine_iff.1 hq
  obtain ⟨fuel, hfuel⟩ := Code.evaln_complete.1 hev
  refine lt_of_le_of_lt (sInf_le ⟨fuel, ⟨p, hfuel, ?_⟩, rfl⟩) (ENat.natCast_lt_top fuel)
  rw [← hql, codeLen]
  exact le_self_add

/-- **Bennett's Deterministic Slow-Growth Law (`logicalDepth_map_le`)**:
if `c_f` deterministically maps `x` to `y` within `Code.evaln` fuel `t_f` and `KP(x) ≤ KP(y) + d`
(for example `d = 0` when `KP(x) ≤ KP(y)`, or `d = codeLen c_inv + 3` whenever `f` has any
computable left-inverse `c_inv`), then
`logicalDepth (s + d + codeLen c_f + 3) y ≤ max (logicalDepth s x) t_f`. -/
theorem logicalDepth_map_le {α β : Type} [Primcodable α] [Primcodable β]
    {x : α} {y : β} {c_f : Code} {t_f s d : ℕ}
    (hf : Code.evaln t_f c_f (encode x) = some (encode y))
    (hKP : (treePrefixMachine α).KP x ≤ (treePrefixMachine β).KP y + d) :
    logicalDepth (s + d + codeLen c_f + 3) y ≤ max (logicalDepth s x) (t_f : ℕ∞) := by
  have hlt := logicalDepth_lt_top s x
  let Sx : Set ℕ∞ := (fun fuel : ℕ => (fuel : ℕ∞)) ''
    { fuel : ℕ | ∃ p : Code,
      Code.evaln fuel p 0 = some (encode x) ∧
        (codeLen p : ℕ∞) ≤ (treePrefixMachine α).KP x + s }
  have hne_set : Sx.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hlt.ne (by change sInf Sx = ⊤; rw [hempty, _root_.sInf_empty])
  lift logicalDepth s x to ℕ using hlt.ne with tx htx
  have hmem_tx : (tx : ℕ∞) ∈ Sx := by
    rw [htx]; exact csInf_mem hne_set
  obtain ⟨fuel_x, ⟨q, hq_ev, hq_len⟩, hfuel_eq⟩ := hmem_tx
  dsimp only at hfuel_eq
  have hfuel_tx : fuel_x = tx := by exact_mod_cast hfuel_eq
  subst fuel_x
  have hcomp_ev : Code.evaln (max tx t_f) (Code.comp c_f q) 0 = some (encode y) :=
    evaln_comp_of_mem hq_ev hf
  have hcomp_len : (codeLen (Code.comp c_f q) : ℕ∞) ≤
      (treePrefixMachine β).KP y + (s + d + codeLen c_f + 3 : ℕ) := by
    rw [codeLen_comp]
    calc ((3 + codeLen c_f + codeLen q : ℕ) : ℕ∞)
        = (codeLen q : ℕ∞) + (codeLen c_f + 3 : ℕ) := by push_cast; ring
      _ ≤ ((treePrefixMachine α).KP x + s) + (codeLen c_f + 3 : ℕ) := by gcongr
      _ ≤ (((treePrefixMachine β).KP y + d) + s) + (codeLen c_f + 3 : ℕ) := by gcongr
      _ = (treePrefixMachine β).KP y + (s + d + codeLen c_f + 3 : ℕ) := by
          push_cast; ac_rfl
  have hle : logicalDepth (s + d + codeLen c_f + 3) y ≤ ((max tx t_f : ℕ) : ℕ∞) :=
    sInf_le ⟨max tx t_f, ⟨Code.comp c_f q, hcomp_ev, hcomp_len⟩, rfl⟩
  rcases le_total tx t_f with h_ord | h_ord
  · rw [max_eq_right h_ord] at hle; exact hle.trans (le_max_right _ _)
  · rw [max_eq_left h_ord] at hle; exact hle.trans (le_max_left _ _)

/-- **Slow-Growth Contrapositive (`logicalDepth_slow_growth`)**: fast deterministic computation
cannot create large logical depth in one step — if `y` has depth `> T` at significance
`s + d + codeLen c_f + 3`, then either `x` already had depth `> T` at significance `s` or `t_f > T`. -/
theorem logicalDepth_slow_growth {α β : Type} [Primcodable α] [Primcodable β]
    {x : α} {y : β} {c_f : Code} {t_f s d T : ℕ}
    (hf : Code.evaln t_f c_f (encode x) = some (encode y))
    (hKP : (treePrefixMachine α).KP x ≤ (treePrefixMachine β).KP y + d)
    (hdeep : (T : ℕ∞) < logicalDepth (s + d + codeLen c_f + 3) y) :
    (T : ℕ∞) < logicalDepth s x ∨ T < t_f := by
  have hle := (hdeep.trans_le (logicalDepth_map_le hf hKP))
  rw [lt_max_iff] at hle
  rcases hle with h1 | h2
  · exact .inl h1
  · exact .inr (by exact_mod_cast h2)

/-- Self-delimiting bitstring encoding `0^{|bits(|w|)|} 1 ++ bits(|w|) ++ w`, of exact length
`w.length + 2 * w.length.size + 1`. -/
def selfDelimBits (w : List Bool) : List Bool :=
  hdr w.length.bits.length ++ (w.length.bits ++ w)

theorem length_selfDelimBits (w : List Bool) :
    (selfDelimBits w).length = w.length + 2 * w.length.size + 1 := by
  simp only [selfDelimBits, List.length_append, length_hdr, ← Nat.size_eq_bits_len]
  ring

theorem selfDelimBits_append_inj (w₁ w₂ r₁ r₂ : List Bool)
    (h : selfDelimBits w₁ ++ r₁ = selfDelimBits w₂ ++ r₂) : w₁ = w₂ ∧ r₁ = r₂ := by
  unfold selfDelimBits at h
  simp only [List.append_assoc] at h
  have hpre : hdr w₁.length.bits.length ++ (w₁.length.bits ++ (w₁ ++ r₁)) <+:
      hdr w₂.length.bits.length ++ (w₂.length.bits ++ (w₂ ++ r₂)) := ⟨[], by simpa using h⟩
  obtain ⟨hlen_bits, _⟩ := hdr_append_prefix hpre
  rw [hlen_bits, List.append_cancel_left_eq] at h
  have hbits_eq : w₁.length.bits = w₂.length.bits := by
    have := congrArg (List.take w₂.length.bits.length) h
    rwa [← hlen_bits, List.take_left, hlen_bits, List.take_left] at this
  have hlen_w : w₁.length = w₂.length := by
    have := congrArg natOfBits hbits_eq
    rwa [natOfBits_bits, natOfBits_bits] at this
  rw [hbits_eq, List.append_cancel_left_eq] at h
  have hw_eq : w₁ = w₂ := by
    have := congrArg (List.take w₂.length) h
    rwa [← hlen_w, List.take_left, hlen_w, List.take_left] at this
  rw [hw_eq, List.append_cancel_left_eq] at h
  exact ⟨hw_eq, h⟩

/-- Two-mode self-delimiting program `Prog := Bool × Code × List Bool`:
* `(false, c, w)`: fast seeded mode (`0 ++ treeCode c ++ selfDelimBits w`), running `Code.evaln`
  directly on `encode w`;
* `(true, c, q)`: prefix-trimmed interpreter mode (`1 ++ treeCode c ++ q`), running
  `CondPrefixMachine.Trim.stage` on `q` so that any prefix machine `V` is simulated with `O(1)`
  additive description overhead. -/
abbrev Prog := Bool × Code × List Bool

def encodeProg (p : Prog) : List Bool :=
  bif p.1 then
    true :: (treeCode p.2.1 ++ p.2.2)
  else
    false :: (treeCode p.2.1 ++ selfDelimBits p.2.2)

def progLen (p : Prog) : ℕ := (encodeProg p).length

theorem progLen_seeded (c : Code) (w : List Bool) :
    progLen (false, c, w) = codeLen c + w.length + 2 * w.length.size + 2 := by
  simp only [progLen, encodeProg, Bool.cond_false, List.length_cons, List.length_append,
    codeLen, length_selfDelimBits]
  ring

theorem progLen_trimmed (c : Code) (q : List Bool) :
    progLen (true, c, q) = codeLen c + q.length + 1 := by
  simp only [progLen, encodeProg, Bool.cond_true, List.length_cons, List.length_append, codeLen]

theorem encodeProg_injective : Function.Injective encodeProg := by
  rintro ⟨b₁, c₁, w₁⟩ ⟨b₂, c₂, w₂⟩ h
  cases b₁ <;> cases b₂ <;> simp [encodeProg] at h
  · obtain ⟨rfl, hrest⟩ := treeCode_append_inj c₁ c₂ (selfDelimBits w₁) (selfDelimBits w₂) h
    obtain ⟨rfl, -⟩ := selfDelimBits_append_inj w₁ w₂ [] [] (by simpa using hrest)
    rfl
  · obtain ⟨rfl, rfl⟩ := treeCode_append_inj c₁ c₂ w₁ w₂ h
    rfl

theorem primrec_selfDelimBits : Primrec selfDelimBits := by
  primrec_tac

theorem computable_encodeProg : Computable encodeProg := by
  computable_tac [computable_treeCode, primrec_selfDelimBits]

/-- Step-bounded evaluation of `p : Prog` at fuel `fuel` producing an output in `α`. -/
def progEvaln (α : Type) [Primcodable α] (fuel : ℕ) (p : Prog) : Option α :=
  bif p.1 then
    CondPrefixMachine.Trim.stage p.2.1 fuel () p.2.2
  else
    (Code.evaln fuel p.2.1 (encode p.2.2)).bind (decode₂ α)

theorem progEvaln_unique {α : Type} [Primcodable α] {fuel₁ fuel₂ : ℕ} {p : Prog} {x₁ x₂ : α}
    (h₁ : progEvaln α fuel₁ p = some x₁) (h₂ : progEvaln α fuel₂ p = some x₂) : x₁ = x₂ := by
  rcases p with ⟨b, c, w⟩
  cases b
  · simp only [progEvaln, Bool.cond_false, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨v₁, hv₁, hx₁⟩ := h₁
    obtain ⟨v₂, hv₂, hx₂⟩ := h₂
    obtain rfl := Part.mem_unique (Code.evaln_sound hv₁) (Code.evaln_sound hv₂)
    exact Option.some_injective _ (hx₁.symm.trans hx₂)
  · simp only [progEvaln, Bool.cond_true] at h₁ h₂
    exact CondPrefixMachine.Trim.stage_unique h₁ h₂

theorem primrec₂_progEvaln (α : Type) [Primcodable α] : Primrec₂ (progEvaln α) := by
  have hf_tup : Primrec fun fp : ℕ × Prog => (fp.2.2.1, fp.1, (), fp.2.2.2) := by primrec_tac
  have htrim : Primrec fun fp : ℕ × Prog =>
      CondPrefixMachine.Trim.stage (β := α) fp.2.2.1 fp.1 () fp.2.2.2 :=
    CondPrefixMachine.Trim.primrec_stage.comp hf_tup
  refine SOA.Solomonoff.Tactic.primrec₂_of_uncurry ?_
  unfold progEvaln
  primrec_tac [htrim]

/-- Stage `k = ⟨idx, fuel⟩` of the universal `Prog` prefix machine on raw bitstring `raw`. -/
def progMachineStage (α : Type) [Primcodable α] (raw : List Bool) (k : ℕ) : Option α :=
  (decode (α := Prog) k.unpair.1).bind fun p =>
    bif decide (encodeProg p = raw) then
      progEvaln α k.unpair.2 p
    else none

theorem progMachineStage_unique {α : Type} [Primcodable α] {raw : List Bool} {k₁ k₂ : ℕ}
    {x₁ x₂ : α} (h₁ : progMachineStage α raw k₁ = some x₁)
    (h₂ : progMachineStage α raw k₂ = some x₂) : x₁ = x₂ := by
  unfold progMachineStage at h₁ h₂
  rw [Option.bind_eq_some_iff] at h₁ h₂
  obtain ⟨p₁, -, h₁⟩ := h₁
  obtain ⟨p₂, -, h₂⟩ := h₂
  by_cases hc₁ : encodeProg p₁ = raw <;> by_cases hc₂ : encodeProg p₂ = raw
  · simp only [hc₁, decide_true, Bool.cond_true] at h₁
    simp only [hc₂, decide_true, Bool.cond_true] at h₂
    obtain rfl := encodeProg_injective (hc₁.trans hc₂.symm)
    exact progEvaln_unique h₁ h₂
  · simp [hc₂] at h₂
  · simp [hc₁] at h₁
  · simp [hc₁] at h₁

theorem computable₂_progMachineStage (α : Type) [Primcodable α] :
    Computable₂ (progMachineStage α) := by
  computable_tac [computable_encodeProg, primrec₂_progEvaln α]

/-- Canonical `SOA.Solomonoff.PrefixMachine α` backed by `Prog` (`encodeProg` / `progEvaln`). -/
def progPrefixMachine (α : Type) [Primcodable α] : PrefixMachine α where
  run raw := Nat.rfindOpt (progMachineStage α raw)
  prefixFree := by
    intro raw₁ h₁ raw₂ h₂ ⟨t, ht⟩
    obtain ⟨x₁, hx₁⟩ := Part.dom_iff_mem.1 h₁
    obtain ⟨x₂, hx₂⟩ := Part.dom_iff_mem.1 h₂
    obtain ⟨k₁, hk₁⟩ := Nat.rfindOpt_spec hx₁
    obtain ⟨k₂, hk₂⟩ := Nat.rfindOpt_spec hx₂
    unfold progMachineStage at hk₁ hk₂
    rw [Option.mem_def, Option.bind_eq_some_iff] at hk₁ hk₂
    obtain ⟨⟨b₁, c₁, w₁⟩, -, hk₁⟩ := hk₁
    obtain ⟨⟨b₂, c₂, w₂⟩, -, hk₂⟩ := hk₂
    by_cases hc₁ : encodeProg (b₁, c₁, w₁) = raw₁ <;>
      by_cases hc₂ : encodeProg (b₂, c₂, w₂) = raw₂
    · simp only [hc₁, decide_true, Bool.cond_true] at hk₁
      simp only [hc₂, decide_true, Bool.cond_true] at hk₂
      rw [← hc₁, ← hc₂] at ht
      cases b₁ <;> cases b₂ <;> simp [encodeProg, List.append_assoc] at ht
      · obtain ⟨rfl, hrest⟩ := treeCode_append_inj c₁ c₂ _ _ ht
        obtain ⟨rfl, rfl⟩ := selfDelimBits_append_inj w₁ w₂ t [] (by simpa using hrest)
        simp [← hc₁, ← hc₂, encodeProg]
      · obtain ⟨rfl, hrest⟩ := treeCode_append_inj c₁ c₂ (w₁ ++ t) w₂ ht
        simp only [progEvaln, Bool.cond_true] at hk₁ hk₂
        have hd₁ : w₁ ∈ {q | (CondPrefixMachine.Trim.run (β := α) c₁ () q).Dom} :=
          Part.dom_iff_mem.2 ⟨x₁, CondPrefixMachine.Trim.mem_run.2 ⟨k₁.unpair.2, hk₁⟩⟩
        have hd₂ : w₂ ∈ {q | (CondPrefixMachine.Trim.run (β := α) c₁ () q).Dom} :=
          Part.dom_iff_mem.2 ⟨x₂, CondPrefixMachine.Trim.mem_run.2 ⟨k₂.unpair.2, hk₂⟩⟩
        have hw_eq : w₁ = w₂ :=
          CondPrefixMachine.Trim.isPrefixFree_dom_run c₁ () w₁ hd₁ w₂ hd₂ ⟨t, hrest⟩
        subst hw_eq
        simp [← hc₁, ← hc₂, encodeProg]
    · simp [hc₂] at hk₂
    · simp [hc₁] at hk₁
    · simp [hc₁] at hk₁
  comp := Partrec.rfindOpt (computable₂_progMachineStage α)

theorem mem_progPrefixMachine_iff {α : Type} [Primcodable α] {raw : List Bool} {x : α} :
    x ∈ (progPrefixMachine α).run raw ↔
      ∃ p : Prog, encodeProg p = raw ∧ ∃ fuel, progEvaln α fuel p = some x := by
  change x ∈ Nat.rfindOpt (progMachineStage α raw) ↔ _
  rw [SOA.Solomonoff.mem_rfindOpt_of_unique (fun h₁ h₂ => progMachineStage_unique h₁ h₂)]
  constructor
  · rintro ⟨k, hk⟩
    unfold progMachineStage at hk
    rw [Option.bind_eq_some_iff] at hk
    obtain ⟨p, -, hk⟩ := hk
    by_cases hc : encodeProg p = raw
    · simp only [hc, decide_true, Bool.cond_true] at hk
      exact ⟨p, hc, k.unpair.2, hk⟩
    · simp [hc] at hk
  · rintro ⟨p, rfl, fuel, hfuel⟩
    refine ⟨Nat.pair (encode p) fuel, ?_⟩
    unfold progMachineStage
    simp [encodek, hfuel]

/-- **`progPrefixMachine α` is universal by simulation (`SimUniversal`)**: every prefix machine
`G : PrefixMachine α` is simulated verbatim under the constant prefix `true :: treeCode c_G`. -/
theorem simUniversal_progPrefixMachine (α : Type) [Primcodable α] :
    (progPrefixMachine α).SimUniversal := by
  intro G
  obtain ⟨c, hc⟩ := Partrec.exists_code_eval (G.toCond Unit).comp
  refine ⟨true :: treeCode c, fun q => Part.ext fun x => ?_⟩
  have hraw : (true :: treeCode c) ++ q = encodeProg (true, c, q) := by
    simp [encodeProg]
  rw [hraw, mem_progPrefixMachine_iff]
  constructor
  · rintro ⟨p, hp, fuel, hfuel⟩
    obtain rfl := encodeProg_injective hp
    simp only [progEvaln, Bool.cond_true] at hfuel
    exact CondPrefixMachine.Trim.mem_of_mem_run hc (CondPrefixMachine.Trim.mem_run.2 ⟨fuel, hfuel⟩)
  · intro hx
    obtain ⟨fuel, hfuel⟩ := CondPrefixMachine.Trim.mem_run.1
      (CondPrefixMachine.Trim.mem_run_of_code hc hx)
    exact ⟨(true, c, q), rfl, fuel, hfuel⟩

/-- **`progPrefixMachine α` is an optimal `SOA.Solomonoff.PrefixMachine`**. -/
theorem optimal_progPrefixMachine (α : Type) [Primcodable α] :
    (progPrefixMachine α).Optimal :=
  (simUniversal_progPrefixMachine α).optimal

/-- Prefix-free program complexity `progKP(x)` on `progPrefixMachine α`. -/
noncomputable def progKP {α : Type} [Primcodable α] (x : α) : ℕ∞ :=
  (progPrefixMachine α).KP x

/-- **`progKP` upper-bounds every `SOA.Solomonoff.PrefixMachine` up to `O(1)` (`progKP_le_KP_add`)**. -/
theorem progKP_le_KP_add {α : Type} [Primcodable α] (V : PrefixMachine α) :
    ∃ c₁ : ℕ, ∀ x : α, progKP x ≤ V.KP x + c₁ :=
  optimal_progPrefixMachine α V

/-- **Every optimal `V : SOA.Solomonoff.PrefixMachine α` upper-bounds `progKP` up to `O(1)`
(`KP_le_progKP_add`)**. -/
theorem KP_le_progKP_add {α : Type} [Primcodable α] {V : PrefixMachine α} (hV : V.Optimal) :
    ∃ c₂ : ℕ, ∀ x : α, V.KP x ≤ progKP x + c₂ :=
  hV (progPrefixMachine α)

/-- **Bidirectional `O(1)` Invariance Equivalence (`progKP_equiv_KP`)** between `progKP` in
`SOA.Bounded` and any optimal `V : SOA.Solomonoff.PrefixMachine α`. -/
theorem progKP_equiv_KP {α : Type} [Primcodable α] {V : PrefixMachine α} (hV : V.Optimal) :
    ∃ c₁ c₂ : ℕ, ∀ x : α, progKP x ≤ V.KP x + c₁ ∧ V.KP x ≤ progKP x + c₂ := by
  obtain ⟨c₁, h₁⟩ := progKP_le_KP_add V
  obtain ⟨c₂, h₂⟩ := KP_le_progKP_add hV
  exact ⟨c₁, c₂, fun x => ⟨h₁ x, h₂ x⟩⟩

theorem progKP_le_of_progEvaln {α : Type} [Primcodable α] {fuel : ℕ} {p : Prog} {x : α}
    (h : progEvaln α fuel p = some x) : progKP x ≤ progLen p :=
  (progPrefixMachine α).KP_le (mem_progPrefixMachine_iff.2 ⟨p, rfl, fuel, h⟩)

/-- Kraft counting bound for `progKP`: at most `2 ^ m` elements `y` in any finite set satisfy
`progKP y ≤ m`. -/
theorem card_le_two_pow_of_progKP_le {α : Type} [Primcodable α] [DecidableEq α]
    (S : Finset α) (m : ℕ) (hS : ∀ y ∈ S, progKP y ≤ m) :
    S.card ≤ 2 ^ m :=
  (progPrefixMachine α).card_le_two_pow_of_KP_le hS

/-- Bennett logical depth over self-delimiting programs `Prog`, anchored to the optimal prefix
complexity `progKP`. -/
noncomputable def progLogicalDepth {α : Type} [Primcodable α] (s : ℕ) (x : α) : ℕ∞ :=
  sInf ((fun fuel : ℕ => (fuel : ℕ∞)) ''
    { fuel : ℕ | ∃ p : Prog,
      progEvaln α fuel p = some x ∧ (progLen p : ℕ∞) ≤ progKP x + s })

/-- Bitlist representation of `s : BitVec k` of exact length `k`. -/
def bitVecToList {k : ℕ} (s : BitVec k) : List Bool :=
  (List.range k).map fun i => s.getLsbD i

@[simp] theorem length_bitVecToList {k : ℕ} (s : BitVec k) :
    (bitVecToList s).length = k := by
  simp [bitVecToList]

open Classical in
/-- **Bennett's Probabilistic / Seeded Slow-Growth Law (`card_deep_seeds_lt`)**:
for any injective `k`-bit seeded generator `G : BitVec k → α` computed by `c_G : Code` within
`Code.evaln` fuel `t_G` on `encode (bitVecToList s)` (with overhead
`C_G = codeLen c_G + 2 * k.size + 2`), strictly fewer than `2 ^ (k - r)` seeds out of `2 ^ k`
produce outputs of logical depth `> t_G` at significance `r + C_G` (probability `< 2^{-r}`). -/
theorem card_deep_seeds_lt {α : Type} [Primcodable α] {k : ℕ} {G : BitVec k → α}
    (hG_inj : Function.Injective G) {c_G : Code} {t_G : ℕ}
    (hG_eval : ∀ s : BitVec k, Code.evaln t_G c_G (encode (bitVecToList s)) = some (encode (G s)))
    (r : ℕ) :
    let C_G := codeLen c_G + 2 * k.size + 2
    (univ.filter fun s : BitVec k => (t_G : ℕ∞) < progLogicalDepth (r + C_G) (G s)).card <
      2 ^ (k - r) := by
  intro C_G
  set S := univ.filter fun s : BitVec k => (t_G : ℕ∞) < progLogicalDepth (r + C_G) (G s)
  have hshort : ∀ s ∈ S, progKP (G s) + ((r + C_G : ℕ) : ℕ∞) < ((k + C_G : ℕ) : ℕ∞) := by
    intro s hs
    have hdeep : (t_G : ℕ∞) < progLogicalDepth (r + C_G) (G s) := (Finset.mem_filter.1 hs).2
    by_contra hge
    push Not at hge
    let p_s : Prog := (false, c_G, bitVecToList s)
    have hp_len : progLen p_s = k + C_G := by
      rw [progLen_seeded, length_bitVecToList]
      dsimp [C_G]
      ring
    have hp_ev : progEvaln α t_G p_s = some (G s) := by
      simp [progEvaln, p_s, hG_eval s]
    have hle : progLogicalDepth (r + C_G) (G s) ≤ t_G := by
      refine sInf_le ⟨t_G, ⟨p_s, hp_ev, ?_⟩, rfl⟩
      rwa [hp_len]
    exact not_lt_of_ge hle hdeep
  rcases le_or_gt k r with hkr | hrk
  · have hempty : S = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.2 fun s hs => ?_
      have hlt := hshort s hs
      have hle : ((k + C_G : ℕ) : ℕ∞) ≤ progKP (G s) + ((r + C_G : ℕ) : ℕ∞) := by
        calc ((k + C_G : ℕ) : ℕ∞)
            ≤ ((r + C_G : ℕ) : ℕ∞) := by exact_mod_cast Nat.add_le_add_right hkr C_G
          _ ≤ progKP (G s) + ((r + C_G : ℕ) : ℕ∞) := le_add_self
      exact not_lt_of_ge hle hlt
    rw [hempty, Finset.card_empty, Nat.sub_eq_zero_of_le hkr, pow_zero]
    exact zero_lt_one
  · have hKP_le : ∀ y ∈ S.image G, progKP y ≤ (k - r - 1 : ℕ) := by
      intro y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
      have hlt := hshort s hs
      have hne_top : progKP (G s) ≠ ⊤ := by
        intro htop
        rw [htop, top_add] at hlt
        exact not_top_lt hlt
      lift progKP (G s) to ℕ using hne_top with m hm
      have hm_lt : m + (r + C_G) < k + C_G := by exact_mod_cast hlt
      exact_mod_cast (by omega : m ≤ k - r - 1)
    have hcard_img := card_le_two_pow_of_progKP_le (S.image G) (k - r - 1) hKP_le
    rw [Finset.card_image_of_injective _ hG_inj] at hcard_img
    exact hcard_img.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

end LogicalDepth

end SOA.Bounded

#print axioms SOA.Bounded.Dist.equivPMF
#print axioms SOA.Bounded.pinsker_klDiv2
#print axioms SOA.Bounded.epiplexity_add_timeEntropy_le
#print axioms SOA.Bounded.timeEntropy_uniform_bounds
#print axioms SOA.Bounded.prob_heavySet_ge_half
#print axioms SOA.Bounded.uniform_heavySet_le
#print axioms SOA.Bounded.timeEntropy_prg_gt
#print axioms SOA.Bounded.timeEntropy_prg_sub_uniform_gt
#print axioms SOA.Bounded.epiplexity_prg_lt
#print axioms SOA.Bounded.isTapePRG_parityPRG
#print axioms SOA.Bounded.not_isTapePRG_parityPRG_four
#print axioms SOA.Bounded.owp_breaks_symmetry_of_information
#print axioms SOA.Bounded.owp_violates_bayes
#print axioms SOA.Bounded.timeSoph_le_const
#print axioms SOA.Bounded.partialSoph_le_const
#print axioms SOA.Bounded.timeSoph_zero_eq_top
#print axioms SOA.Bounded.logicalDepth_map_le
#print axioms SOA.Bounded.logicalDepth_slow_growth
#print axioms SOA.Bounded.optimal_progPrefixMachine
#print axioms SOA.Bounded.progKP_le_KP_add
#print axioms SOA.Bounded.KP_le_progKP_add
#print axioms SOA.Bounded.progKP_equiv_KP
#print axioms SOA.Bounded.card_deep_seeds_lt
