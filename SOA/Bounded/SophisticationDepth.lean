import SOA.Solomonoff.Prefix.Bounds
import SOA.Solomonoff.Prefix.DescriptionCount
import SOA.Solomonoff.Search.CodeSpace
import SOA.Solomonoff.Tactic

set_option autoImplicit false

/-!
# Koppel Sophistication and Bennett Logical Depth

This module formalizes Koppel's two-part sophistication (`soph`), naive time-bounded sophistication
(`timeSoph`) and its `O(1)` collapse (`2601.03220`, Lemma 29), together with Bennett's logical depth
and Slow-Growth Laws (`logicalDepth`, `progPrefixMachine`, `progKP`, `progLogicalDepth`,
`logicalDepth_map_le`, `logicalDepth_slow_growth`, `card_deep_seeds_lt`) directly on
`Nat.Partrec.Code.evaln`, without depending on `TimeBudget`, `runTape`, `Dist`, PRGs, or OWPs.

## References

* M. Finzi, S. Qiu, Y. Jiang, P. Izmailov, J. Z. Kolter, A. G. Wilson, *From Entropy to
  Epiplexity: Rethinking Information for Computationally Bounded Intelligence*, arXiv:2601.03220v2
  (2026), Appendix A.6 (Definitions 27–28, Lemma 29).
* M. Koppel, *Structure*, in *The Universal Turing Machine: A Half-Century Survey* (1988), 435–452.
* C. H. Bennett, *Logical depth and physical complexity*, ibid. (1988), 227–257, Lemma 2.
-/

namespace SOA.Bounded

open Finset Encodable Denumerable
open Nat.Partrec (Code)
open SOA.Solomonoff

/-! ### 1. Koppel Sophistication and `2601.03220` Lemma 29 Collapse -/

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

/-! ### 2. Bennett Logical Depth and the Slow-Growth Laws -/

section LogicalDepth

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
theorem card_deep_seeds_lt {α : Type} [Primcodable α] {k : ℕ} [Fintype (BitVec k)]
    {G : BitVec k → α} (hG_inj : Function.Injective G) {c_G : Code} {t_G : ℕ}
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
