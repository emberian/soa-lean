import SOA.Bounded.Dist
import SOA.Solomonoff.Prefix.Bounds
import SOA.Solomonoff.Prefix.DescriptionCount
import SOA.Solomonoff.Search.CodeSpace
import SOA.Solomonoff.Tactic

set_option autoImplicit false

/-!
# Koppel Sophistication and Bennett Logical Depth

Two-part sophistication measures model descriptions on a prefix machine for codes.
The clocked interpreter gives the uniform bound `t.size + 2 * t.size.size + O(1)`
in `timeSoph_le_size_add_two_mul`.
Bennett depth uses one optimal prefix machine with an explicit fuel semantics.
Composition and injective sampling obey discrete-program slow growth. For arbitrary
generators, algorithmic-probability depth counts every fast description in each output fiber.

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

/-! ### 1. Koppel Sophistication and the Logarithmic Clock Bound (Lemma 29) -/

section Sophistication

variable {α : Type} [Primcodable α]

/-- A total model maps every data word into the specified output set. -/
def IsTotalModelCode (α : Type) [Primcodable α] (p : Code) (outputs : Set α := Set.univ) : Prop :=
  ∀ d : List Bool, ∃ y ∈ outputs, encode y ∈ Code.eval p (encode d)

/-- Least model complexity among two-part descriptions fitting a given total bit budget. -/
noncomputable def twoPartSoph (M : PrefixMachine Code) (models : Code → Prop)
    (budget : ℕ∞) (x : α) : ℕ∞ :=
  sInf (M.KP '' {p | models p ∧ ∃ d : List Bool, encode x ∈ Code.eval p (encode d) ∧
    M.KP p + d.length ≤ budget})

/-- Koppel sophistication at significance `c`. Restricting the output set requires
the model to produce a member of that set on every input. -/
noncomputable def soph (M : PrefixMachine Code) (V : PrefixMachine α) (c : ℕ) (x : α)
    (outputs : Set α := Set.univ) : ℕ∞ :=
  twoPartSoph M (fun p => IsTotalModelCode α p outputs) (V.KP x + c) x

/-- Restricting what a total model may output can only increase sophistication. -/
theorem soph_le_of_subset (M : PrefixMachine Code) (V : PrefixMachine α) (c : ℕ) (x : α)
    {A B : Set α} (h : A ⊆ B) : soph M V c x B ≤ soph M V c x A := by
  apply sInf_le_sInf
  rintro _ ⟨p, ⟨ht, hd⟩, rfl⟩
  refine ⟨p, ⟨fun d => ?_, hd⟩, rfl⟩
  obtain ⟨y, hy, he⟩ := ht d
  exact ⟨y, h hy, he⟩

/-- Two-part complexity allowing partial models. -/
noncomputable def partialSoph (M : PrefixMachine Code) (V : PrefixMachine α) (c : ℕ) (x : α) : ℕ∞ :=
  twoPartSoph M (fun _ => True) (V.KP x + c) x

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

/-- Naive time-bounded sophistication uses the clocked description budget `K^t(x) + c`. -/
noncomputable def timeSoph (M : PrefixMachine Code) (V : PrefixMachine α) (t c : ℕ) (x : α) : ℕ∞ :=
  twoPartSoph M (IsTotalModelCode α ·) (ktStep V t x + c) x

/-- A clocked interpreter with a literal fallback. Only the clock varies with `t`. -/
private noncomputable def clockedOutput [Inhabited α] (V : PrefixMachine α) (t : ℕ) (d : List Bool) : α :=
  bif d.head?.getD false then
    ((Code.evaln t V.code (encode d.tail)).bind decode).getD default
  else (decode (α := α) (natOfBits d.tail)).getD default

/-- Lemma 29. One interpreter serves every clock and every output. Its description
costs at most the self-delimiting length of the clock plus a machine constant. -/
theorem timeSoph_le_size_add_two_mul [Inhabited α] {M : PrefixMachine Code} (hM : M.Optimal)
    (V : PrefixMachine α) : ∃ C : ℕ, ∀ t c : ℕ, t.size + 2 * t.size.size + C ≤ c →
    ∀ x : α, timeSoph M V t c x ≤ (t.size + 2 * t.size.size + C : ℕ) := by
  let f := fun n : ℕ => encode (clockedOutput V n.unpair.1
    ((decode (α := List Bool) n.unpair.2).getD []))
  have hf : Computable f := by computable_tac [primrec_natOfBits]
  obtain ⟨p, hp⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hf.partrec)
  have he (t : ℕ) (d : List Bool) : encode (clockedOutput V t d) ∈
      Code.eval (p.curry t) (encode d) := by
    simp [Code.eval_curry, hp, f, encodek]
  obtain ⟨N, hN⟩ := PrefixMachine.exists_optimal ℕ
  obtain ⟨a, ha⟩ := hM.KP_map_le N (f := p.curry) (by computable_tac)
  obtain ⟨b, hb⟩ := hN.KP_nat_le_size_add_two_mul
  refine ⟨b + a + 1, fun t c hc x => ?_⟩
  let K := t.size + 2 * t.size.size + b + a
  have hK : M.KP (p.curry t) ≤ (K : ℕ∞) := by
    calc M.KP (p.curry t) ≤ N.KP t + a := ha t
      _ ≤ (t.size + 2 * t.size.size + b) + a := by gcongr; exact hb t
      _ = (K : ℕ∞) := by simp [K]
  refine le_trans (sInf_le ⟨p.curry t, ⟨fun d => ⟨_, Set.mem_univ _, he t d⟩, ?_⟩, rfl⟩)
    (hK.trans (Nat.cast_le.mpr (by dsimp [K]; omega)))
  by_cases ht : ktStep V t x = ⊤
  · refine ⟨false :: (encode x).bits, ?_, by simp [ht]⟩
    simpa [clockedOutput, natOfBits_bits, encodek] using he t (false :: (encode x).bits)
  · have hne : ((fun q : List Bool => (q.length : ℕ∞)) ''
        {q | Code.evaln t V.code (encode q) = some (encode x)}).Nonempty := by
      contrapose! ht
      simp [ktStep, ht]
    obtain ⟨q, hq, hlen⟩ := csInf_mem hne
    change Code.evaln t V.code (encode q) = some (encode x) at hq
    change (q.length : ℕ∞) = ktStep V t x at hlen
    refine ⟨true :: q, ?_, ?_⟩
    · simpa [clockedOutput, hq, encodek] using he t (true :: q)
    · rw [← hlen]
      refine (add_le_add_left hK _).trans ?_
      exact_mod_cast (by dsimp [K]; omega :
        K + (true :: q).length ≤ q.length + c)

/-- A shortest description of `x` works as data for the partial interpreter `V.code`. -/
theorem partialSoph_le_const (M : PrefixMachine Code) (V : PrefixMachine α) {c : ℕ} {x : α}
    (hx : V.KP x ≠ ⊤) (hc : M.KP V.code ≤ c) : partialSoph M V c x ≤ M.KP V.code := by
  obtain ⟨q, hq, hlen⟩ := V.exists_eq_KP hx
  refine sInf_le ⟨V.code, ⟨trivial, q, ?_, ?_⟩, rfl⟩
  · rw [V.eval_code]; exact Part.mem_map _ hq
  · rw [hlen, add_comm]; exact add_le_add_right hc _

/-- At significance zero the empty description of the pure machine leaves no bits for
a model. This applies to every model machine whose empty program diverges. -/
theorem timeSoph_zero_eq_top (M : PrefixMachine Code) (hempty : ¬ (M.run []).Dom) (a : α) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, timeSoph M (PrefixMachine.pure a) t 0 a = ⊤ := by
  have hmem : encode a ∈ Code.eval (PrefixMachine.pure a).code (encode ([] : List Bool)) := by
    rw [(PrefixMachine.pure a).eval_code]
    exact Part.mem_map _ (by simp [PrefixMachine.pure])
  obtain ⟨t₀, ht₀⟩ := Code.evaln_complete.1 hmem
  refine ⟨t₀, fun t ht => ?_⟩
  have hkt : ktStep (PrefixMachine.pure a) t a = 0 :=
    le_antisymm (csInf_le' ⟨[], Code.evaln_mono ht ht₀, rfl⟩) bot_le
  apply top_unique
  refine le_sInf ?_
  rintro _ ⟨p, ⟨-, d, -, h⟩, rfl⟩
  rw [hkt] at h
  have hz : M.KP p = 0 := (by simpa using h : M.KP p = 0 ∧ d = []).1
  obtain ⟨q, hq, hlen⟩ := M.exists_eq_KP (hz ▸ ENat.zero_ne_top)
  rw [hz, Nat.cast_eq_zero, List.length_eq_zero_iff] at hlen
  exact (hempty (hlen ▸ Part.dom_iff_mem.mpr ⟨p, hq⟩)).elim

/-- Optimal code machines have a nontrivial output range and hence spend at least
one bit on every model. -/
theorem timeSoph_zero_eq_top_of_optimal {M : PrefixMachine Code} (hM : M.Optimal) (a : α) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, timeSoph M (PrefixMachine.pure a) t 0 a = ⊤ := by
  apply timeSoph_zero_eq_top
  rintro hd
  obtain ⟨p, hp⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨q, hq⟩ := exists_ne p
  obtain ⟨w, hw, -⟩ := M.exists_eq_KP (hM.KP_lt_top q).ne
  have he := M.prefixFree [] hd w (Part.dom_iff_mem.mpr ⟨q, hw⟩) List.nil_prefix
  exact hq (Part.mem_unique hw (he ▸ hp))

end Sophistication

/-! ### 2. Bennett Logical Depth and the Slow-Growth Laws -/

section LogicalDepth

/-- An output code and its input, with an optional code recognizing a prefix-free
domain. With no guard the input is self-delimiting. -/
abbrev Prog := Option Code × Code × List Bool

def encodeProg (p : Prog) : List Bool :=
  treeCode p.2.1 ++ p.1.elim (false :: selfDelimBits p.2.2)
    (fun g => true :: (treeCode g ++ p.2.2))

def progLen (p : Prog) : ℕ := (encodeProg p).length

theorem progLen_seeded (c : Code) (w : List Bool) :
    progLen (none, c, w) = codeLen c + w.length + 2 * w.length.size + 2 := by
  simp [progLen, encodeProg, codeLen, length_selfDelimBits]
  omega

private theorem parseProg {p q : Prog} {tail : List Bool}
    (h : encodeProg p ++ tail = encodeProg q) :
    p.1 = q.1 ∧ p.2.1 = q.2.1 ∧
      (if p.1.isSome then p.2.2 ++ tail = q.2.2 else p.2.2 = q.2.2 ∧ tail = []) := by
  obtain ⟨g, c, w⟩ := p
  obtain ⟨g', c', w'⟩ := q
  unfold encodeProg at h
  rw [List.append_assoc] at h
  obtain ⟨rfl, h⟩ := treeCode_append_inj _ _ _ _ h
  cases g <;> cases g' <;> simp_all
  · exact selfDelimBits_append_inj w w' tail [] (by simpa using h)
  · exact treeCode_append_inj _ _ _ _ (by simpa using h)

theorem encodeProg_injective : Function.Injective encodeProg := by
  intro p q h
  obtain ⟨h₁, h₂, hw⟩ := parseProg (tail := []) (by simpa using h)
  exact Prod.ext h₁ (Prod.ext h₂ (by split at hw <;> simp_all))

theorem computable_encodeProg : Computable encodeProg := by
  computable_tac [computable_treeCode, primrec_selfDelimBits]

/-- Admission by time `t` persists even when a later trimming stage sees a clash. -/
def guardAccepts (guard : Option Code) (t : ℕ) (w : List Bool) : Bool :=
  guard.elim true fun g => (List.range (t + 1)).any fun i =>
    (CondPrefixMachine.Trim.stage (β := ℕ) g i () w).isSome

private theorem guardAccepts_some {g : Code} {t : ℕ} {w : List Bool} :
    guardAccepts (some g) t w = true ↔
      ∃ i ≤ t, ∃ z : ℕ, CondPrefixMachine.Trim.stage g i () w = some z := by
  simp [guardAccepts, Option.isSome_iff_exists]

private theorem guardAccepts_mono {g : Option Code} {s t : ℕ} {w : List Bool}
    (hst : s ≤ t) (h : guardAccepts g s w = true) : guardAccepts g t w = true := by
  cases g with
  | none => rfl
  | some g =>
    obtain ⟨i, hi, hz⟩ := guardAccepts_some.mp h
    exact guardAccepts_some.mpr ⟨i, hi.trans hst, hz⟩

def progEvaln (α : Type) [Primcodable α] (fuel : ℕ) (p : Prog) : Option α :=
  bif guardAccepts p.1 fuel p.2.2 then
    (Code.evaln fuel p.2.1 (encode p.2.2)).bind (decode₂ α)
  else none

theorem progEvaln_eq_some {α : Type} [Primcodable α] {fuel : ℕ} {p : Prog} {x : α} :
    progEvaln α fuel p = some x ↔ guardAccepts p.1 fuel p.2.2 = true ∧
      Code.evaln fuel p.2.1 (encode p.2.2) = some (encode x) := by
  cases h : guardAccepts p.1 fuel p.2.2 <;> simp [progEvaln, h, ← Option.mem_def, Option.mem_bind_iff, mem_decode₂]

theorem progEvaln_mono {α : Type} [Primcodable α] {s t : ℕ} {p : Prog} {x : α}
    (hst : s ≤ t) (h : progEvaln α s p = some x) : progEvaln α t p = some x := by
  obtain ⟨hg, he⟩ := progEvaln_eq_some.mp h
  exact progEvaln_eq_some.mpr ⟨guardAccepts_mono hst hg, Code.evaln_mono hst he⟩

theorem progEvaln_unique {α : Type} [Primcodable α] {s t : ℕ} {p : Prog} {x y : α}
    (hx : progEvaln α s p = some x) (hy : progEvaln α t p = some y) : x = y :=
  encode_injective (Part.mem_unique (Code.evaln_sound (progEvaln_eq_some.mp hx).2)
    (Code.evaln_sound (progEvaln_eq_some.mp hy).2))

theorem primrec₂_progEvaln (α : Type) [Primcodable α] : Primrec₂ (progEvaln α) := by
  have hstage := CondPrefixMachine.Trim.primrec_stage (γ := Unit) (β := ℕ)
  primrec_tac [hstage]

/-- Stage `k = ⟨idx, fuel⟩` of the universal `Prog` prefix machine on raw bitstring `raw`. -/
def progMachineStage (α : Type) [Primcodable α] (raw : List Bool) (k : ℕ) : Option α :=
  (decode (α := Prog) k.unpair.1).bind fun p =>
    bif decide (encodeProg p = raw) then
      progEvaln α k.unpair.2 p
    else none

private theorem progMachineStage_eq_some {α : Type} [Primcodable α] {q : List Bool}
    {k : ℕ} {x : α} : progMachineStage α q k = some x ↔
      ∃ p, decode k.unpair.1 = some p ∧ encodeProg p = q ∧ progEvaln α k.unpair.2 p = some x := by
  simp only [progMachineStage, Option.bind_eq_some_iff]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  by_cases h : encodeProg p = q <;> simp [h]

theorem progMachineStage_unique {α : Type} [Primcodable α] {raw : List Bool} {k₁ k₂ : ℕ}
    {x₁ x₂ : α} (h₁ : progMachineStage α raw k₁ = some x₁)
    (h₂ : progMachineStage α raw k₂ = some x₂) : x₁ = x₂ := by
  obtain ⟨p, -, rfl, hp⟩ := progMachineStage_eq_some.mp h₁
  obtain ⟨q, -, hq, he⟩ := progMachineStage_eq_some.mp h₂
  obtain rfl := encodeProg_injective hq
  exact progEvaln_unique hp he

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
    obtain ⟨p, -, rfl, hp⟩ := progMachineStage_eq_some.mp hk₁
    obtain ⟨q, -, rfl, hq⟩ := progMachineStage_eq_some.mp hk₂
    obtain ⟨hg, -, hw⟩ := parseProg ht
    suffices t = [] by simpa [this] using ht
    cases hguard : p.1 with
    | none => simp [hguard] at hw; exact hw.2
    | some g =>
      have hdom {r : Prog} {fuel : ℕ} {x : α} (he : progEvaln α fuel r = some x)
          (hr : r.1 = some g) : (CondPrefixMachine.Trim.run (β := ℕ) g () r.2.2).Dom := by
        have ha := (progEvaln_eq_some.mp he).1
        rw [hr] at ha
        obtain ⟨i, -, z, hz⟩ := guardAccepts_some.mp ha
        exact Part.dom_iff_mem.2 ⟨z, CondPrefixMachine.Trim.mem_run.2 ⟨i, hz⟩⟩
      have he : p.2.2 ++ t = q.2.2 := by simpa [hguard] using hw
      have heq := CondPrefixMachine.Trim.isPrefixFree_dom_run g () _
        (hdom hp hguard) _ (hdom hq (hg.symm.trans hguard)) ⟨t, he⟩
      simpa [heq] using he
  comp := Partrec.rfindOpt (computable₂_progMachineStage α)

theorem mem_progPrefixMachine_iff {α : Type} [Primcodable α] {raw : List Bool} {x : α} :
    x ∈ (progPrefixMachine α).run raw ↔
      ∃ p : Prog, encodeProg p = raw ∧ ∃ fuel, progEvaln α fuel p = some x := by
  change x ∈ Nat.rfindOpt (progMachineStage α raw) ↔ _
  rw [SOA.Solomonoff.mem_rfindOpt_of_unique (fun h₁ h₂ => progMachineStage_unique h₁ h₂)]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨p, -, hq, he⟩ := progMachineStage_eq_some.mp hk
    exact ⟨p, hq, k.unpair.2, he⟩
  · rintro ⟨p, rfl, fuel, hfuel⟩
    exact ⟨Nat.pair (encode p) fuel, progMachineStage_eq_some.mpr
      ⟨p, by simp, rfl, by simpa using hfuel⟩⟩

/-- **`progPrefixMachine α` is universal by simulation (`SimUniversal`)**: every prefix machine
`G` is simulated under a fixed header specifying its output code and domain guard. -/
theorem simUniversal_progPrefixMachine (α : Type) [Primcodable α] :
    (progPrefixMachine α).SimUniversal := by
  intro G
  let guard := (G.map Encodable.encode Computable.encode).toCond Unit
  obtain ⟨g, hg⟩ := Partrec.exists_code_eval guard.comp
  refine ⟨treeCode G.code ++ true :: treeCode g, fun q => Part.ext fun x => ?_⟩
  have hraw : (treeCode G.code ++ true :: treeCode g) ++ q = encodeProg (some g, G.code, q) := by
    simp [encodeProg]
  rw [hraw, mem_progPrefixMachine_iff]
  constructor
  · rintro ⟨p, hp, t, ht⟩
    obtain rfl := encodeProg_injective hp
    have he := Code.evaln_sound (progEvaln_eq_some.mp ht).2
    change encode x ∈ Code.eval G.code (encode q) at he
    simpa [G.eval_code, Part.mem_map_iff] using he
  · intro hx
    have hm : encode x ∈ guard.run () q := Part.mem_map _ hx
    obtain ⟨i, hi⟩ := CondPrefixMachine.Trim.mem_run.1 (CondPrefixMachine.Trim.mem_run_of_code hg hm)
    have he : encode x ∈ Code.eval G.code (encode q) := by
      rw [G.eval_code]; exact Part.mem_map _ hx
    obtain ⟨j, hj⟩ := Code.evaln_complete.1 he
    exact ⟨_, rfl, max i j, progEvaln_eq_some.mpr ⟨guardAccepts_some.mpr
      ⟨i, le_max_left _ _, _, hi⟩, Code.evaln_mono (le_max_right _ _) hj⟩⟩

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
noncomputable def logicalDepth {α : Type} [Primcodable α] (s : ℕ) (x : α) : ℕ∞ :=
  sInf ((fun fuel : ℕ => (fuel : ℕ∞)) ''
    { fuel : ℕ | ∃ p : Prog,
      progEvaln α fuel p = some x ∧ (progLen p : ℕ∞) ≤ progKP x + s })

theorem logicalDepth_anti {α : Type} [Primcodable α] {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (x : α) :
    logicalDepth s₂ x ≤ logicalDepth s₁ x := by
  refine sInf_le_sInf ?_
  rintro _ ⟨fuel, ⟨p, hp, hlen⟩, rfl⟩
  exact ⟨fuel, ⟨p, hp, hlen.trans (by gcongr)⟩, rfl⟩

private theorem depthWitness_nonempty {α : Type} [Primcodable α] (s : ℕ) (x : α) :
    ((fun fuel : ℕ => (fuel : ℕ∞)) '' {fuel | ∃ p : Prog,
      progEvaln α fuel p = some x ∧ (progLen p : ℕ∞) ≤ progKP x + s}).Nonempty := by
  obtain ⟨q, hq, hlen⟩ := (progPrefixMachine α).exists_eq_KP ((optimal_progPrefixMachine α).KP_lt_top x).ne
  obtain ⟨p, rfl, t, ht⟩ := mem_progPrefixMachine_iff.mp hq
  exact ⟨_, t, ⟨p, ht, hlen.le.trans le_self_add⟩, rfl⟩

theorem exists_logicalDepth {α : Type} [Primcodable α] (s : ℕ) (x : α) :
    ∃ t : ℕ, (∃ p, progEvaln α t p = some x ∧ (progLen p : ℕ∞) ≤ progKP x + s) ∧
      (t : ℕ∞) = logicalDepth s x := csInf_mem (depthWitness_nonempty s x)

theorem logicalDepth_lt_top {α : Type} [Primcodable α] (s : ℕ) (x : α) :
    logicalDepth s x < ⊤ := by
  obtain ⟨t, -, ht⟩ := exists_logicalDepth s x
  rw [← ht]; exact ENat.natCast_lt_top _

/-- Composing the output code preserves the input domain. Both evaluations fit
within the larger fuel bound. -/
theorem logicalDepth_map_le {α β : Type} [Primcodable α] [Primcodable β]
    {x : α} {y : β} {f : Code} {t s d : ℕ}
    (hf : Code.evaln t f (encode x) = some (encode y)) (hK : progKP x ≤ progKP y + d) :
    logicalDepth (s + d + codeLen f + 3) y ≤ max (logicalDepth s x) (t : ℕ∞) := by
  obtain ⟨u, ⟨⟨g, c, w⟩, he, hl⟩, hu⟩ := exists_logicalDepth s x
  obtain ⟨hg, hc⟩ := progEvaln_eq_some.mp he
  rw [← hu]
  refine le_trans (b := ((max u t : ℕ) : ℕ∞)) ?_ (by
    rcases le_total u t with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_max_left _ _)
  refine sInf_le ⟨max u t, ⟨(g, f.comp c, w), progEvaln_eq_some.mpr
    ⟨guardAccepts_mono (le_max_left _ _) hg, evaln_comp_of_mem hc hf⟩, ?_⟩, rfl⟩
  have hlen : progLen (g, f.comp c, w) = progLen (g, c, w) + codeLen f + 3 := by
    simp only [progLen, encodeProg, List.length_append]
    change codeLen (f.comp c) + _ = codeLen c + _ + codeLen f + 3
    rw [codeLen_comp]; omega
  rw [hlen]
  push_cast
  calc _ ≤ (progKP y + d + s) + codeLen f + 3 := by gcongr; exact hl.trans (add_le_add_left hK _)
    _ = _ := by ring

theorem logicalDepth_slow_growth {α β : Type} [Primcodable α] [Primcodable β]
    {x : α} {y : β} {f : Code} {t s d T : ℕ}
    (hf : Code.evaln t f (encode x) = some (encode y)) (hK : progKP x ≤ progKP y + d)
    (hdeep : (T : ℕ∞) < logicalDepth (s + d + codeLen f + 3) y) :
    (T : ℕ∞) < logicalDepth s x ∨ T < t := by
  simpa only [lt_max_iff, Nat.cast_lt] using hdeep.trans_le (logicalDepth_map_le hf hK)

/-- Bitlist representation of `s : BitVec k` of exact length `k`. -/
def bitVecToList {k : ℕ} (s : BitVec k) : List Bool :=
  (List.range k).map fun i => s.getLsbD i

@[simp] theorem length_bitVecToList {k : ℕ} (s : BitVec k) :
    (bitVecToList s).length = k := by
  simp [bitVecToList]

theorem bitVecToList_injective (k : ℕ) : Function.Injective (bitVecToList (k := k)) := by
  intro u v h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simpa [bitVecToList, hi] using congrArg (fun w : List Bool => w[i]?) h

/-- Header cost of describing a generator together with the length of its seed. -/
def seedOverhead (c : Code) (k : ℕ) : ℕ := codeLen c + 2 * k.size + 2

private abbrev seedProgram {k : ℕ} (c : Code) (s : BitVec k) : Prog :=
  (none, c, bitVecToList s)

private theorem seedProgram_length {k : ℕ} (c : Code) (s : BitVec k) :
    progLen (seedProgram c s) = k + seedOverhead c k := by
  rw [progLen_seeded, length_bitVecToList]; unfold seedOverhead; omega

open Classical in
/-- **Bennett's Probabilistic / Seeded Slow-Growth Law (`card_deep_seeds_lt`)**:
for any injective `k`-bit seeded generator `G : BitVec k → α` computed by `c_G : Code` within
`Code.evaln` fuel `t_G` on `encode (bitVecToList s)` (with overhead
`C_G = codeLen c_G + 2 * k.size + 2`), strictly fewer than `2 ^ (k - r)` seeds out of `2 ^ k`
produce outputs of logical depth `> t_G` at significance `r + C_G` (probability `< 2^{-r}`). -/
theorem card_deep_seeds_lt {α : Type} [Primcodable α] {k : ℕ}
    {G : BitVec k → α} (hG_inj : Function.Injective G) {c_G : Code} {t_G : ℕ}
    (hG_eval : ∀ s : BitVec k, Code.evaln t_G c_G (encode (bitVecToList s)) = some (encode (G s)))
    (r : ℕ) :
    let C_G := seedOverhead c_G k
    (univ.filter fun s : BitVec k => (t_G : ℕ∞) < logicalDepth (r + C_G) (G s)).card <
      2 ^ (k - r) := by
  intro C_G
  set S := univ.filter fun s : BitVec k => (t_G : ℕ∞) < logicalDepth (r + C_G) (G s)
  have hshort : ∀ s ∈ S, progKP (G s) + ((r + C_G : ℕ) : ℕ∞) < ((k + C_G : ℕ) : ℕ∞) := by
    intro s hs
    have hdeep : (t_G : ℕ∞) < logicalDepth (r + C_G) (G s) := (Finset.mem_filter.1 hs).2
    by_contra hge
    push Not at hge
    have hle : logicalDepth (r + C_G) (G s) ≤ t_G :=
      sInf_le ⟨t_G, ⟨seedProgram c_G s, progEvaln_eq_some.mpr ⟨rfl, hG_eval s⟩,
        by rwa [seedProgram_length]⟩, rfl⟩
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

open scoped ENNReal

open Classical in
/-- Prefix probability contributed by programs that output `x` by fuel `t`. -/
noncomputable def boundedProgWeight {α : Type} [Primcodable α] (t : ℕ) (x : α) : ℝ≥0∞ :=
  ∑' q : List Bool, if ∃ p, encodeProg p = q ∧ progEvaln α t p = some x
    then (2⁻¹ : ℝ≥0∞) ^ q.length else 0

theorem boundedProgWeight_le_progWeight {α : Type} [Primcodable α] (t : ℕ) (x : α) :
    boundedProgWeight t x ≤ (progPrefixMachine α).progWeight x := by
  classical
  apply tsum_le_tsum
  intro q
  dsimp only
  split_ifs with h hx hx
  · rfl
  · obtain ⟨p, hp, he⟩ := h
    exact (hx (mem_progPrefixMachine_iff.mpr ⟨p, hp, t, he⟩)).elim
  all_goals exact zero_le

/-- Finite sets of halting programs have a common fuel bound, so the clocked masses
exhaust the algorithmic probability of each output. -/
theorem iSup_boundedProgWeight {α : Type} [Primcodable α] (x : α) :
    ⨆ t, boundedProgWeight t x = (progPrefixMachine α).progWeight x := by
  classical
  refine le_antisymm (iSup_le fun t => boundedProgWeight_le_progWeight t x) ?_
  unfold PrefixMachine.progWeight
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let H := S.filter (fun q => x ∈ (progPrefixMachine α).run q)
  have hh (q) (hq : q ∈ H) := mem_progPrefixMachine_iff.mp (Finset.mem_filter.mp hq).2
  choose p hp t ht using hh
  let bound := H.attach.sup (fun q => t q.1 q.2)
  refine le_trans ?_ (le_iSup (fun u => boundedProgWeight u x) bound)
  unfold boundedProgWeight
  refine le_trans ?_ (sum_le_tsum H)
  rw [← Finset.sum_filter]
  apply le_of_eq (Finset.sum_congr rfl ?_)
  intro q hq
  have hle : t q hq ≤ bound := Finset.le_sup (s := H.attach) (b := ⟨q, hq⟩)
    (f := fun v => t v.1 v.2) (Finset.mem_attach ..)
  exact (ite_eq_left ⟨p q hq, hp q hq, progEvaln_mono hle (ht q hq)⟩).symm

/-- Bennett's probability depth at significance `s`: the least fuel by which
a fraction at least `2⁻ˢ` of the algorithmic probability of `x` has arrived. -/
noncomputable def probabilityDepth {α : Type} [Primcodable α] (s : ℕ) (x : α) : ℕ∞ :=
  sInf ((fun t : ℕ => (t : ℕ∞)) '' {t | (progPrefixMachine α).progWeight x ≤
    2 ^ s * boundedProgWeight t x})

/-- Increasing significance can only decrease probability depth. -/
theorem probabilityDepth_anti {α : Type} [Primcodable α] {s₁ s₂ : ℕ}
    (hs : s₁ ≤ s₂) (x : α) : probabilityDepth s₂ x ≤ probabilityDepth s₁ x := by
  apply sInf_le_sInf
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨t, ?_, rfl⟩
  change _ ≤ 2 ^ s₂ * boundedProgWeight t x
  apply le_trans ht
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) zero_le

/-- One bit of significance suffices for finite probability depth: finite clocks
eventually account for at least half the total mass of an output. -/
theorem probabilityDepth_lt_top {α : Type} [Primcodable α] {s : ℕ}
    (hs : 1 ≤ s) (x : α) : probabilityDepth s x < ⊤ := by
  apply lt_of_le_of_lt (probabilityDepth_anti hs x)
  let W := (progPrefixMachine α).progWeight x
  have hw : W ≤ 1 := (le_tsum _ x).trans (progPrefixMachine α).tsum_progWeight_le_one
  suffices ∃ t, W ≤ 2 * boundedProgWeight t x by
    obtain ⟨t, ht⟩ := this
    exact lt_of_le_of_lt (sInf_le ⟨t, by simpa using ht, rfl⟩) (ENat.natCast_lt_top t)
  by_cases hzero : W = 0
  · exact ⟨0, hzero ▸ zero_le⟩
  have hhalf : W / 2 < W := ENNReal.half_lt_self hzero (hw.trans_lt (by simp)).ne
  obtain ⟨t, ht⟩ := lt_iSup_iff.mp (hhalf.trans_eq (iSup_boundedProgWeight x).symm)
  refine ⟨t, ?_⟩
  calc W = W / 2 + W / 2 := (ENNReal.add_halves W).symm
       _ ≤ _ := by simpa only [two_mul] using add_le_add ht.le ht.le

/-- Each seed in a fiber contributes a distinct fast program, including when many
seeds produce the same value. -/
theorem seed_mass_le_boundedProgWeight {α : Type} [Primcodable α] {k t : ℕ} {c : Code}
    {x : α} (S : Finset (BitVec k))
    (h : ∀ s ∈ S, Code.evaln t c (encode (bitVecToList s)) = some (encode x)) :
    (S.card : ℝ≥0∞) * 2⁻¹ ^ (k + seedOverhead c k) ≤ boundedProgWeight t x := by
  classical
  let raw := fun s : BitVec k => encodeProg (seedProgram c s)
  have hinj : Function.Injective raw := fun a b hab =>
    bitVecToList_injective k (congrArg (fun p : Prog => p.2.2) (encodeProg_injective hab))
  unfold boundedProgWeight
  refine le_trans (le_of_eq ?_) (sum_le_tsum (S.image raw))
  rw [Finset.sum_image hinj.injOn]
  have hw (s) (hs : s ∈ S) : ∃ p, encodeProg p = raw s ∧ progEvaln α t p = some x :=
    ⟨seedProgram c s, rfl, progEvaln_eq_some.mpr ⟨rfl, h s hs⟩⟩
  simp only [Finset.sum_congr rfl (fun s hs => ite_eq_left (hw s hs))]
  change _ = ∑ s ∈ S, (2⁻¹ : ℝ≥0∞) ^ progLen (seedProgram c s)
  simp [seedProgram_length, nsmul_eq_mul]

open Classical in
/-- For any generator, the fraction of seeds producing probability depth greater
than the running time at significance `r + seedOverhead c k` is strictly below `2⁻ʳ`. -/
theorem card_probabilityDeep_seeds_lt {α : Type} [Primcodable α] {k t : ℕ} {c : Code}
    {G : BitVec k → α} (h : ∀ s, Code.evaln t c (encode (bitVecToList s)) = some (encode (G s)))
    (r : ℕ) :
    (univ.filter fun s => (t : ℕ∞) < probabilityDepth (r + seedOverhead c k) (G s)).card * 2 ^ r <
      2 ^ k := by
  let C := seedOverhead c k
  let S := univ.filter fun s => (t : ℕ∞) < probabilityDepth (r + C) (G s)
  change S.card * 2 ^ r < 2 ^ k
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  have deep (y) (hy : y ∈ S.image G) :
      (2 : ℝ≥0∞) ^ (r + C) * boundedProgWeight t y < (progPrefixMachine α).progWeight y := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    apply lt_of_not_ge
    intro hge
    have hle : probabilityDepth (r + C) (G s) ≤ (t : ℕ∞) := sInf_le ⟨t, hge, rfl⟩
    exact (not_lt_of_ge hle) (Finset.mem_filter.mp hs).2
  have hfiber (y : α) := seed_mass_le_boundedProgWeight (c := c) (t := t) (x := y)
    (S.filter (fun s => G s = y)) (fun s hs => (Finset.mem_filter.mp hs).2 ▸ h s)
  have hsum : (2 : ℝ≥0∞) ^ (r + C) * (S.card * (2⁻¹ : ℝ≥0∞) ^ (k + C)) < 1 := calc
    _ = ∑ y ∈ S.image G, (2 : ℝ≥0∞) ^ (r + C) *
          ((S.filter (fun s => G s = y)).card * (2⁻¹ : ℝ≥0∞) ^ (k + C)) := by
        rw [Finset.card_eq_sum_card_image G S, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
    _ ≤ ∑ y ∈ S.image G, (2 : ℝ≥0∞) ^ (r + C) * boundedProgWeight t y :=
        Finset.sum_le_sum fun y _ => mul_le_mul_right (hfiber y) _
    _ < ∑ y ∈ S.image G, (progPrefixMachine α).progWeight y :=
        ENNReal.sum_lt_sum_of_nonempty (hS.image G) deep
    _ ≤ ∑' y, (progPrefixMachine α).progWeight y := sum_le_tsum _
    _ ≤ 1 := (progPrefixMachine α).tsum_progWeight_le_one
  have hscaled := ENNReal.mul_lt_mul_left (a := (2 : ℝ≥0∞) ^ (k + C)) (by simp) (by finiteness) hsum
  rw [mul_assoc, mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_pow, mul_one, one_mul, pow_add, pow_add] at hscaled
  have hcancel : (S.card : ℝ≥0∞) * 2 ^ r * 2 ^ C < 2 ^ k * 2 ^ C := by
    convert hscaled using 1; ring
  exact_mod_cast (ENNReal.mul_lt_mul_iff_left (by simp) (by finiteness)).mp hcancel

open Classical in
/-- Under uniform random seeds, the probability of depth exceeding the generator's
fuel at significance `r + seedOverhead c k` is strictly less than `2⁻ʳ`. -/
theorem prob_probabilityDepth_gt_lt {α : Type} [Primcodable α] {k t : ℕ} {c : Code}
    {G : BitVec k → α} (h : ∀ s, Code.evaln t c (encode (bitVecToList s)) = some (encode (G s)))
    (r : ℕ) :
    (Dist.uniform k).probSet (univ.filter fun s =>
      (t : ℕ∞) < probabilityDepth (r + seedOverhead c k) (G s)) < (2 : ℝ)⁻¹ ^ r := by
  rw [Dist.probSet_uniform, inv_pow, inv_pow, ← div_eq_mul_inv, ← one_div]
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast card_probabilityDeep_seeds_lt h r

end LogicalDepth

end SOA.Bounded

#print axioms SOA.Bounded.timeSoph_le_size_add_two_mul
#print axioms SOA.Bounded.partialSoph_le_const
#print axioms SOA.Bounded.timeSoph_zero_eq_top
#print axioms SOA.Bounded.logicalDepth_map_le
#print axioms SOA.Bounded.logicalDepth_slow_growth
#print axioms SOA.Bounded.optimal_progPrefixMachine
#print axioms SOA.Bounded.progKP_le_KP_add
#print axioms SOA.Bounded.KP_le_progKP_add
#print axioms SOA.Bounded.progKP_equiv_KP
#print axioms SOA.Bounded.card_deep_seeds_lt
#print axioms SOA.Bounded.card_probabilityDeep_seeds_lt
