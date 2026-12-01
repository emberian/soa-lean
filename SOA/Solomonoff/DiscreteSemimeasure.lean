import SOA.Solomonoff.Coding

/-!
# `2^{-K}` is a universal lower semicomputable discrete semimeasure

A *discrete semimeasure* on `α` is a function `μ : α → ℝ≥0∞` with `∑' x, μ x ≤ 1`. Among the
lower semicomputable ones there are largest elements up to a constant factor
(`IsUniversalSemimeasure`), and `x ↦ 2^{-K x}`, for the prefix complexity `K` of an optimal
prefix machine, is one of them (Levin; Chaitin). So is `x ↦ M U [x]` for a universal monotone
machine `U`.

## Main definitions

* `stageEval hf s a`: the value of a partial computable `f` at `a`, if it is found within `s`
  steps. Sound, complete, monotone in `s`, and primitive recursive.
* `IsUniversalSemimeasure m`: `m` is a lower semicomputable discrete semimeasure dominating every
  lower semicomputable discrete semimeasure up to a constant factor.

## Main results

* `lowerSemicomputable_twoPowNeg_shortest`: the weight `2^{-k}` of a shortest program for a
  partial computable map is lower semicomputable. `PrefixMachine.lowerSemicomputable_twoPowNeg_KP`
  (`x ↦ 2^{-KP x}`) and `CondPrefixMachine.lowerSemicomputable_twoPowNeg_K` are its instances.
* `PrefixMachine.Optimal.isUniversalSemimeasure`: for an optimal prefix machine,
  `x ↦ 2^{-KP x}` is a universal semimeasure.
* `Universal.isUniversalSemimeasure_M_singleton`: for a universal monotone machine `U`,
  `x ↦ M U [x]` is a universal semimeasure.
* `PrefixMachine.tsum_programs_le_M`, `PrefixMachine.Optimal.tsum_programs_le`: the coding
  theorem in sum form: the total weight `Σ 2^{-|q|}` of *all* programs for `x` on any prefix
  machine is at most `2 ^ c * 2^{-K x}`.
-/

namespace SOA.Solomonoff

open scoped ENNReal
open Encodable Nat.Partrec

/-! ### Stage-bounded evaluation of a partial computable function -/

section StageEval

variable {σ τ : Type} [Primcodable σ] [Primcodable τ] {f : σ →. τ}

theorem Partrec.exists_code_eval (hf : Partrec f) :
    ∃ c : Code, ∀ a, Code.eval c (encode a) = (f a).map encode := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 hf
  exact ⟨c, fun a => by rw [hc]; simp⟩

/-- The value of the partial computable `f` at `a`, if a fixed program for `f` finds it within
`s` steps. -/
noncomputable def stageEval (hf : Partrec f) (s : ℕ) (a : σ) : Option τ :=
  (Code.evaln s (Classical.choose (Partrec.exists_code_eval hf)) (encode a)).bind decode

theorem stageEval_sound {hf : Partrec f} {s : ℕ} {a : σ} {b : τ}
    (h : stageEval hf s a = some b) : b ∈ f a := by
  rw [stageEval, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, hb⟩ := h
  have := Code.evaln_sound hv
  rw [Classical.choose_spec (Partrec.exists_code_eval hf), Part.mem_map_iff] at this
  obtain ⟨b', hb', rfl⟩ := this
  rw [encodek] at hb
  exact Option.some_injective _ hb ▸ hb'

theorem stageEval_complete {hf : Partrec f} {a : σ} {b : τ} (h : b ∈ f a) :
    ∃ s, stageEval hf s a = some b := by
  have hmem : encode b ∈ Code.eval (Classical.choose (Partrec.exists_code_eval hf)) (encode a) := by
    rw [Classical.choose_spec (Partrec.exists_code_eval hf)]; exact Part.mem_map _ h
  obtain ⟨s, hs⟩ := Code.evaln_complete.1 hmem
  exact ⟨s, by rw [stageEval, Option.bind_eq_some_iff]; exact ⟨_, hs, encodek _⟩⟩

theorem stageEval_mono {hf : Partrec f} {s s' : ℕ} {a : σ} {b : τ} (hss : s ≤ s')
    (h : stageEval hf s a = some b) : stageEval hf s' a = some b := by
  rw [stageEval, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨v, hv, hb⟩ := h
  exact ⟨v, Code.evaln_mono hss hv, hb⟩

/-- Stage values agree: `f` is single-valued. -/
theorem stageEval_unique {hf : Partrec f} {s s' : ℕ} {a : σ} {b b' : τ}
    (h : stageEval hf s a = some b) (h' : stageEval hf s' a = some b') : b = b' :=
  Part.mem_unique (stageEval_sound h) (stageEval_sound h')

theorem primrec_stageEval (hf : Partrec f) : Primrec₂ (stageEval hf) :=
  Primrec.option_bind
    (Code.primrec_evaln.comp ((Primrec.fst.pair (Primrec.const _)).pair
      (Primrec.encode.comp Primrec.snd)))
    (Primrec.decode.comp Primrec.snd).to₂

end StageEval

/-- `Nat.rfindOpt` of a sequence whose defined values all agree returns that value. -/
theorem mem_rfindOpt_of_unique {τ : Type} {f : ℕ → Option τ}
    (huniq : ∀ {m n a b}, f m = some a → f n = some b → a = b) {a : τ} :
    a ∈ Nat.rfindOpt f ↔ ∃ n, f n = some a := by
  refine ⟨Nat.rfindOpt_spec, fun ⟨n, hn⟩ => ?_⟩
  have hdom : (Nat.rfindOpt f).Dom := Nat.rfindOpt_dom.2 ⟨n, a, hn⟩
  obtain ⟨m, hm⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  exact huniq hm hn ▸ Part.get_mem hdom

theorem tsum_decode₂_elim {α : Type} [Encodable α] (g : α → ℝ≥0∞) :
    ∑' a : ℕ, (decode₂ α a).elim 0 g = ∑' x, g x := by
  rw [← (encode_injective (α := α)).tsum_eq (f := fun a : ℕ => (decode₂ α a).elim 0 g)]
  · simp
  · intro a ha
    rcases h : decode₂ α a with - | x
    · simp [h] at ha
    · exact ⟨x, mem_decode₂.1 h⟩

/-! ### Weights of shortest programs -/

section Shortest

variable {σ τ : Type} [Primcodable σ] [Primcodable τ] {f : σ × List Bool →. τ} (hf : Partrec f)

open Classical in
/-- Stage `⟨encode q, s⟩` of the approximation of the weight of a shortest program for `b`
given `a`: `1 / 2^{|q|}` if `f` is seen to output `b` on `(a, q)` within `s` steps, and `0`
otherwise. -/
noncomputable def progApprox (ab : σ × τ) (i : ℕ) : ℕ × ℕ :=
  (decode (α := List Bool) i.unpair.1).elim (0, 1) fun q =>
    if stageEval hf i.unpair.2 (ab.1, q) = some ab.2 then (1, 2 ^ q.length) else (0, 1)

theorem progApprox_snd_ne_zero (ab : σ × τ) (i : ℕ) : (progApprox hf ab i).2 ≠ 0 := by
  rw [progApprox]
  rcases decode (α := List Bool) i.unpair.1 with - | q
  · simp
  · simp only [Option.elim_some]; split_ifs <;> simp

theorem computable₂_progApprox : Computable₂ (progApprox hf) := by
  classical
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h : Primrec fun p : (σ × τ) × ℕ => progApprox hf p.1 p.2 := by
    refine (Primrec.option_casesOn
      (Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
      (Primrec.const (0, 1))
      (Primrec.ite
        (Primrec.eq.comp ((primrec_stageEval hf).comp
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
          (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.pair (Primrec.const 1)
          (hpow.comp (Primrec.const 2) (Primrec.list_length.comp Primrec.snd)))
        (Primrec.const (0, 1))).to₂).of_eq fun p => ?_
    rw [progApprox]
    rcases decode (α := List Bool) p.2.unpair.1 with - | q <;> rfl
  exact h.to_comp

include hf in
/-- **Weights of shortest programs are lower semicomputable.** If `k a b` is the length of a
shortest `q` with `b ∈ f (a, q)`, for a partial computable `f`, then `(a, b) ↦ 2^{-k a b}` is
lower semicomputable. Prefix complexity (`a` trivial) and conditional prefix complexity are the
two instances. -/
theorem lowerSemicomputable_twoPowNeg_shortest {k : σ → τ → ℕ∞}
    (hle : ∀ {a q b}, b ∈ f (a, q) → k a b ≤ q.length)
    (hex : ∀ {a b}, k a b ≠ ⊤ → ∃ q, b ∈ f (a, q) ∧ (q.length : ℕ∞) = k a b) :
    LowerSemicomputable fun ab : σ × τ => twoPowNeg (k ab.1 ab.2) := by
  classical
  refine .of_iSup (computable₂_progApprox hf) (progApprox_snd_ne_zero hf) fun ab => ?_
  refine le_antisymm ?_ (iSup_le fun i => ?_)
  · by_cases hK : k ab.1 ab.2 = ⊤
    · rw [hK, twoPowNeg_top]; exact zero_le
    obtain ⟨q, hq, hql⟩ := hex hK
    obtain ⟨s, hs⟩ := stageEval_complete (hf := hf) hq
    refine le_trans ?_ (le_iSup _ (Nat.pair (encode q) s))
    rw [← hql, twoPowNeg_coe, progApprox]
    simp [hs, ENNReal.inv_pow]
  · rw [progApprox]
    rcases decode (α := List Bool) i.unpair.1 with - | q
    · simp
    · simp only [Option.elim_some]
      split_ifs with h
      · refine le_trans ?_ (twoPowNeg_antitone (hle (stageEval_sound h)))
        simp [ENNReal.inv_pow]
      · simp

end Shortest

/-! ### `2^{-KP}` is lower semicomputable -/

variable {α : Type} [Primcodable α]

namespace PrefixMachine

variable (V : PrefixMachine α)

/-- **`2^{-KP}` is lower semicomputable**, for every prefix machine. -/
theorem lowerSemicomputable_twoPowNeg_KP : LowerSemicomputable fun x => twoPowNeg (V.KP x) :=
  (lowerSemicomputable_twoPowNeg_shortest (f := fun p : Unit × List Bool => V.run p.2)
    (V.comp.comp Computable.snd) (k := fun _ x => V.KP x) V.KP_le V.exists_eq_KP).comp
    (Computable.pair (Computable.const ()) Computable.id)

/-! ### The total weight of the programs for one output -/

open Classical in
/-- On a prefix machine, the programs for `x` have total weight at most the probability that
the associated monotone machine starts its output with `x`. -/
theorem tsum_programs_le_M (x : α) :
    ∑' q : List Bool, (if x ∈ V.run q then (2⁻¹ : ℝ≥0∞) ^ q.length else 0) ≤ M V.toMono [x] := by
  have h := tapeMeasure_exists_prefix_mem V.prefixFree fun q => x ∈ V.run q
  have hind : ({q | (V.run q).Dom} : Set (List Bool)).indicator
      (fun q => if x ∈ V.run q then (2⁻¹ : ℝ≥0∞) ^ q.length else 0) =
      fun q => if x ∈ V.run q then (2⁻¹ : ℝ≥0∞) ^ q.length else 0 := by
    funext q
    by_cases hq : q ∈ {q | (V.run q).Dom}
    · rw [Set.indicator_of_mem hq]
    · rw [Set.indicator_of_notMem hq, ite_eq_right]
      exact fun hx => hq (Part.dom_iff_mem.2 ⟨x, hx⟩)
  rw [← hind, ← tsum_subtype, ← h]
  refine MeasureTheory.measure_mono fun ω hω => ?_
  obtain ⟨q, -, hωq, hx⟩ := hω
  exact V.describes_toMono hx ω hωq

end PrefixMachine

/-! ### Universal semimeasures -/

/-- `m` is a *universal* lower semicomputable discrete semimeasure: it is one, and it dominates
every other up to a constant factor. -/
def IsUniversalSemimeasure (m : α → ℝ≥0∞) : Prop :=
  LowerSemicomputable m ∧ ∑' x, m x ≤ 1 ∧
    ∀ μ : α → ℝ≥0∞, LowerSemicomputable μ → ∑' x, μ x ≤ 1 → ∃ c : ℕ, ∀ x, μ x ≤ 2 ^ c * m x

/-- **`2^{-K}` is a universal semimeasure**: for an optimal prefix machine `V`, the function
`x ↦ 2^{-V.KP x}` is lower semicomputable, sums to at most `1`, and dominates every lower
semicomputable discrete semimeasure. -/
theorem PrefixMachine.Optimal.isUniversalSemimeasure {V : PrefixMachine α} (hV : V.Optimal) :
    IsUniversalSemimeasure fun x => twoPowNeg (V.KP x) :=
  ⟨V.lowerSemicomputable_twoPowNeg_KP, V.tsum_twoPowNeg_KP_le_one,
    fun _ hμ hsum => hV.le_twoPowNeg_KP hμ hsum⟩

/-- **Coding theorem, sum form.** For an optimal prefix machine `V` and any prefix machine `W`,
the total weight of all `W`-programs for `x` is at most `2 ^ c * 2^{-V.KP x}`. -/
theorem PrefixMachine.Optimal.tsum_programs_le {V : PrefixMachine α} (hV : V.Optimal)
    (W : PrefixMachine α) : ∃ c : ℕ, ∀ x, (open Classical in
      ∑' q : List Bool, (if x ∈ W.run q then (2⁻¹ : ℝ≥0∞) ^ q.length else 0)) ≤
        2 ^ c * twoPowNeg (V.KP x) := by
  obtain ⟨c, hc⟩ := hV.le_twoPowNeg_KP (PrefixMachine.lowerSemicomputable_M_singleton W.toMono)
    (PrefixMachine.tsum_M_singleton_le_one W.toMono)
  exact ⟨c, fun x => (W.tsum_programs_le_M x).trans (hc x)⟩

/-- **Letter probabilities of a universal monotone machine form a universal semimeasure.** -/
theorem Universal.isUniversalSemimeasure_M_singleton {U : MonoMachine α} (hU : Universal U) :
    IsUniversalSemimeasure fun x => M U [x] := by
  refine ⟨PrefixMachine.lowerSemicomputable_M_singleton U,
    PrefixMachine.tsum_M_singleton_le_one U, fun μ hμ hsum => ?_⟩
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal α
  obtain ⟨c₁, h₁⟩ := hV.le_twoPowNeg_KP hμ hsum
  obtain ⟨c₂, h₂⟩ := hU.twoPowNeg_KP_le_M_and_M_le hV
  refine ⟨c₁ + c₂, fun x => (h₁ x).trans ?_⟩
  rw [pow_add, mul_assoc, ← two_pow_mul_twoPowNeg_add (V.KP x) c₂]
  exact mul_le_mul_right (mul_le_mul_right (h₂ x).1 _) _

/-- Universal semimeasures exist, on every alphabet. -/
example (α : Type) [Primcodable α] : ∃ m : α → ℝ≥0∞, IsUniversalSemimeasure m :=
  let ⟨_, hV⟩ := PrefixMachine.exists_optimal α
  ⟨_, hV.isUniversalSemimeasure⟩

/-- Domination is a real condition: the zero function is a lower semicomputable semimeasure on
`Bool` but not a universal one. -/
example : ¬IsUniversalSemimeasure fun _ : Bool => (0 : ℝ≥0∞) := by
  intro h
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal Bool
  obtain ⟨c, hc⟩ := h.2.2 _ V.lowerSemicomputable_twoPowNeg_KP V.tsum_twoPowNeg_KP_le_one
  have h0 : twoPowNeg (V.KP true) = 0 := by simpa using hc true
  exact absurd (twoPowNeg_eq_zero_iff.1 h0) (hV.KP_lt_top true).ne

end SOA.Solomonoff

#print axioms SOA.Solomonoff.PrefixMachine.lowerSemicomputable_twoPowNeg_KP
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.isUniversalSemimeasure
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.tsum_programs_le
#print axioms SOA.Solomonoff.Universal.isUniversalSemimeasure_M_singleton
