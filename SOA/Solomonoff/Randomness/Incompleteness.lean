import SOA.Solomonoff.Randomness.Omega

/-!
# Chaitin's incompleteness theorems

A recursively axiomatised theory is represented by the enumerable set of its theorems of a given
shape, and its soundness by the truth of those theorems. Nothing else about the theory is used.

## Main results

* `IsMLRandom.finite_determined_bits`: an enumerable set of true statements "bit `i` of `ω` is
  `b`" about a Martin-Löf random sequence `ω` concerns only finitely many positions `i`.
* `PrefixMachine.Optimal.finite_determined_bits_Omega`: **incompleteness for Ω**. A sound,
  recursively axiomatised theory determines only finitely many bits of the halting probability
  of an optimal prefix machine.
* `PrefixMachine.Optimal.exists_bound_of_sound`: **incompleteness for complexity**. A sound,
  recursively axiomatised theory proves "`K x > n`" only for `n` below a fixed bound.
* `tapeMeasure_setOf_forall_eq`: prescribing `k` bits has fair-coin probability `2⁻ᵏ`.

## References

* G. J. Chaitin, *The Limits of Mathematics*, arXiv:chao-dyn/9407003 (1994), opening summary.
* G. J. Chaitin, *The halting probability Omega: irreducible complexity in pure mathematics*,
  arXiv:math/0611740 (2006).
* A. Shen, V. A. Uspensky, N. Vereshchagin, *Kolmogorov Complexity and Algorithmic Randomness*,
  Mathematical Surveys and Monographs 220, AMS (2017), Introduction, "Gödel incompleteness
  theorem" (the complexity form, for plain complexity).

## Fidelity

* **Source.** Chaitin, *The Limits of Mathematics*: "The first of these theorems states that an
  `N`-bit formal axiomatic system cannot enable one to exhibit any specific object with
  program-size complexity greater than `N + c`. The second of these theorems states that an
  `N`-bit formal axiomatic system cannot enable one to determine more than `N + c'` scattered
  bits of the halting probability `Ω`."
* **Proved.** The qualitative forms: for each sound enumerable theory there is *some* bound, on
  the complexity it can certify (`exists_bound_of_sound`, for prefix complexity on any optimal
  machine and objects of any type) and on the number of bits of `Ω` it can determine
  (`finite_determined_bits_Omega`). The second is proved for every Martin-Löf random sequence,
  by the measure argument: the sequences agreeing with the first `n` facts the theory proves form
  an effectively open set of measure `2⁻ⁿ`.
* **Quantitative forms.** The quantitative form for bits, with bound `K(t) + c` for a program `t`
  enumerating the theory and `c` independent of `t`, is
  `PrefixMachine.Optimal.card_determined_bits_Omega_le` (and, for every random sequence,
  `IsMLRandom.exists_card_determined_le_KP`) in `SOA.Solomonoff.Randomness.QuantIncompleteness`.
  The quantitative form for complexity (`N + c`) is **not proved**: it needs the search to be
  uniform in a program for the theory.
* **Negative tests.** Randomness cannot be dropped from the first result: all bits of the
  constant sequence are determined by an enumerable sound set of facts
  (`infinite_determined_bits_const`). Optimality cannot be dropped from the complexity form: on
  the one-program machine the statements "`K x > n`" for `x ≠ []` are all true
  (`not_exists_bound_pure`).
* **Non-vacuity.** Both theorems have sound, enumerable, non-empty sets of facts about an optimal
  machine (`exists_sound_bit_fact`, `exists_sound_complexity_fact`).
-/

open MeasureTheory Set InformationTheory Encodable
open scoped ENNReal

namespace SOA.Solomonoff

/-! ### Finitely many prescribed bits -/

/-- The sequences with prescribed bits at the positions of a finite set `P` have fair-coin
measure `2^{-|P|}`. -/
theorem tapeMeasure_setOf_forall_eq (P : Finset ℕ) (f : ℕ → Bool) :
    tapeMeasure {ω : Tape | ∀ i ∈ P, ω i = f i} = 2⁻¹ ^ P.card := by
  have h : {ω : Tape | ∀ i ∈ P, ω i = f i} = Set.pi (P : Set ℕ) fun i => {f i} := by
    ext ω; simp [Set.pi]
  have key := Measure.infinitePi_pi (μ := fun _ : ℕ => coin) (s := P) (t := fun i => {f i})
    fun _ _ => measurableSet_singleton _
  rw [h, tapeMeasure, key]
  simp [coin_singleton]

theorem sum_map_range_cond (p : ℕ → Bool) (s : ℕ) :
    ((List.range s).map fun i => bif p i then 1 else 0).sum =
      ((Finset.range s).filter fun i => p i = true).card := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    rcases h : p s with - | -
    · simp [h]
    · simp [h, Finset.card_insert_of_notMem]

/-! ### The test of an enumerable set of facts about bits -/

section Facts

variable {R : ℕ × Bool → Prop} (hR : REPred R)

/-- By stage `s`, some fact about bit `i` has been enumerated. -/
noncomputable def factAt (s i : ℕ) : Bool := reStage hR s (i, false) || reStage hR s (i, true)

/-- The number of positions below `s` about which a fact has been enumerated by stage `s`. -/
noncomputable def factCount (s : ℕ) : ℕ :=
  ((List.range s).map fun i => bif factAt hR s i then 1 else 0).sum

/-- The word `τ` agrees with every fact about a position below `s` enumerated by stage `s`. -/
noncomputable def factSat (s : ℕ) (τ : List Bool) : Bool :=
  (List.range s).all fun i =>
    (!reStage hR s (i, false) || !τ.getI i) && (!reStage hR s (i, true) || τ.getI i)

/-- Level `n` of the test: `|τ|` is the first stage with facts about at least `n` positions, and
`τ` agrees with all the facts of that stage. -/
noncomputable def factLevel (n : ℕ) (τ : List Bool) : Bool :=
  decide (n ≤ factCount hR τ.length) &&
    ((List.range τ.length).all fun j => decide (factCount hR j < n)) && factSat hR τ.length τ

theorem primrec_factAt : Primrec₂ (factAt hR) :=
  Primrec.or.comp
    ((primrec_reStage hR).comp Primrec.fst (Primrec.snd.pair (Primrec.const false)))
    ((primrec_reStage hR).comp Primrec.fst (Primrec.snd.pair (Primrec.const true)))

theorem primrec_factCount : Primrec (factCount hR) :=
  Primrec.list_sum (Primrec.list_map Primrec.list_range
    (Primrec.cond (primrec_factAt hR) (Primrec.const 1) (Primrec.const 0)).to₂)

theorem primrec_factSat : Primrec₂ (factSat hR) := by
  have hst : ∀ b : Bool, Primrec fun a : (ℕ × List Bool) × ℕ => reStage hR a.1.1 (a.2, b) :=
    fun b => (primrec_reStage hR).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.pair (Primrec.const b))
  have hget : Primrec fun a : (ℕ × List Bool) × ℕ => a.1.2.getI a.2 :=
    Primrec.list_getI.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  refine Primrec.list_all (f := fun a : ℕ × List Bool => List.range a.1)
    (p := fun a i => (!reStage hR a.1 (i, false) || !a.2.getI i) &&
      (!reStage hR a.1 (i, true) || a.2.getI i))
    (Primrec.list_range.comp Primrec.fst) ?_
  exact (Primrec.and.comp
    (Primrec.or.comp (Primrec.not.comp (hst false)) (Primrec.not.comp hget))
    (Primrec.or.comp (Primrec.not.comp (hst true)) hget)).to₂

theorem primrec_factLevel : Primrec₂ (factLevel hR) := by
  have hlen : Primrec fun a : ℕ × List Bool => a.2.length := Primrec.list_length.comp Primrec.snd
  refine Primrec.and.comp (Primrec.and.comp
    (Primrec.nat_le.decide.comp Primrec.fst ((primrec_factCount hR).comp hlen)) ?_)
    ((primrec_factSat hR).comp hlen Primrec.snd)
  refine Primrec.list_all (f := fun a : ℕ × List Bool => List.range a.2.length)
    (p := fun a j => decide (factCount hR j < a.1)) (Primrec.list_range.comp hlen) ?_
  exact (Primrec.nat_lt.decide.comp ((primrec_factCount hR).comp Primrec.snd)
    (Primrec.fst.comp Primrec.fst)).to₂

theorem factCount_eq (s : ℕ) :
    factCount hR s = ((Finset.range s).filter fun i => factAt hR s i = true).card :=
  sum_map_range_cond _ s

theorem factLevel_iff {n : ℕ} {τ : List Bool} :
    factLevel hR n τ = true ↔ n ≤ factCount hR τ.length ∧
      (∀ j < τ.length, factCount hR j < n) ∧ factSat hR τ.length τ = true := by
  simp [factLevel, and_assoc]

theorem factSat_iff {s : ℕ} {τ : List Bool} :
    factSat hR s τ = true ↔ ∀ i < s, ∀ b, reStage hR s (i, b) = true → τ.getI i = b := by
  simp only [factSat, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  refine forall₂_congr fun i _ => ?_
  constructor
  · rintro ⟨h₁, h₂⟩ b hb
    rcases b with - | -
    · rcases h₁ with h | h
      · rw [h] at hb; exact absurd hb (by simp)
      · exact h
    · rcases h₂ with h | h
      · rw [h] at hb; exact absurd hb (by simp)
      · exact h
  · intro h
    refine ⟨?_, ?_⟩
    · rcases hs : reStage hR s (i, false) with - | -
      · exact .inl rfl
      · exact .inr (h false hs)
    · rcases hs : reStage hR s (i, true) with - | -
      · exact .inl rfl
      · exact .inr (h true hs)

/-- The open set of level `n` has measure at most `2⁻ⁿ`. -/
theorem tapeMeasure_cover_factLevel_le (n : ℕ) :
    tapeMeasure (cover {τ | factLevel hR n τ = true}) ≤ 2⁻¹ ^ n := by
  by_cases hne : ∃ τ₀, factLevel hR n τ₀ = true
  · obtain ⟨τ₀, hτ₀⟩ := hne
    obtain ⟨h₀n, h₀min, -⟩ := (factLevel_iff hR).1 hτ₀
    set s := τ₀.length with hs
    set P := (Finset.range s).filter fun i => factAt hR s i = true with hP
    have hlen : ∀ τ, factLevel hR n τ = true → τ.length = s := by
      intro τ hτ
      obtain ⟨hn, hmin, -⟩ := (factLevel_iff hR).1 hτ
      rcases lt_trichotomy τ.length s with h | h | h
      · exact absurd hn (not_le.2 (h₀min _ h))
      · exact h
      · exact absurd h₀n (not_le.2 (hmin _ h))
    have hsub : cover {τ | factLevel hR n τ = true} ⊆
        {ω : Tape | ∀ i ∈ P, ω i = reStage hR s (i, true)} := by
      intro ω hω
      obtain ⟨τ, hτ, hωτ⟩ := mem_cover.1 hω
      have hτs := hlen τ hτ
      have hsat := (factSat_iff hR).1 ((factLevel_iff hR).1 hτ).2.2
      rw [hτs] at hsat hωτ
      intro i hi
      obtain ⟨his, hfact⟩ := Finset.mem_filter.1 hi
      have his' : i < s := Finset.mem_range.1 his
      have hget : τ.getI i = ω i := by
        rw [← hωτ, List.getI_eq_getElem _ (by rw [Tape.length_take]; exact his'),
          Tape.getElem_take]
      rcases ht : reStage hR s (i, true) with - | -
      · have hf : reStage hR s (i, false) = true := by simpa [factAt, ht] using hfact
        rw [← hget]; exact hsat i his' false hf
      · rw [← hget]; exact hsat i his' true ht
    calc tapeMeasure (cover {τ | factLevel hR n τ = true})
        ≤ tapeMeasure {ω : Tape | ∀ i ∈ P, ω i = reStage hR s (i, true)} := measure_mono hsub
      _ = 2⁻¹ ^ P.card := tapeMeasure_setOf_forall_eq P _
      _ ≤ 2⁻¹ ^ n := pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two)
          (by rw [hP, ← factCount_eq]; exact h₀n)
  · have : {τ | factLevel hR n τ = true} = ∅ := by
      ext τ; simpa using fun h => hne ⟨τ, h⟩
    simp [this, cover]

/-- The Martin-Löf test of an enumerable set of facts about bits. -/
noncomputable def factTest : MLTest tapeMeasure where
  S n := {τ | factLevel hR n τ = true}
  re := by
    have hf : Computable₂ fun (a : ℕ × List Bool) (_ : ℕ) => factLevel hR a.1 a.2 :=
      ((primrec_factLevel hR).comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.fst)).to_comp.to₂
    exact (rePred_exists_nat hf).of_eq fun a => by simp
  measure_le := tapeMeasure_cover_factLevel_le hR

/-- A sequence about infinitely many of whose bits true facts are enumerated fails the test. -/
theorem mem_failSet_factTest {ω : Tape} (hsound : ∀ i b, R (i, b) → ω i = b)
    (hinf : {i | ∃ b, R (i, b)}.Infinite) : ω ∈ (factTest hR).failSet := by
  classical
  refine (MLTest.mem_failSet _).2 fun n => ?_
  have hex : ∃ s, n ≤ factCount hR s := by
    obtain ⟨F, hF, hcard⟩ := hinf.exists_subset_card_eq n
    have hstage : ∀ i ∈ F, ∃ s, reStage hR s (i, ω i) = true := by
      intro i hi
      obtain ⟨b, hb⟩ := hF hi
      exact exists_reStage (hsound i b hb ▸ hb)
    choose! st hst using hstage
    refine ⟨max (F.sup st) (F.sup id + 1), ?_⟩
    rw [factCount_eq, ← hcard]
    refine Finset.card_le_card fun i hi => ?_
    have h1 : i < max (F.sup st) (F.sup id + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) (le_max_right _ _)
    have h2 := reStage_mono (hp := hR)
      ((Finset.le_sup (f := st) hi).trans (le_max_left _ (F.sup id + 1))) (hst i hi)
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, ?_⟩
    rw [factAt]
    rcases hωi : ω i with - | - <;> simp [hωi] at h2 <;> simp [h2]
  refine mem_cover_iff_take.2 ⟨Nat.find hex, (factLevel_iff hR).2 ⟨?_, ?_, ?_⟩⟩
  · rw [Tape.length_take]; exact Nat.find_spec hex
  · intro j hj
    rw [Tape.length_take] at hj
    exact not_le.1 (Nat.find_min hex hj)
  · rw [Tape.length_take, factSat_iff]
    intro i hi b hb
    rw [List.getI_eq_getElem _ (by rw [Tape.length_take]; exact hi), Tape.getElem_take]
    exact hsound i b (of_reStage hb)

end Facts

/-- **Only finitely many bits of a random sequence can be determined effectively.** If `R` is an
enumerable set of statements "bit `i` of `ω` is `b`", all of them true of the Martin-Löf random
sequence `ω`, then `R` speaks about only finitely many positions. -/
theorem IsMLRandom.finite_determined_bits {ω : Tape} (hω : IsMLRandom tapeMeasure ω)
    {R : ℕ × Bool → Prop} (hR : REPred R) (hsound : ∀ i b, R (i, b) → ω i = b) :
    {i | ∃ b, R (i, b)}.Finite := by
  by_contra hinf
  exact hω (factTest hR) (mem_failSet_factTest hR hsound hinf)

/-- **Chaitin's incompleteness theorem for Ω.** Let `V` be an optimal prefix machine and `ω` a
binary expansion of its halting probability `Ω`. An enumerable set of true statements of the form
"bit `i` of `Ω` is `b`" (the theorems of that form of a sound, recursively axiomatised theory)
determines only finitely many bits of `Ω`. -/
theorem PrefixMachine.Optimal.finite_determined_bits_Omega {V : PrefixMachine (List Bool)}
    (hV : V.Optimal) {ω : Tape} (hω : binVal ω = V.Omega) {R : ℕ × Bool → Prop} (hR : REPred R)
    (hsound : ∀ i b, R (i, b) → ω i = b) : {i | ∃ b, R (i, b)}.Finite :=
  (hV.isMLRandom_of_binVal_eq_Omega hω).finite_determined_bits hR hsound

/-! ### Chaitin's incompleteness theorem for complexity -/

section Complexity

variable {α : Type} [Primcodable α]

theorem le_add_of_inv_two_pow_le {j c : ℕ} {k : ℕ∞}
    (h : (2⁻¹ : ℝ≥0∞) ^ j ≤ 2 ^ c * twoPowNeg k) : k ≤ j + c := by
  induction k using ENat.recTopCoe with
  | top => simp [twoPowNeg_top] at h
  | coe i =>
    rw [twoPowNeg_coe] at h
    exact (twoPowNeg_le_two_pow_mul_iff (k := (j : ℕ∞))).1 (by rwa [twoPowNeg_coe])

/-- Numbers have prefix complexity at most their value, up to a constant (a crude bound from the
coding theorem for the weights `2^{-(m+1)}`). -/
theorem PrefixMachine.Optimal.KP_nat_le_succ_add {W : PrefixMachine ℕ} (hW : W.Optimal) :
    ∃ c : ℕ, ∀ m : ℕ, W.KP m ≤ (m + 1 : ℕ) + c := by
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hq : Computable₂ fun (m : ℕ) (_ : ℕ) => ((1 : ℕ), 2 ^ (m + 1)) :=
    ((Primrec.const 1).pair (hpow.comp (Primrec.const 2)
      (Primrec.succ.comp Primrec.fst))).to_comp.to₂
  have hlsc : LowerSemicomputable fun m : ℕ => (2⁻¹ : ℝ≥0∞) ^ (m + 1) := by
    refine ⟨_, hq, fun m => monotone_const, fun m => ?_⟩
    change (2⁻¹ : ℝ≥0∞) ^ (m + 1) = _
    rw [iSup_const, ← ENNReal.inv_pow]; simp
  obtain ⟨c, hc⟩ := hW.le_twoPowNeg_KP hlsc tsum_inv_two_pow_succ.le
  exact ⟨c, fun m => le_add_of_inv_two_pow_le (hc m)⟩

variable {R : ℕ × α → Prop} (hR : REPred R)

/-- Candidate `k = ⟨s, e⟩` of the search for a statement `R (n, x)` with `2 * m ≤ n`: if `e`
codes such a pair that has been enumerated by stage `s`, the object `x`. -/
noncomputable def recordSearch (m k : ℕ) : Option α :=
  (decode (α := ℕ × α) k.unpair.2).bind fun a =>
    bif decide (2 * m ≤ a.1) && reStage hR k.unpair.1 a then some a.2 else none

theorem primrec_recordSearch : Primrec₂ (recordSearch hR) := by
  refine Primrec.option_bind
    (Primrec.decode.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))) ?_
  exact (Primrec.cond
    (Primrec.and.comp
      (Primrec.nat_le.decide.comp (Primrec.nat_double.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd))
      ((primrec_reStage hR).comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd))
    (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const none)).to₂

theorem of_recordSearch {m k : ℕ} {y : α} (h : recordSearch hR m k = some y) :
    ∃ n, 2 * m ≤ n ∧ R (n, y) := by
  rw [recordSearch, Option.bind_eq_some_iff] at h
  obtain ⟨⟨n, x⟩, -, ha⟩ := h
  rcases hc : decide (2 * m ≤ n) && reStage hR k.unpair.1 (n, x) with - | -
  · simp [hc] at ha
  · simp only [hc, Bool.cond_true, Option.some.injEq] at ha
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨n, hc.1, ha ▸ of_reStage hc.2⟩

theorem exists_recordSearch {m n : ℕ} {x : α} (hn : 2 * m ≤ n) (h : R (n, x)) :
    ∃ k, recordSearch hR m k = some x := by
  obtain ⟨s, hs⟩ := exists_reStage (hp := hR) h
  refine ⟨Nat.pair s (encode (n, x)), ?_⟩
  simp [recordSearch, hs, hn]

include hR in
/-- **Chaitin's incompleteness theorem.** Let `V` be an optimal prefix machine. An enumerable
set of true statements of the form "`K x > n`" (the theorems of that form of a sound,
recursively axiomatised theory) proves lower bounds only below some fixed `N`. -/
theorem PrefixMachine.Optimal.exists_bound_of_sound {V : PrefixMachine α} (hV : V.Optimal)
    (hsound : ∀ n x, R (n, x) → (n : ℕ∞) < V.KP x) : ∃ N : ℕ, ∀ n x, R (n, x) → n < N := by
  by_contra hunb
  push Not at hunb
  have hF : Partrec fun m : ℕ => Nat.rfindOpt (recordSearch hR m) :=
    Partrec.rfindOpt (primrec_recordSearch hR).to_comp
  obtain ⟨W, hW⟩ := PrefixMachine.exists_optimal ℕ
  obtain ⟨c, hc⟩ := hV.KP_le_of_partrec (V := W) hF
  obtain ⟨c', hc'⟩ := hW.KP_nat_le_succ_add
  obtain ⟨n, x, hRx, hn⟩ := hunb (2 * (c + c' + 1))
  obtain ⟨k, hk⟩ := exists_recordSearch hR hn hRx
  have hdom : (Nat.rfindOpt (recordSearch hR (c + c' + 1))).Dom :=
    Nat.rfindOpt_dom.2 ⟨k, x, hk⟩
  obtain ⟨k', hk'⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  obtain ⟨n', hn', hR'⟩ := of_recordSearch hR hk'
  have h1 := hsound n' _ hR'
  have h2 := hc (c + c' + 1) _ (Part.get_mem hdom)
  have h3 : (n' : ℕ∞) < ((c + c' + 1 + 1 + c' + c : ℕ) : ℕ∞) := by
    refine h1.trans_le (h2.trans ?_)
    push_cast
    exact add_le_add_left (by simpa using hc' (c + c' + 1)) _
  have := Nat.cast_lt.1 h3
  omega

end Complexity

/-! ### Negative tests and non-vacuity -/

/-- A decidable predicate, given by a computable test, is enumerable. -/
theorem rePred_of_computable {β : Type} [Primcodable β] {f : β → Bool} (hf : Computable f) :
    REPred fun b => f b = true :=
  (rePred_exists_nat (f := fun b _ => f b) (hf.comp Computable.fst).to₂).of_eq fun b => by simp

/-- **Randomness cannot be dropped**: every bit of the constant sequence is determined by an
enumerable set of true facts. -/
theorem infinite_determined_bits_const :
    ∃ R : ℕ × Bool → Prop, REPred R ∧ (∀ i b, R (i, b) → (fun _ => false : Tape) i = b) ∧
      {i | ∃ b, R (i, b)}.Infinite := by
  refine ⟨fun a => (!a.2) = true, rePred_of_computable (Primrec.not.comp Primrec.snd).to_comp,
    fun i b h => by simpa using h.symm, ?_⟩
  have : {i : ℕ | ∃ b : Bool, (!b) = true} = univ := eq_univ_of_forall fun i => ⟨false, rfl⟩
  rw [this]
  exact infinite_univ

/-- **Non-vacuity** of the incompleteness theorem for Ω: there are an optimal machine, a binary
expansion of its halting probability, and a non-empty enumerable set of true facts about its
bits. -/
theorem exists_sound_bit_fact :
    ∃ (V : PrefixMachine (List Bool)) (ω : Tape) (R : ℕ × Bool → Prop),
      V.Optimal ∧ binVal ω = V.Omega ∧ REPred R ∧ (∀ i b, R (i, b) → ω i = b) ∧
        {i | ∃ b, R (i, b)}.Nonempty := by
  obtain ⟨V, ω, hV, hω, -⟩ := exists_isMLRandom_binVal_eq_Omega
  refine ⟨V, ω, fun a => decide (a = (0, ω 0)) = true, hV, hω,
    rePred_of_computable (Primrec.eq.decide.comp Primrec.id (Primrec.const _)).to_comp, ?_,
    ⟨0, ω 0, by simp⟩⟩
  intro i b h
  simp only [decide_eq_true_eq, Prod.mk.injEq] at h
  rw [h.1, h.2]

/-- **Optimality cannot be dropped** from the complexity form: on the machine whose only program
is the empty one, with output `[]`, the statements "`K x > n`" with `x ≠ []` are all true, and
form a decidable set with unbounded `n`. -/
theorem not_exists_bound_pure :
    ∃ R : ℕ × List Bool → Prop, REPred R ∧
      (∀ n x, R (n, x) → (n : ℕ∞) < (PrefixMachine.pure ([] : List Bool)).KP x) ∧
      ¬∃ N : ℕ, ∀ n x, R (n, x) → n < N := by
  refine ⟨fun a => (!decide (a.2 = [])) = true, rePred_of_computable
    (Primrec.not.comp (Primrec.eq.decide.comp Primrec.snd (Primrec.const []))).to_comp,
    fun n x h => ?_, fun ⟨N, hN⟩ => ?_⟩
  · rw [PrefixMachine.KP_pure_of_ne (by simpa using h)]
    exact ENat.natCast_lt_top n
  · exact lt_irrefl N (hN N [true] (by simp))

/-- **Non-vacuity** of the complexity form: there are an optimal machine and a non-empty
enumerable set of true statements "`K x > n`" about it. -/
theorem exists_sound_complexity_fact :
    ∃ (V : PrefixMachine (List Bool)) (R : ℕ × List Bool → Prop),
      V.Optimal ∧ REPred R ∧ (∀ n x, R (n, x) → (n : ℕ∞) < V.KP x) ∧ ∃ a, R a := by
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal (List Bool)
  have hex : ∃ x : List Bool, V.KP x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hmem : ∀ x : List Bool, x ∈ V.run [] := by
      intro x
      obtain ⟨q, hq, hql⟩ := V.exists_eq_KP (by rw [hall x]; simp)
      rw [hall x] at hql
      have : q = [] := List.length_eq_zero_iff.1 (by exact_mod_cast hql)
      rwa [this] at hq
    exact absurd (Part.mem_unique (hmem []) (hmem [true])) (by simp)
  obtain ⟨x₁, hx₁⟩ := hex
  refine ⟨V, fun a => decide (a = (0, x₁)) = true, hV,
    rePred_of_computable (Primrec.eq.decide.comp Primrec.id (Primrec.const _)).to_comp, ?_,
    ⟨(0, x₁), by simp⟩⟩
  intro n x h
  simp only [decide_eq_true_eq, Prod.mk.injEq] at h
  rw [h.1, h.2]
  exact pos_iff_ne_zero.2 hx₁

end SOA.Solomonoff

#print axioms SOA.Solomonoff.IsMLRandom.finite_determined_bits
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.finite_determined_bits_Omega
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.exists_bound_of_sound
