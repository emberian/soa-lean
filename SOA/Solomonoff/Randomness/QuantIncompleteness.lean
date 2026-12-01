import SOA.Solomonoff.Randomness.Incompleteness

/-!
# Chaitin's incompleteness theorem for Ω, quantitative form

`SOA.Solomonoff.Randomness.Incompleteness` proves that each sound, recursively axiomatised theory
determines only finitely many bits of a Martin-Löf random sequence. Chaitin's theorem is
quantitative: a theory of complexity `k` determines at most `k + O(1)` bits of Ω, with a constant
that does not depend on the theory. This file proves that form, for every random sequence.

Theories are indexed by `e : β` and given by a uniformly enumerable relation `R (e, (i, b))`,
"theory `e` proves that bit `i` is `b`"; the complexity of a theory is the prefix complexity of
its index on a prefix machine `V`. With `β = Nat.Partrec.Code` and `R` the halting relation this
covers every recursively axiomatised theory (`PrefixMachine.Optimal.card_determined_bits_Omega_le`).

## Main results

* `IsMLRandom.exists_card_determined_le_KP`: for a Martin-Löf random `ω`, a uniformly enumerable
  family of theories `R` and any prefix machine `V`, there is `c` such that every theory `e` all
  of whose statements are true of `ω` determines at most `K_V(e) + c` bits of `ω`.
* `PrefixMachine.Optimal.card_determined_bits_Omega_le`: **Chaitin's theorem**: a sound theory,
  given as a program `t` enumerating statements "bit `i` of Ω is `b`", determines at most
  `K(t) + c` bits of Ω, for a constant `c` independent of `t`.
* `not_exists_card_determined_le_KP_const`: the negative test (randomness is needed).

## References

* G. J. Chaitin, *The Limits of Mathematics*, arXiv:chao-dyn/9407003 (1994), opening summary.
* G. J. Chaitin, *The halting probability Omega: irreducible complexity in pure mathematics*,
  arXiv:math/0611740 (2006).

## Fidelity

* **Source.** Chaitin, *The Limits of Mathematics*: "an `N`-bit formal axiomatic system cannot
  enable one to determine more than `N + c'` scattered bits of the halting probability `Ω`."
* **Proved.** That statement with "`N`-bit" read as "prefix complexity `N` of a program
  enumerating the theorems of the form 'bit `i` of Ω is `b`'", for Ω the halting probability of
  an optimal prefix machine and complexity on any optimal prefix machine for codes; more
  generally for every Martin-Löf random sequence, every uniformly enumerable family of theories
  and every prefix machine measuring the theories. The proof is the measure argument made
  uniform: the sequences agreeing with the first `K(e) + d` facts of theory `e`, over all `e`,
  form an effectively open set of measure at most `2^{-d}` by Kraft's inequality for `V`.
* **Excluded.** Statements other than bit values, and theories that are not sound (`R` is only
  assumed true of `ω` for the theory in question, not for all theories).
* **Negative test.** Randomness cannot be dropped: for the constant sequence `0 0 0 …` one theory
  of fixed complexity determines every bit (`not_exists_card_determined_le_KP_const`).
* **Non-vacuity.** The hypotheses are met by every optimal prefix machine's Ω
  (`exists_isMLRandom_binVal_eq_Omega`), and the bound is about genuine theories: the theory
  of the constant sequence is sound for it.
-/

open MeasureTheory Set InformationTheory Encodable
open scoped ENNReal

namespace SOA.Solomonoff

namespace UniformFacts

variable {β : Type} [Primcodable β] (st : β → ℕ → ℕ × Bool → Bool)

/-- By stage `s`, theory `e` has said something about bit `i`. -/
def factAt (e : β) (s i : ℕ) : Bool := st e s (i, false) || st e s (i, true)

/-- The number of positions below `s` about which theory `e` has spoken by stage `s`. -/
def factCount (e : β) (s : ℕ) : ℕ :=
  ((List.range s).map fun i => bif factAt st e s i then 1 else 0).sum

/-- `τ` agrees with every statement of theory `e` about a position below `s` by stage `s`. -/
def factSat (e : β) (s : ℕ) (τ : List Bool) : Bool :=
  (List.range s).all fun i =>
    (!st e s (i, false) || !τ.getI i) && (!st e s (i, true) || τ.getI i)

/-- Level `n` for theory `e`: `|τ|` is the first stage at which `e` has spoken about at least `n`
positions, and `τ` agrees with what it has said. -/
def factLevel (e : β) (n : ℕ) (τ : List Bool) : Bool :=
  decide (n ≤ factCount st e τ.length) &&
    ((List.range τ.length).all fun j => decide (factCount st e j < n)) &&
      factSat st e τ.length τ

omit [Primcodable β] in
theorem factCount_eq (e : β) (s : ℕ) :
    factCount st e s = ((Finset.range s).filter fun i => factAt st e s i = true).card :=
  sum_map_range_cond _ s

omit [Primcodable β] in
theorem factLevel_iff {e : β} {n : ℕ} {τ : List Bool} :
    factLevel st e n τ = true ↔ n ≤ factCount st e τ.length ∧
      (∀ j < τ.length, factCount st e j < n) ∧ factSat st e τ.length τ = true := by
  simp [factLevel, and_assoc]

omit [Primcodable β] in
theorem factSat_iff {e : β} {s : ℕ} {τ : List Bool} :
    factSat st e s τ = true ↔ ∀ i < s, ∀ b, st e s (i, b) = true → τ.getI i = b := by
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
    · rcases hs : st e s (i, false) with - | -
      · exact .inl rfl
      · exact .inr (h false hs)
    · rcases hs : st e s (i, true) with - | -
      · exact .inl rfl
      · exact .inr (h true hs)

omit [Primcodable β] in
/-- The open set of level `n` of theory `e` has measure at most `2⁻ⁿ`. -/
theorem tapeMeasure_cover_factLevel_le (e : β) (n : ℕ) :
    tapeMeasure (cover {τ | factLevel st e n τ = true}) ≤ 2⁻¹ ^ n := by
  by_cases hne : ∃ τ₀, factLevel st e n τ₀ = true
  · obtain ⟨τ₀, hτ₀⟩ := hne
    obtain ⟨h₀n, h₀min, -⟩ := (factLevel_iff st).1 hτ₀
    set s := τ₀.length with hs
    set P := (Finset.range s).filter fun i => factAt st e s i = true with hP
    have hlen : ∀ τ, factLevel st e n τ = true → τ.length = s := by
      intro τ hτ
      obtain ⟨hn, hmin, -⟩ := (factLevel_iff st).1 hτ
      rcases lt_trichotomy τ.length s with h | h | h
      · exact absurd hn (not_le.2 (h₀min _ h))
      · exact h
      · exact absurd h₀n (not_le.2 (hmin _ h))
    have hsub : cover {τ | factLevel st e n τ = true} ⊆
        {ω : Tape | ∀ i ∈ P, ω i = st e s (i, true)} := by
      intro ω hω
      obtain ⟨τ, hτ, hωτ⟩ := mem_cover.1 hω
      have hτs := hlen τ hτ
      have hsat := (factSat_iff st).1 ((factLevel_iff st).1 hτ).2.2
      rw [hτs] at hsat hωτ
      intro i hi
      obtain ⟨his, hfact⟩ := Finset.mem_filter.1 hi
      have his' : i < s := Finset.mem_range.1 his
      have hget : τ.getI i = ω i := by
        rw [← hωτ, List.getI_eq_getElem _ (by rw [Tape.length_take]; exact his'),
          Tape.getElem_take]
      rcases ht : st e s (i, true) with - | -
      · have hf : st e s (i, false) = true := by simpa [factAt, ht] using hfact
        rw [← hget]; exact hsat i his' false hf
      · rw [← hget]; exact hsat i his' true ht
    calc tapeMeasure (cover {τ | factLevel st e n τ = true})
        ≤ tapeMeasure {ω : Tape | ∀ i ∈ P, ω i = st e s (i, true)} := measure_mono hsub
      _ = 2⁻¹ ^ P.card := tapeMeasure_setOf_forall_eq P _
      _ ≤ 2⁻¹ ^ n := pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two)
          (by rw [hP, ← factCount_eq]; exact h₀n)
  · have : {τ | factLevel st e n τ = true} = ∅ := by
      ext τ; simpa using fun h => hne ⟨τ, h⟩
    simp [this, cover]

omit [Primcodable β] in
/-- A sequence of which theory `e` truthfully determines at least `n` bits is in the open set of
level `n`. -/
theorem mem_cover_factLevel {e : β} {ω : Tape}
    (hmono : ∀ {s s' f}, s ≤ s' → st e s f = true → st e s' f = true)
    (hsound : ∀ s i b, st e s (i, b) = true → ω i = b) {F : Finset ℕ}
    (hF : ∀ i ∈ F, ∃ s b, st e s (i, b) = true) {n : ℕ} (hn : n ≤ F.card) :
    ω ∈ cover {τ | factLevel st e n τ = true} := by
  classical
  have hex : ∃ s, n ≤ factCount st e s := by
    have hstage : ∀ i ∈ F, ∃ s, st e s (i, ω i) = true := by
      intro i hi
      obtain ⟨s, b, hb⟩ := hF i hi
      exact ⟨s, hsound s i b hb ▸ hb⟩
    choose! sf hsf using hstage
    refine ⟨max (F.sup sf) (F.sup id + 1), hn.trans ?_⟩
    rw [factCount_eq]
    refine Finset.card_le_card fun i hi => ?_
    have h1 : i < max (F.sup sf) (F.sup id + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) (le_max_right _ _)
    have h2 := hmono ((Finset.le_sup (f := sf) hi).trans (le_max_left _ (F.sup id + 1)))
      (hsf i hi)
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, ?_⟩
    rw [factAt]
    rcases hωi : ω i with - | - <;> simp [hωi] at h2 <;> simp [h2]
  refine mem_cover_iff_take.2 ⟨Nat.find hex, (factLevel_iff st).2 ⟨?_, ?_, ?_⟩⟩
  · rw [Tape.length_take]; exact Nat.find_spec hex
  · intro j hj
    rw [Tape.length_take] at hj
    exact not_le.1 (Nat.find_min hex hj)
  · rw [Tape.length_take, factSat_iff]
    intro i hi b hb
    rw [List.getI_eq_getElem _ (by rw [Tape.length_take]; exact hi), Tape.getElem_take]
    exact hsound _ i b hb

variable {st}

theorem primrec_factLevel (hst : Primrec fun a : β × ℕ × (ℕ × Bool) => st a.1 a.2.1 a.2.2) :
    Primrec fun a : β × ℕ × List Bool => factLevel st a.1 a.2.1 a.2.2 := by
  have hst' : ∀ {σ : Type} [Primcodable σ] {e : σ → β} {s : σ → ℕ} {f : σ → ℕ × Bool},
      Primrec e → Primrec s → Primrec f → Primrec fun x => st (e x) (s x) (f x) :=
    fun he hs hf => hst.comp (he.pair (hs.pair hf))
  have hcount : Primrec₂ fun (e : β) (s : ℕ) => factCount st e s := by
    refine Primrec.list_sum (Primrec.list_map (Primrec.list_range.comp Primrec.snd) ?_)
    exact (Primrec.cond (Primrec.or.comp
      (hst' (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.pair (Primrec.const false)))
      (hst' (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.pair (Primrec.const true))))
      (Primrec.const 1) (Primrec.const 0)).to₂
  have hsat : Primrec fun a : β × ℕ × List Bool => factSat st a.1 a.2.2.length a.2.2 := by
    have hlen : Primrec fun a : β × ℕ × List Bool => a.2.2.length :=
      Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
    refine Primrec.list_all (f := fun a : β × ℕ × List Bool => List.range a.2.2.length)
      (p := fun a i => (!st a.1 a.2.2.length (i, false) || !a.2.2.getI i) &&
        (!st a.1 a.2.2.length (i, true) || a.2.2.getI i))
      (Primrec.list_range.comp hlen) ?_
    have hget : Primrec fun x : (β × ℕ × List Bool) × ℕ => x.1.2.2.getI x.2 :=
      Primrec.list_getI.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
    have hs : ∀ b : Bool, Primrec fun x : (β × ℕ × List Bool) × ℕ =>
        st x.1.1 x.1.2.2.length (x.2, b) := fun b =>
      hst' (Primrec.fst.comp Primrec.fst) (hlen.comp Primrec.fst)
        (Primrec.snd.pair (Primrec.const b))
    exact (Primrec.and.comp
      (Primrec.or.comp (Primrec.not.comp (hs false)) (Primrec.not.comp hget))
      (Primrec.or.comp (Primrec.not.comp (hs true)) hget)).to₂
  have hlen : Primrec fun a : β × ℕ × List Bool => a.2.2.length :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
  refine Primrec.and.comp (Primrec.and.comp
    (Primrec.nat_le.decide.comp (Primrec.fst.comp Primrec.snd) (hcount.comp Primrec.fst hlen))
    ?_) hsat
  refine Primrec.list_all (f := fun a : β × ℕ × List Bool => List.range a.2.2.length)
    (p := fun a j => decide (factCount st a.1 j < a.2.1)) (Primrec.list_range.comp hlen) ?_
  exact (Primrec.nat_lt.decide.comp (hcount.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to₂

end UniformFacts

/-! ### The uniform test -/

section Uniform

variable {β : Type} [Primcodable β] {R : β × (ℕ × Bool) → Prop} (hR : REPred R)
  (V : PrefixMachine β)

/-- The uniform stages of the family of theories. -/
noncomputable def theoryStage (e : β) (s : ℕ) (f : ℕ × Bool) : Bool := reStage hR s (e, f)

/-- Candidate `k = ⟨q, s⟩` for level `d` of the uniform test: if `V` has output `e` on `q`
within `s` steps, test `τ` at level `|q| + d` of theory `e`. -/
noncomputable def chaitinCand (a : ℕ × List Bool) (k : ℕ) : Bool :=
  (decode (α := List Bool) k.unpair.1).elim false fun q =>
    (stageEval V.comp k.unpair.2 q).elim false fun e =>
      UniformFacts.factLevel (theoryStage hR) e (q.length + a.1) a.2

/-- Level `d` of the uniform test: the words at level `|q| + d` of the theory `V(q)`, over all
programs `q` of `V`. -/
def chaitinSet (d : ℕ) : Set (List Bool) :=
  {τ | ∃ q e, e ∈ V.run q ∧ UniformFacts.factLevel (theoryStage hR) e (q.length + d) τ = true}

theorem chaitinCand_iff {a : ℕ × List Bool} :
    (∃ k, chaitinCand hR V a k = true) ↔ a.2 ∈ chaitinSet hR V a.1 := by
  constructor
  · rintro ⟨k, hk⟩
    unfold chaitinCand at hk
    rcases hq : decode (α := List Bool) k.unpair.1 with - | q
    · simp [hq] at hk
    rw [hq, Option.elim_some] at hk
    rcases he : stageEval V.comp k.unpair.2 q with - | e
    · simp [he] at hk
    rw [he, Option.elim_some] at hk
    exact ⟨q, e, stageEval_sound he, hk⟩
  · rintro ⟨q, e, he, hlev⟩
    obtain ⟨s, hs⟩ := stageEval_complete (hf := V.comp) he
    refine ⟨Nat.pair (encode q) s, ?_⟩
    simp only [chaitinCand, Nat.unpair_pair, encodek, Option.elim_some, hs]
    exact hlev

theorem primrec_chaitinCand : Primrec₂ (chaitinCand hR V) := by
  have hst : Primrec fun a : β × ℕ × (ℕ × Bool) => theoryStage hR a.1 a.2.1 a.2.2 :=
    (primrec_reStage hR).comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))
  have hlev := UniformFacts.primrec_factLevel hst
  have hinner : Primrec₂ fun (x : (ℕ × List Bool) × ℕ) (q : List Bool) =>
      (stageEval V.comp x.2.unpair.2 q).elim false fun e =>
        UniformFacts.factLevel (theoryStage hR) e (q.length + x.1.1) x.1.2 :=
    (Primrec.option_casesOn ((primrec_stageEval V.comp).comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd)
      (Primrec.const false)
      (hlev.comp (Primrec.snd.pair ((Primrec.nat_add.comp
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))).to₂).of_eq
      fun p => by cases h : stageEval V.comp p.1.2.unpair.2 p.2 <;> simp [h]
  exact (Primrec.option_casesOn (Primrec.decode.comp (Primrec.fst.comp
    (Primrec.unpair.comp Primrec.snd))) (Primrec.const false) hinner).of_eq
    fun p => by cases h : decode (α := List Bool) p.2.unpair.1 <;> simp [chaitinCand, h]

theorem tapeMeasure_cover_chaitinSet_le (d : ℕ) :
    tapeMeasure (cover (chaitinSet hR V d)) ≤ 2⁻¹ ^ d := by
  classical
  let A : List Bool → Set Tape := fun q =>
    if h : (V.run q).Dom then
      cover {τ | UniformFacts.factLevel (theoryStage hR) ((V.run q).get h) (q.length + d) τ = true}
    else ∅
  have hsub : cover (chaitinSet hR V d) ⊆ ⋃ q, A q := by
    intro ω hω
    obtain ⟨τ, ⟨q, e, he, hlev⟩, hωτ⟩ := mem_cover.1 hω
    have hdom : (V.run q).Dom := Part.dom_iff_mem.2 ⟨e, he⟩
    refine mem_iUnion.2 ⟨q, ?_⟩
    simp only [A, hdom, ↓reduceDIte, Part.get_eq_of_mem he hdom]
    exact mem_cover.2 ⟨τ, hlev, hωτ⟩
  have hA : ∀ q, tapeMeasure (A q) ≤
      2⁻¹ ^ d * (if (V.run q).Dom then (2⁻¹ : ℝ≥0∞) ^ q.length else 0) := by
    intro q
    by_cases hdom : (V.run q).Dom
    · simp only [A, hdom, ↓reduceDIte, ↓reduceIte]
      rw [← pow_add, add_comm]
      exact UniformFacts.tapeMeasure_cover_factLevel_le _ _ _
    · simp [A, hdom]
  calc tapeMeasure (cover (chaitinSet hR V d)) ≤ tapeMeasure (⋃ q, A q) := measure_mono hsub
    _ ≤ ∑' q, tapeMeasure (A q) := measure_iUnion_le _
    _ ≤ ∑' q, 2⁻¹ ^ d * (if (V.run q).Dom then (2⁻¹ : ℝ≥0∞) ^ q.length else 0) :=
        tsum_le_tsum hA
    _ = 2⁻¹ ^ d * V.Omega := by rw [ENNReal.tsum_mul_left, PrefixMachine.Omega]
    _ ≤ 2⁻¹ ^ d := mul_le_of_le_one_right' V.Omega_le_one

/-- **The uniform Chaitin test**: level `d` collects, over all programs `q` of `V`, the sequences
agreeing with the first `|q| + d` bits determined by the theory `V(q)`. -/
noncomputable def chaitinTest : MLTest tapeMeasure where
  S := chaitinSet hR V
  re := by
    have hf : Computable₂ fun (a : ℕ × List Bool) (k : ℕ) => chaitinCand hR V a k :=
      (primrec_chaitinCand hR V).to_comp
    exact (rePred_exists_nat hf).of_eq fun a => chaitinCand_iff hR V
  measure_le := tapeMeasure_cover_chaitinSet_le hR V

include hR in
/-- **Quantitative incompleteness for random sequences.** Let `ω` be Martin-Löf random, `R` a
uniformly enumerable family of theories about the bits of sequences (`R (e, (i, b))`: "theory
`e` proves that bit `i` is `b`") and `V` a prefix machine. There is `c` such that every theory `e`
all of whose statements are true of `ω` determines at most `K_V(e) + c` bits of `ω`. -/
theorem IsMLRandom.exists_card_determined_le_KP {ω : Tape} (hω : IsMLRandom tapeMeasure ω) :
    ∃ c : ℕ, ∀ e : β, (∀ i b, R (e, (i, b)) → ω i = b) →
      ∀ F : Finset ℕ, (∀ i ∈ F, ∃ b, R (e, (i, b))) → (F.card : ℕ∞) ≤ V.KP e + c := by
  have hfail := hω (chaitinTest hR V)
  rw [MLTest.mem_failSet] at hfail
  push Not at hfail
  obtain ⟨d, hd⟩ := hfail
  refine ⟨d, fun e hsound F hF => ?_⟩
  by_cases hK : V.KP e = ⊤
  · simp [hK]
  obtain ⟨q, hq, hql⟩ := V.exists_eq_KP hK
  rw [← hql]
  by_contra hlt
  push Not at hlt
  have hn : q.length + d ≤ F.card := by exact_mod_cast hlt.le
  have hmem := UniformFacts.mem_cover_factLevel (theoryStage hR) (e := e) (ω := ω)
    (fun hss h => reStage_mono hss h) (fun s i b h => hsound i b (of_reStage h))
    (F := F) (fun i hi => by
      obtain ⟨b, hb⟩ := hF i hi
      obtain ⟨s, hs⟩ := exists_reStage (hp := hR) hb
      exact ⟨s, b, hs⟩) hn
  obtain ⟨τ, hτ, hωτ⟩ := mem_cover.1 hmem
  exact hd (mem_cover.2 ⟨τ, ⟨q, e, hq, hτ⟩, hωτ⟩)

end Uniform

/-! ### Chaitin's theorem for Ω -/

open Nat.Partrec in
/-- Theories as programs: `t` proves "bit `i` is `b`" when the partial recursive function with
code `t` halts on `(i, b)`. -/
def CodeProves (a : Code × (ℕ × Bool)) : Prop := (Code.eval a.1 (encode a.2)).Dom

open Nat.Partrec in
theorem rePred_codeProves : REPred CodeProves :=
  (Code.eval_part.comp Computable.fst (Computable.encode.comp Computable.snd)).dom_re

open Nat.Partrec in
/-- **Chaitin's incompleteness theorem for Ω, quantitative form.** Let `V` be an optimal prefix
machine, `ω` a binary expansion of its halting probability, and `W` an optimal prefix machine for
programs. There is `c` such that every program `t` enumerating only true statements "bit `i` of
Ω is `b`" determines at most `K(t) + c` bits of Ω. -/
theorem PrefixMachine.Optimal.card_determined_bits_Omega_le {V : PrefixMachine (List Bool)}
    (hV : V.Optimal) {ω : Tape} (hω : binVal ω = V.Omega) (W : PrefixMachine Code) :
    ∃ c : ℕ, ∀ t : Code, (∀ (i : ℕ) (b : Bool), (Code.eval t (encode (i, b))).Dom → ω i = b) →
      ∀ F : Finset ℕ, (∀ i ∈ F, ∃ b : Bool, (Code.eval t (encode (i, b))).Dom) →
        (F.card : ℕ∞) ≤ W.KP t + c :=
  (hV.isMLRandom_of_binVal_eq_Omega hω).exists_card_determined_le_KP rePred_codeProves W

/-- **Randomness cannot be dropped.** For the constant sequence `0 0 0 …` and the family in which
every theory proves "bit `i` is `0`" for all `i`, every theory is sound and determines every bit,
so no bound `K(e) + c` holds on an optimal machine. -/
theorem not_exists_card_determined_le_KP_const {V : PrefixMachine ℕ} (hV : V.Optimal) :
    ¬∃ c : ℕ, ∀ e : ℕ, (∀ i b, b = false → (fun _ : ℕ => false) i = b) →
      ∀ F : Finset ℕ, (∀ i ∈ F, ∃ b : Bool, b = false) → (F.card : ℕ∞) ≤ V.KP e + c := by
  rintro ⟨c, hc⟩
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (hV.KP_lt_top 0).ne
  have := hc 0 (fun i b hb => hb.symm) (Finset.range (k + c + 1)) fun _ _ => ⟨false, rfl⟩
  rw [Finset.card_range, ← hk] at this
  norm_cast at this
  omega

end SOA.Solomonoff

#print axioms SOA.Solomonoff.IsMLRandom.exists_card_determined_le_KP
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.card_determined_bits_Omega_le
#print axioms SOA.Solomonoff.not_exists_card_determined_le_KP_const
