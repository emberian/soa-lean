import SOA.Bounded.SophisticationDepth

set_option autoImplicit false

/-!
# Strings of arbitrarily large Bennett logical depth

## Main definitions

* `shortPrograms n` enumerates the programs whose binary descriptions have fewer than `n` bits.
* `diagDeep f n` is the lexicographically first word of length `n` that these programs
  fail to produce by the deadline `f n`.

## Main results

* `progKP_diagDeep_le` bounds the description length of the diagonal word by twice the binary
  length of `n` plus a constant depending on the computable deadline.
* `exists_arbitrarily_logically_deep` gives a word of every sufficiently large length whose
  finite logical depth exceeds the prescribed computable deadline at any fixed significance.

## References

* C. H. Bennett, *Logical depth and physical complexity*, in *The Universal Turing
  Machine: A Half-Century Survey* (1988), 227–257, §3.
-/

namespace SOA.Bounded

open Finset SOA.Solomonoff
open Nat.Partrec (Code)

private def extendCodes (n : ℕ) (cs : List Code) : List Code :=
  [Code.zero, .succ, .left, .right] ++ (cs.map Code.rfind' ++
    cs.flatMap fun a => cs.flatMap fun b => [a.pair b, a.comp b, a.prec b]).filter
      (fun c => decide (codeLen c ≤ n + 1))

private def codeList (n : ℕ) : List Code := Nat.rec [] extendCodes n

private theorem computable_codeList : Computable codeList := by
  have h : Computable₂ extendCodes := by computable_tac [extendCodes, codeLen, computable_treeCode]
  exact Computable.nat_rec Computable.id (Computable.const []) (h.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)).to₂

private theorem mem_codeList (n : ℕ) (c : Code) (hc : codeLen c ≤ n) : c ∈ codeList n := by
  induction n generalizing c with
  | zero => have := three_le_codeLen c; omega
  | succ n ih =>
    change c ∈ extendCodes n (codeList n)
    cases c with
    | zero | succ | left | right => simp [extendCodes]
    | pair a b | comp a b | prec a b =>
      simp only [codeLen_pair, codeLen_comp, codeLen_prec] at hc
      have ha := ih a (by omega)
      have hb := ih b (by omega)
      simp [extendCodes, ha, hb, hc]
    | rfind' a =>
      simp only [codeLen_rfind'] at hc
      simp [extendCodes, ih a (by omega), hc]

private def shortWords (n : ℕ) := (List.range n).flatMap bitWords

private theorem length_shortWords (n : ℕ) : (shortWords n).length + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [shortWords, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append, length_bitWords, pow_succ] at *
    omega

/-- Enumerate the programs whose complete binary descriptions have fewer than `n` bits. -/
def shortPrograms (n : ℕ) : List Prog :=
  let cs := codeList n
  ((none :: cs.map some).flatMap fun g => cs.flatMap fun c =>
    (shortWords n).map fun w => (g, c, w)).filter fun p => decide (progLen p < n)

/-- The enumeration contains exactly the programs whose binary descriptions are shorter than `n`. -/
theorem mem_shortPrograms {n : ℕ} {p : Prog} : p ∈ shortPrograms n ↔ progLen p < n := by
  refine ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2, fun h => ?_⟩
  refine List.mem_filter.mpr ⟨?_, decide_eq_true h⟩
  obtain ⟨g, c, w⟩ := p
  cases g with
  | none =>
    rw [progLen_seeded] at h
    simp [shortWords, mem_codeList n c (by omega), show w.length < n by omega]
  | some g =>
    have hlen : codeLen c + 1 + codeLen g + w.length < n := by
      simpa [progLen, encodeProg, codeLen, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    simp [shortWords, mem_codeList n c (by omega), mem_codeList n g (by omega),
      show w.length < n by omega]

/-- Injectivity of the binary encoding bounds the number of distinct short programs by `2 ^ n - 1`. -/
theorem card_shortPrograms_le (n : ℕ) : (shortPrograms n).toFinset.card ≤ 2 ^ n - 1 := by
  have h := card_le_card_of_injOn encodeProg (s := (shortPrograms n).toFinset)
    (t := (shortWords n).toFinset) (fun p hp => by
      have := mem_shortPrograms.mp (List.mem_toFinset.mp hp)
      simpa [shortWords, progLen] using this) encodeProg_injective.injOn
  have := length_shortWords n
  have := List.toFinset_card_le (shortWords n)
  omega

private def fastOutputs (f : ℕ → ℕ) (n : ℕ) :=
  (shortPrograms n).filterMap (progEvaln (List Bool) (f n))

private def candidates (f : ℕ → ℕ) (n : ℕ) :=
  let outputs := fastOutputs f n
  ((bitWords n).map List.reverse).filter fun x =>
    outputs.all fun y => decide (y ≠ x)

/-- The first missing word in lexicographic order. Reversal converts the
least-coordinate-first enumeration in `bitWords` to lexicographic order. -/
def diagDeep (f : ℕ → ℕ) (n : ℕ) : List Bool := (candidates f n).head?.getD []

/-- A computable deadline makes the diagonal word computable from its length. -/
theorem computable_diagDeep {f : ℕ → ℕ} (hf : Computable f) : Computable (diagDeep f) := by
  have hs : Computable shortPrograms := by
    computable_tac [shortPrograms, shortWords, computable_codeList, progLen, computable_encodeProg,
      primrec_bitWords]
  have he := primrec₂_progEvaln (List Bool)
  computable_tac [diagDeep, candidates, fastOutputs, hs, primrec_bitWords, he]

/-- The diagonal word has length `n`, and every program shorter than `n` misses it by time `f n`. -/
theorem diagDeep_spec (f : ℕ → ℕ) (n : ℕ) :
    (diagDeep f n).length = n ∧ ∀ p : Prog, progLen p < n →
      progEvaln (List Bool) (f n) p ≠ some (diagDeep f n) := by
  let S := (shortPrograms n).toFinset
  let F := (fastOutputs f n).toFinset
  have hcard : F.card ≤ S.card := by
    apply card_le_card_of_injOn (fun x => some x) (t := S.image (progEvaln (List Bool) (f n))) ?_
      (fun _ _ _ _ h => Option.some.inj h) |>.trans (card_image_le)
    intro x hx
    obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hx)
    exact mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, he⟩
  have hex : ∃ x ∈ bitWords n, x ∉ F := by
    by_contra! h
    have hc := card_le_card (show (bitWords n).toFinset ⊆ F from fun _ hx => h _ (List.mem_toFinset.mp hx))
    rw [List.toFinset_card_of_nodup (nodup_bitWords n), length_bitWords] at hc
    have := card_shortPrograms_le n
    have := Nat.two_pow_pos n
    dsimp [S] at hcard
    omega
  obtain ⟨x, hx, hF⟩ := hex
  have hm : x ∈ candidates f n := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨x.reverse, by simpa using hx, List.reverse_reverse _⟩, ?_⟩
    exact List.all_eq_true.mpr fun y hy => decide_eq_true (fun e => hF (List.mem_toFinset.mpr (e ▸ hy)))
  have hd : diagDeep f n ∈ candidates f n := by
    unfold diagDeep
    cases he : candidates f n with
    | nil => simp [he] at hm
    | cons a l => simp
  obtain ⟨hw, ha⟩ := List.mem_filter.mp hd
  obtain ⟨w, hw, he⟩ := List.mem_map.mp hw
  refine ⟨by rw [← he, List.length_reverse, mem_bitWords.mp hw], fun p hp heval => ?_⟩
  have hm' : diagDeep f n ∈ fastOutputs f n := List.mem_filterMap.mpr ⟨p, mem_shortPrograms.mpr hp, heval⟩
  exact of_decide_eq_true (List.all_eq_true.mp ha _ hm') rfl

private theorem bitWords_reverse_ordered (n : ℕ) :
    (bitWords n).Pairwise fun a b => a.reverse < b.reverse := by
  induction n with
  | zero => simp [bitWords]
  | succ n ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      simp [List.reverse_cons]
      decide
    · apply ih.imp_of_mem
      intro a b ha hb hab x hx y hy
      have hl : a.reverse.length = b.reverse.length := by simp [mem_bitWords.mp ha, mem_bitWords.mp hb]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simpa only [List.reverse_cons, List.append_lt_append_iff_of_length_eq hl] using Or.inl hab

/-- The diagonal word is the least omitted word in the usual lexicographic order. -/
theorem diagDeep_le_of_omitted (f : ℕ → ℕ) {n : ℕ} {x : List Bool} (hx : x ∈ bitWords n)
    (ho : ∀ p : Prog, progLen p < n → progEvaln (List Bool) (f n) p ≠ some x) :
    diagDeep f n ≤ x := by
  have hm : x ∈ candidates f n := by
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x.reverse, by simpa using hx, by simp⟩, ?_⟩
    apply List.all_eq_true.mpr
    intro y hy
    obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp hy
    exact decide_eq_true fun h => ho p (mem_shortPrograms.mp hp) (h ▸ he)
  have hs : (candidates f n).Pairwise (· < ·) :=
    (List.pairwise_map.mpr (bitWords_reverse_ordered n)).filter _
  unfold diagDeep
  cases he : candidates f n with
  | nil => simp [he] at hm
  | cons a as =>
    rw [he] at hs hm
    rcases List.mem_cons.mp hm with rfl | h
    · exact le_rfl
    · exact (List.rel_of_pairwise_cons hs h).le

/-- For computable `f`, the prefix complexity of the diagonal word is at most twice the binary
length of `n` plus a constant depending only on `f`. -/
theorem progKP_diagDeep_le {f : ℕ → ℕ} (hf : Computable f) :
    ∃ C : ℕ, ∀ n, progKP (diagDeep f n) ≤ (2 * n.size + C : ℕ) := by
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal ℕ
  obtain ⟨a, ha⟩ := (optimal_progPrefixMachine (List Bool)).KP_map_le V (computable_diagDeep hf)
  obtain ⟨b, hb⟩ := hV.KP_nat_le_two_mul_size
  refine ⟨b + a, fun n => (ha n).trans ((add_le_add_left (hb n) _).trans_eq ?_)⟩
  push_cast
  ac_rfl

/-- At fixed significance, every sufficiently large length admits a word of finite logical
depth greater than the prescribed computable deadline. -/
theorem exists_arbitrarily_logically_deep (f : ℕ → ℕ) (hf : Computable f) (s : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ x : List Bool,
      x.length = n ∧ (f n : ℕ∞) < logicalDepth s x ∧ logicalDepth s x < ⊤ := by
  obtain ⟨C, hC⟩ := progKP_diagDeep_le hf
  have grow (m : ℕ) (hm : 5 ≤ m) : 4 * m + 4 < 2 ^ m := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m _ ih => rw [pow_succ]; omega
  refine ⟨4 * (C + s + 6), fun n hn => ?_⟩
  have hs : n.size ≤ n / 4 := Nat.size_le.mpr (by have := grow (n / 4) (by omega); omega)
  let x := diagDeep f n
  obtain ⟨hlen, avoid⟩ := diagDeep_spec f n
  obtain ⟨t, ⟨p, hp, hpLen⟩, ht⟩ := exists_logicalDepth s x
  have hplen : progLen p ≤ 2 * n.size + C + s := by
    exact_mod_cast hpLen.trans (add_le_add_left (hC n) _)
  refine ⟨x, hlen, ?_, logicalDepth_lt_top _ _⟩
  rw [← ht, Nat.cast_lt]
  exact lt_of_not_ge fun h => avoid p (by omega) (progEvaln_mono h hp)

end SOA.Bounded

#print axioms SOA.Bounded.card_shortPrograms_le
#print axioms SOA.Bounded.diagDeep_le_of_omitted
#print axioms SOA.Bounded.computable_diagDeep
#print axioms SOA.Bounded.progKP_diagDeep_le
#print axioms SOA.Bounded.exists_arbitrarily_logically_deep
