import SOA.Bounded.SophisticationDepth
import SOA.Solomonoff.Randomness.Omega

set_option autoImplicit false

/-!
# Finite witnesses for Koppel sophistication

At a fixed length, a finite count of descriptions suffices to recognize a stage
at which every model total on the relevant data words has appeared.

## Main results

* `exists_high_soph_with_output_set` gives a length-`n` witness with a lower bound for
  unrestricted sophistication and a finite upper bound for every output set containing it.
* `exists_high_sophistication_string` and `exists_high_sophistication_graph` specialize the
  bounds to binary words and fixed-length edge vectors.
* `soph_omega_take_le_const` bounds the sophistication of all prefixes of the halting probability.

## References

* M. Koppel, *Structure*, in *The Universal Turing Machine: A Half-Century Survey* (1988).
* L. Antunes and L. Fortnow, *Sophistication revisited* (2009).
-/

namespace SOA.Bounded

open scoped ENNReal
open Finset Encodable
open Nat.Partrec (Code)
open SOA.Solomonoff SOA.Solomonoff.PrefixMachine

/-- A constant model is total in every output set containing its value. -/
private theorem soph_const_bound {α : Type} [Primcodable α] {M : PrefixMachine Code}
    (hM : M.Optimal) (V : PrefixMachine α) :
    ∃ a : ℕ, ∀ ⦃c : ℕ⦄, a ≤ c → ∀ (x : α) (S : Set α), x ∈ S → soph M V c x S ≤ V.KP x + a := by
  obtain ⟨a, ha⟩ := hM.KP_map_le V (f := fun x => Code.const (encode x))
    (Code.primrec_const.comp Primrec.encode).to_comp
  refine ⟨a, fun c hc x S hx => le_trans (sInf_le ⟨Code.const (encode x), ⟨?_, ?_⟩, rfl⟩) (ha x)⟩
  · intro d
    exact ⟨x, hx, by simp [Code.eval_const]⟩
  · exact ⟨[], by simp [Code.eval_const], by
      simpa using (ha x).trans (add_le_add_right (Nat.cast_le.mpr hc) _)⟩

/-- A constant model uses the empty data word. Its complexity exceeds the
complexity of its output by at most a uniform interpreter constant. -/
theorem exists_soph_le_KP_add {α : Type} [Primcodable α] {M : PrefixMachine Code}
    (hM : M.Optimal) (V : PrefixMachine α) :
    ∃ a : ℕ, ∀ ⦃c : ℕ⦄, a ≤ c → ∀ x : α, soph M V c x ≤ V.KP x + a := by
  obtain ⟨a,ha⟩ := soph_const_bound hM V
  exact ⟨a,fun _ hc x => ha hc x Set.univ (Set.mem_univ x)⟩

/-- At sufficiently large significance every output of an optimal machine
has finite sophistication. -/
theorem exists_soph_lt_top {α : Type} [Primcodable α] {M : PrefixMachine Code}
    (hM : M.Optimal) {V : PrefixMachine α} (hV : V.Optimal) :
    ∃ a : ℕ, ∀ ⦃c : ℕ⦄, a ≤ c → ∀ x : α, soph M V c x < ⊤ := by
  obtain ⟨a,ha⟩ := exists_soph_le_KP_add hM V
  refine ⟨a,fun c hc x => (ha hc x).trans_lt ?_⟩
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp (hV.KP_lt_top x).ne
  rw [← hk, ← Nat.cast_add]
  exact ENat.natCast_lt_top _

private theorem soph_le_id {M : PrefixMachine Code} {V : PrefixMachine (List Bool)}
    {c : ℕ} {x : List Bool} (h : M.KP Code.id + x.length ≤ V.KP x + c) :
    soph M V c x ≤ M.KP Code.id :=
  sInf_le ⟨Code.id, ⟨fun d => ⟨d, Set.mem_univ _, by simp [Code.eval_id]⟩,
    x, by simp [Code.eval_id], h⟩, rfl⟩

/-- The identity model gives a uniform sophistication bound for all prefixes
of every binary expansion of the halting probability. -/
theorem soph_omega_take_le_const {M : PrefixMachine Code} (hM : M.Optimal)
    {V : PrefixMachine (List Bool)} (hV : V.Optimal) {ω : Tape} (hω : binVal ω = V.Omega) :
    ∃ c₀ B : ℕ, ∀ ⦃c : ℕ⦄, c₀ ≤ c → ∀ n : ℕ, soph M V c (ω.take n) ≤ B := by
  obtain ⟨B, hB⟩ := ENat.ne_top_iff_exists.mp (hM.KP_lt_top Code.id).ne
  obtain ⟨a, ha⟩ := hV.exists_le_KP_take_Omega hω
  refine ⟨a + B, B, fun c hc n => (soph_le_id ?_).trans hB.ge⟩
  rw [← hB, Tape.length_take, add_comm]
  calc (n : ℕ∞) + B ≤ (V.KP (ω.take n) + a) + B := add_le_add_left (ha n) _
       _ ≤ V.KP (ω.take n) + c := by rw [add_assoc, ← Nat.cast_add]; gcongr

private noncomputable def modelOutputAt (s : ℕ) (p : Code) (d : List Bool) :
    Option (List Bool) :=
  (Code.evaln s p (encode d)).bind (decode₂ (List Bool))

private theorem primrec_modelOutputAt :
    Primrec (fun a : ℕ × Code × List Bool => modelOutputAt a.1 a.2.1 a.2.2) := by
  primrec_tac [modelOutputAt]

/-- Finite test for an outer description returning a model that halts with
valid outputs on every data word of length at most `B`. -/
private noncomputable def haltsUpToAt (M : PrefixMachine Code) (s B : ℕ) (q : List Bool) : Bool :=
  (stageEval M.comp s q).elim false fun p =>
    (wordsBelow (B + 1)).all fun d => (modelOutputAt s p d).isSome

/-- The bounded test is primitive recursive jointly in stage, data bound, and description. -/
private theorem primrec_haltsUpToAt (M : PrefixMachine Code) :
    Primrec (fun a : ℕ × ℕ × List Bool => haltsUpToAt M a.1 a.2.1 a.2.2) := by
  primrec_tac [primrec_stageEval M.comp, primrec_wordsBelow, haltsUpToAt, primrec_modelOutputAt]

private noncomputable def modelList (M : PrefixMachine Code) (n k s : ℕ) : List (List Bool) :=
  (wordsBelow (k + 1)).filter (haltsUpToAt M s (n - 1))

/-- Outputs enumerated at stage `s` by models of length at most `k` with
two-part descriptions of total length strictly below `n`. -/
private noncomputable def forbiddenModelOutputs (M : PrefixMachine Code) (n k s : ℕ) : List (List Bool) :=
  (modelList M n k s).flatMap fun q =>
    (wordsBelow (n - q.length)).map fun d =>
      ((stageEval M.comp s q).bind (fun p => modelOutputAt s p d)).getD []

private noncomputable def missingWord (M : PrefixMachine Code) (n k s : ℕ) : List Bool :=
  ((bitWords n).filter fun x => (forbiddenModelOutputs M n k s).all (fun y => decide (y ≠ x))).head?.getD []

/-- Search for a stage with the advised number of descriptions, then choose
the first length-`n` word omitted by all two-part descriptions of length below `n`. -/
private noncomputable def diagSoph (M : PrefixMachine Code) (a : (ℕ × ℕ) × ℕ) : Part (List Bool) :=
  (Nat.rfind (fun s => Part.some (decide ((modelList M a.1.1 a.1.2 s).length = a.2)))).map
    (missingWord M a.1.1 a.1.2)

/-- Searching for the advised stage defines a partial recursive diagonalizer. -/
private theorem partrec_diagSoph (M : PrefixMachine Code) : Partrec (diagSoph M) := by
  apply Partrec.map (Partrec.rfind _)
  · computable_tac [missingWord, forbiddenModelOutputs, modelList, primrec_modelOutputAt, primrec_bitWords,
      primrec_wordsBelow, primrec_stageEval M.comp, primrec_haltsUpToAt M]
  · apply Computable₂.partrec₂
    computable_tac [modelList, primrec_haltsUpToAt M, primrec_wordsBelow]

private theorem modelOutputAt_eq_some {s : ℕ} {p : Code} {d x : List Bool} :
    modelOutputAt s p d = some x ↔ Code.evaln s p (encode d) = some (encode x) := by
  simp [modelOutputAt, Option.bind_eq_some_iff, decode₂_eq_some]

private theorem haltsUpToAt_iff {M : PrefixMachine Code} {s B : ℕ} {q : List Bool} :
    haltsUpToAt M s B q = true ↔ ∃ p, stageEval M.comp s q = some p ∧
      ∀ d ∈ wordsBelow (B + 1), ∃ x, modelOutputAt s p d = some x := by
  unfold haltsUpToAt
  cases stageEval M.comp s q <;> simp [List.all_eq_true, Option.isSome_iff_exists]

private theorem haltsUpToAt_mono {M : PrefixMachine Code} {s t B : ℕ} (hst : s ≤ t)
    {q : List Bool} (h : haltsUpToAt M s B q = true) : haltsUpToAt M t B q = true := by
  obtain ⟨p, hp, hall⟩ := haltsUpToAt_iff.mp h
  refine haltsUpToAt_iff.mpr ⟨p, stageEval_mono hst hp, fun d hd => ?_⟩
  obtain ⟨x, hx⟩ := hall d hd
  exact ⟨x, modelOutputAt_eq_some.mpr (Code.evaln_mono hst (modelOutputAt_eq_some.mp hx))⟩

private theorem exists_haltsUpToAt_of_total {M : PrefixMachine Code} {p : Code} {q : List Bool}
    (hp : p ∈ M.run q) (ht : IsTotalModelCode (List Bool) p) (B : ℕ) :
    ∃ s, haltsUpToAt M s B q = true := by
  obtain ⟨t, ht₀⟩ := stageEval_complete (hf := M.comp) hp
  have h (d : List Bool) : ∃ (s : ℕ) (x : List Bool), Code.evaln s p (encode d) = some (encode x) := by
    obtain ⟨x, _, hx⟩ := ht d
    obtain ⟨s, hs⟩ := Code.evaln_complete.mp hx
    exact ⟨s, x, hs⟩
  choose time out he using h
  let S := (wordsBelow (B + 1)).toFinset
  refine ⟨max t (S.sup time), haltsUpToAt_iff.mpr ⟨p, stageEval_mono (le_max_left ..) ht₀,
    fun d hd => ⟨out d, modelOutputAt_eq_some.mpr (Code.evaln_mono ?_ (he d))⟩⟩⟩
  exact (le_sup (f := time) (List.mem_toFinset.mpr hd)).trans (le_max_right ..)

open Classical in
private noncomputable def modelSet (M : PrefixMachine Code) (n k : ℕ) : Finset (List Bool) :=
  (wordsBelow (k + 1)).toFinset.filter fun q => ∃ s, haltsUpToAt M s (n - 1) q = true

private theorem mem_modelSet {M : PrefixMachine Code} {n k : ℕ} {q : List Bool} :
    q ∈ modelSet M n k ↔ q.length ≤ k ∧ ∃ s, haltsUpToAt M s (n - 1) q = true := by
  simp [modelSet, mem_wordsBelow]

private theorem modelList_nodup (M : PrefixMachine Code) (n k s : ℕ) :
    (modelList M n k s).Nodup := (nodup_wordsBelow _).filter _

private theorem modelList_subset (M : PrefixMachine Code) (n k s : ℕ) :
    (modelList M n k s).toFinset ⊆ modelSet M n k := by
  intro q hq
  obtain ⟨hl, h⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
  exact mem_modelSet.mpr ⟨Nat.le_of_lt_succ (mem_wordsBelow.mp hl), s, h⟩

private theorem exists_modelList_eq (M : PrefixMachine Code) (n k : ℕ) :
    ∃ s, (modelList M n k s).toFinset = modelSet M n k := by
  let S := modelSet M n k
  have h (q : S) : ∃ s, haltsUpToAt M s (n-1) q = true := (mem_modelSet.mp q.property).2
  choose time he using h
  refine ⟨univ.sup time, Subset.antisymm (modelList_subset ..) (fun q hq => ?_)⟩
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_wordsBelow.mpr
    (Nat.lt_succ_of_le (mem_modelSet.mp hq).1), haltsUpToAt_mono
      (le_sup (f := time) (mem_univ (⟨q,hq⟩ : S))) (he ⟨q,hq⟩)⟩)

private theorem kraft_scaled (M : PrefixMachine Code) (S : Finset (List Bool)) (n : ℕ)
    (hL : ∀ q ∈ S, q.length ≤ n) (hD : ∀ q ∈ S, (M.run q).Dom) :
    ∑ q ∈ S, 2 ^ (n - q.length) ≤ 2 ^ n := by
  classical
  have hw : ∑ q ∈ S, (2⁻¹ : ℝ≥0∞) ^ q.length ≤ 1 := by
    calc _ = ∑ q ∈ S, (if (M.run q).Dom then (2⁻¹ : ℝ≥0∞) ^ q.length else 0) :=
               sum_congr rfl fun q hq => (ite_eq_left (hD q hq)).symm
         _ ≤ M.Omega := sum_le_tsum _
         _ ≤ 1 := M.Omega_le_one
  have h := mul_le_mul_right hw ((2 : ℝ≥0∞) ^ n)
  rw [mul_one, mul_sum] at h
  have he (q) (hq : q ∈ S) : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ q.length = 2 ^ (n-q.length) := by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel (hL q hq), pow_add]
    rw [mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, mul_one]
  simp_rw [sum_congr rfl he] at h
  exact_mod_cast h

private theorem modelSet_card_le (M : PrefixMachine Code) (n k : ℕ) :
    (modelSet M n k).card ≤ 2 ^ k := by
  have h := kraft_scaled M (modelSet M n k) k (fun q hq => (mem_modelSet.mp hq).1) (by
    intro q hq
    obtain ⟨s, hs⟩ := (mem_modelSet.mp hq).2
    obtain ⟨p, hp, _⟩ := haltsUpToAt_iff.mp hs
    exact Part.dom_iff_mem.mpr ⟨p, stageEval_sound hp⟩)
  exact le_trans (by simpa using (sum_le_sum (s := modelSet M n k) (fun q _ =>
    Nat.one_le_two_pow (n := k - q.length)))) h

private theorem length_wordsBelow_add (n : ℕ) : (wordsBelow n).length + 1 = 2 ^ n := by
  induction n with
  | zero => simp [wordsBelow]
  | succ n ih =>
    simp only [wordsBelow, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append, length_bitWords] at *
    rw [pow_succ]
    omega

/-- At every stage the two-part outputs at total length strictly below `n`
occupy fewer than all length-`n` words. Multiplicity only increases this count. -/
private theorem length_forbidden_lt (M : PrefixMachine Code) {n k : ℕ} (hk : k ≤ n) (s : ℕ) :
    (forbiddenModelOutputs M n k s).length < 2 ^ n := by
  let L := modelList M n k s
  have hS := modelList_subset M n k s
  have hw := kraft_scaled M L.toFinset n (fun q hq => (mem_modelSet.mp (hS hq)).1.trans hk) (by
    intro q hq
    obtain ⟨p, hp, _⟩ := haltsUpToAt_iff.mp (List.mem_filter.mp (List.mem_toFinset.mp hq)).2
    exact Part.dom_iff_mem.mpr ⟨p, stageEval_sound hp⟩)
  have he : (forbiddenModelOutputs M n k s).length =
      ∑ q ∈ L.toFinset, (wordsBelow (n-q.length)).length := by
    rw [List.sum_toFinset _ (modelList_nodup M n k s)]
    simp [forbiddenModelOutputs, List.length_flatMap]
  rw [he]
  rcases L.toFinset.eq_empty_or_nonempty with h | h
  · simp [h]
  · exact lt_of_lt_of_le (sum_lt_sum_of_nonempty h fun q _ => by
      have := length_wordsBelow_add (n - q.length); omega) hw

private theorem missingWord_spec (M : PrefixMachine Code) {n k : ℕ} (hk : k ≤ n) (s : ℕ) :
    (missingWord M n k s).length = n ∧ missingWord M n k s ∉ forbiddenModelOutputs M n k s := by
  let F := forbiddenModelOutputs M n k s
  have hex : ∃ x ∈ bitWords n, x ∉ F := by
    by_contra! h
    have hc := card_le_card (show (bitWords n).toFinset ⊆ F.toFinset from
      fun x hx => List.mem_toFinset.mpr (h x (List.mem_toFinset.mp hx)))
    rw [List.toFinset_card_of_nodup (nodup_bitWords n), length_bitWords] at hc
    exact (length_forbidden_lt M hk s).not_ge (hc.trans (List.toFinset_card_le F))
  obtain ⟨x, hx, hxF⟩ := hex
  let A := (bitWords n).filter fun y => F.all fun z => decide (z ≠ y)
  have hxA : x ∈ A := List.mem_filter.mpr ⟨hx, List.all_eq_true.mpr fun z hz =>
    decide_eq_true (fun e => hxF (e ▸ hz))⟩
  have hmem : missingWord M n k s ∈ A := by
    change A.head?.getD [] ∈ A
    cases he : A with
    | nil => simp [he] at hxA
    | cons a l => simp
  obtain ⟨hl, hf⟩ := List.mem_filter.mp hmem
  exact ⟨mem_bitWords.mp hl, fun hz => (of_decide_eq_true (List.all_eq_true.mp hf _ hz)) rfl⟩

private theorem exists_diag_stage (M : PrefixMachine Code) (n k : ℕ) :
    ∃ s, (modelList M n k s).toFinset = modelSet M n k ∧
      missingWord M n k s ∈ diagSoph M ((n,k), (modelSet M n k).card) := by
  let test := fun s => Part.some (decide ((modelList M n k s).length = (modelSet M n k).card))
  obtain ⟨t, ht⟩ := exists_modelList_eq M n k
  have hlen (s) := List.toFinset_card_of_nodup (modelList_nodup M n k s)
  have hdom : (Nat.rfind test).Dom := Nat.rfind_dom.mpr ⟨t, by
    simp [test, ← ht, hlen], fun _ => trivial⟩
  let s := (Nat.rfind test).get hdom
  have hs : (modelList M n k s).length = (modelSet M n k).card := by
    simpa [test, s] using Nat.rfind_spec (Part.get_mem hdom)
  exact ⟨s, eq_of_subset_of_card_le (modelList_subset ..) (by rw [hlen, hs]),
    Part.mem_map _ (Part.get_mem hdom)⟩

private theorem diag_complexity {M : PrefixMachine Code} {V : PrefixMachine (List Bool)}
    (hV : V.Optimal) : ∃ C : ℕ, ∀ n k m, k ≤ n → m ≤ 2 ^ k →
      ∀ x ∈ diagSoph M ((n,k),m), V.KP x ≤ (k + 6 * n.size + C : ℕ) := by
  obtain ⟨N, hN⟩ := PrefixMachine.exists_optimal ℕ
  obtain ⟨P, hP⟩ := PrefixMachine.exists_optimal (ℕ × ℕ)
  obtain ⟨R, hR⟩ := PrefixMachine.exists_optimal ((ℕ × ℕ) × ℕ)
  obtain ⟨a, ha⟩ := hN.KP_nat_le_two_mul_size
  obtain ⟨b, hb⟩ := hN.KP_nat_le_size_add_two_mul
  obtain ⟨d, hd⟩ := hP.KP_pair_le_add N N
  obtain ⟨e, he⟩ := hR.KP_pair_le_add P N
  obtain ⟨f, hf⟩ := hV.KP_le_of_partrec (V := R) (partrec_diagSoph M)
  refine ⟨2*a+b+d+e+f+3, fun n k m hk hm x hx => (hf _ _ hx).trans ?_⟩
  have hm₁ : m.size ≤ k+1 := (Nat.size_le_size hm).trans_eq Nat.size_pow
  have hm₂ : m.size.size ≤ n.size+1 := Nat.size_le.mpr (by
    have := Nat.lt_size_self n
    rw [pow_succ]; omega)
  have hk' := Nat.size_le_size hk
  calc R.KP ((n,k),m) + f ≤ ((N.KP n + N.KP k + d) + N.KP m + e) + f := by
         gcongr
         exact (he _ _).trans (by gcongr; exact hd _ _)
       _ ≤ _ := by
         refine le_trans (add_le_add_left (add_le_add_left (add_le_add
           (add_le_add_left (add_le_add (ha n) (ha k)) _) (hb m)) _) _) ?_
         norm_cast
         omega

private theorem forbidden_of_model {M : PrefixMachine Code} {p : Code} {q d x : List Bool}
    {n k s : ℕ} (hstage : (modelList M n k s).toFinset = modelSet M n k)
    (hq : p ∈ M.run q) (hk : q.length ≤ k) (ht : IsTotalModelCode (List Bool) p)
    (hd : q.length + d.length < n) (hx : encode x ∈ Code.eval p (encode d)) :
    x ∈ forbiddenModelOutputs M n k s := by
  have hq' := mem_modelSet.mpr ⟨hk, exists_haltsUpToAt_of_total hq ht (n-1)⟩
  rw [← hstage, List.mem_toFinset] at hq'
  obtain ⟨p', hp', hall⟩ := haltsUpToAt_iff.mp (List.mem_filter.mp hq').2
  obtain rfl : p' = p := Part.mem_unique (stageEval_sound hp') hq
  obtain ⟨y, hy⟩ := hall d (mem_wordsBelow.mpr (by omega))
  obtain rfl : y = x := encode_injective (Part.mem_unique (Code.evaln_sound
    (modelOutputAt_eq_some.mp hy)) hx)
  exact List.mem_flatMap.mpr ⟨q, hq', List.mem_map.mpr
    ⟨d, mem_wordsBelow.mpr (by omega), by simp [hp', hy]⟩⟩

/-- At every length and sufficiently large significance there is a word `x` with high
unrestricted sophistication. For the same word, `soph M V c x S ≤ n + C₁` for every
output set `S` containing `x`, with constants independent of `S`, `n`, and `c`. -/
theorem exists_high_soph_with_output_set {M : PrefixMachine Code} (hM : M.Optimal)
    {V : PrefixMachine (List Bool)} (hV : V.Optimal) :
    ∃ a C₀ C₁ : ℕ, ∀ c n : ℕ, a ≤ c → ∃ x : List Bool, x.length = n ∧
      (n : ℕ∞) ≤ soph M V c x + (6 * n.size + c + C₀ : ℕ) ∧
      ∀ S : Set (List Bool), x ∈ S → soph M V c x S ≤ (n + C₁ : ℕ) := by
  obtain ⟨a, ha⟩ := soph_const_bound hM V
  obtain ⟨C, hC⟩ := diag_complexity (M := M) hV
  obtain ⟨N,hN⟩ := PrefixMachine.exists_optimal ℕ
  obtain ⟨a₀,h₀⟩ := hN.KP_nat_le
  obtain ⟨a₁,h₁⟩ := hV.KP_map_le N (f := fun n => List.replicate n false) (by computable_tac)
  refine ⟨a,C,a₀+a₁+a,fun c n hc => ?_⟩
  have upper (x : List Bool) (hK : V.KP x ≤ (n+a₀+a₁ : ℕ)) (S : Set (List Bool)) (hx : x ∈ S) :
      soph M V c x S ≤ (n+(a₀+a₁+a) : ℕ) := by
    refine (ha hc x S hx).trans ((add_le_add_left hK (a : ℕ∞)).trans_eq ?_)
    push_cast
    ring
  let D := 6*n.size+c+C
  by_cases hn : n ≤ D
  · let x := List.replicate n false
    have hx : x.length = n := List.length_replicate
    refine ⟨x, hx, (Nat.cast_le.mpr hn : (n : ℕ∞) ≤ (D : ℕ)).trans le_add_self, upper x ?_⟩
    simpa only [Nat.cast_add] using (h₁ n).trans (add_le_add_left (h₀ n) (a₁ : ℕ∞))
  let k := n - D - 1
  have hk : k ≤ n := by dsimp [k]; omega
  obtain ⟨s, hs, hmem⟩ := exists_diag_stage M n k
  let x := missingWord M n k s
  have ⟨hlen, hmiss⟩ := missingWord_spec M hk s
  have hK := hC n k _ hk (modelSet_card_le M n k) x hmem
  have hSoph : ((k+1 : ℕ) : ℕ∞) ≤ soph M V c x := by
    apply le_sInf
    rintro _ ⟨p, ⟨ht, d, hd, hbudget⟩, rfl⟩
    by_contra! hsmall
    obtain ⟨q, hq, hlenq⟩ := M.exists_eq_KP hsmall.ne_top
    rw [← hlenq, Nat.cast_lt] at hsmall
    have hbudget' := hbudget.trans (add_le_add_left hK (c : ℕ∞))
    rw [← hlenq, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le] at hbudget'
    exact hmiss (forbidden_of_model hs hq (by omega) ht (by dsimp [k,D] at *; omega) hd)
  have hK' : V.KP x ≤ (n+a₀+a₁ : ℕ) := hK.trans (Nat.cast_le.mpr (by dsimp [k,D] at *; omega))
  refine ⟨x, hlen, ?_, upper x hK'⟩
  have he : n = k + 1 + D := by dsimp [k]; omega
  calc (n : ℕ∞) = ((k+1 : ℕ) : ℕ∞) + D := by exact_mod_cast he
       _ ≤ _ := add_le_add_left hSoph _

/-- Every length has a word of finite sophistication within a logarithmic
additive term of its length, at each sufficiently large significance. -/
theorem exists_high_sophistication_string {M : PrefixMachine Code} (hM : M.Optimal)
    {V : PrefixMachine (List Bool)} (hV : V.Optimal) :
    ∃ a C₀ C₁ : ℕ, ∀ c n : ℕ, a ≤ c → ∃ x : List Bool, x.length = n ∧
      (n : ℕ∞) ≤ soph M V c x + (6 * n.size + c + C₀ : ℕ) ∧
      soph M V c x ≤ (n + C₁ : ℕ) := by
  obtain ⟨a,C₀,C₁,h⟩ := exists_high_soph_with_output_set hM hV
  refine ⟨a,C₀,C₁,fun c n hc => ?_⟩
  obtain ⟨x,hlen,hlo,hhi⟩ := h c n hc
  exact ⟨x,hlen,hlo,hhi Set.univ (Set.mem_univ _)⟩

/-- The lower and finite upper bounds hold for the edge bits of a labeled
`m`-vertex graph. The total models operate on the full binary word space. -/
theorem exists_high_sophistication_graph {M : PrefixMachine Code} (hM : M.Optimal)
    {V : PrefixMachine (List Bool)} (hV : V.Optimal) :
    ∃ a C₀ C₁ : ℕ, ∀ c m : ℕ, a ≤ c → ∃ G : BitVec (m.choose 2),
      (m.choose 2 : ℕ∞) ≤ soph M V c (bitVecToList G) + (6 * (m.choose 2).size + c + C₀ : ℕ) ∧
      soph M V c (bitVecToList G) ≤ (m.choose 2 + C₁ : ℕ) := by
  obtain ⟨a, C₀, C₁, h⟩ := exists_high_sophistication_string hM hV
  refine ⟨a, C₀, C₁, fun c m hc => ?_⟩
  obtain ⟨x, hl, hlo, hhi⟩ := h c (m.choose 2) hc
  let G := (BitVec.ofBoolListLE x).cast hl
  have he : bitVecToList G = x := by
    apply List.ext_getElem (by simp [hl])
    intro i hi hx
    have hi' : i < m.choose 2 := by simpa using hi
    simp [bitVecToList, G, BitVec.getLsbD_ofBoolListLE, hx]
  exact ⟨G, he ▸ hlo, he ▸ hhi⟩

end SOA.Bounded

#print axioms SOA.Bounded.exists_soph_le_KP_add
#print axioms SOA.Bounded.exists_soph_lt_top
#print axioms SOA.Bounded.soph_omega_take_le_const
#print axioms SOA.Bounded.exists_high_soph_with_output_set
#print axioms SOA.Bounded.exists_high_sophistication_string
#print axioms SOA.Bounded.exists_high_sophistication_graph
