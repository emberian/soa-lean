import SOA.Solomonoff.Complexity

/-!
# The Kraft–Chaitin theorem

Kraft's inequality says that the lengths `ℓ i` of a prefix-free code satisfy `Σ 2^{-ℓ i} ≤ 1`
(Mathlib: `InformationTheory.IsPrefixFree.tsum_one_div_card_pow_length_le_one`). The
Kraft–Chaitin theorem is the effective converse: requests for codeword lengths can be served
*online*, each codeword chosen when its request arrives and never revised, as long as the
requested weight never exceeds `1`; and the resulting code is computable from the requests.

## The allocator

The state is a list `F` of *free* words: pairwise prefix-incomparable, of pairwise distinct
lengths, kept longest first. A request for length `ℓ` takes the longest free word `σ` with
`|σ| ≤ ℓ`, answers `σ0^{ℓ-|σ|}`, and returns the siblings `σ1, σ01, …, σ0^{ℓ-|σ|-1}1` to the free
list (`KraftChaitin.step`). Because the free lengths are distinct, free weight at least `2^{-ℓ}`
forces a free word of length at most `ℓ` (`KraftChaitin.Sorted.weight_lt`), so a request fails
exactly when it does not fit.

A request stream is `r : ℕ → Option ℕ`; `none` is a stage with no request. `KraftChaitin.code r n`
is the codeword given to request `n`, or `none`.

## Main results

* `KraftChaitin.code_length`, `KraftChaitin.eq_of_code_prefix`: the answers have the requested
  lengths and are prefix-free across stages, for every request stream.
* `KraftChaitin.weight_free_add_sum`: free weight plus served weight is `1`;
  `KraftChaitin.isSome_code_iff`: a request is served iff it fits in the free weight.
* `KraftChaitin.exists_code`: **Kraft–Chaitin**, combinatorial form. If the requests up to and
  including stage `n` have total weight at most `1`, request `n` is served.
  `KraftChaitin.exists_code_of_lengths` is the version for a sequence of lengths `ℓ : ℕ → ℕ`.
* `KraftChaitin.code_congr`: the allocation is online: `code r n` depends only on `r 0, …, r n`.
* `KraftChaitin.computable_code`: the allocation is computable from a computable request stream.
* `PrefixMachine.ofRequests`, `PrefixMachine.KP_ofRequests_le`: **Kraft–Chaitin**, machine form.
  A computable stream of requests `(k, x)` of total weight at most `1` yields a prefix machine
  with a program of length `k` for `x`, for every request `(k, x)` in the stream.

Attribution: the theorem is usually credited to Chaitin (1975) and, independently, Levin; the
free-list allocator is the textbook one. These attributions are from memory: the proof here was
written from the standard argument and has not been checked against the sources.
-/

namespace SOA.Solomonoff

open scoped ENNReal

namespace KraftChaitin

/-! ### Incomparable words -/

/-- Two words are incomparable when neither is a prefix of the other. -/
def Incomp (a b : List Bool) : Prop := ¬a <+: b ∧ ¬b <+: a

theorem Incomp.symm {a b : List Bool} (h : Incomp a b) : Incomp b a := ⟨h.2, h.1⟩

/-- Extending one side of an incomparable pair keeps it incomparable. -/
theorem Incomp.of_prefix {u a b : List Bool} (h : Incomp u a) (hab : a <+: b) : Incomp u b :=
  ⟨fun hub => (List.prefix_or_prefix_of_prefix hub hab).elim h.1 h.2,
    fun hbu => h.2 (hab.trans hbu)⟩

/-- Words that differ at a position are incomparable. -/
theorem incomp_of_getElem? {a b : List Bool} {i : ℕ} {x y : Bool} (ha : a[i]? = some x)
    (hb : b[i]? = some y) (hxy : x ≠ y) : Incomp a b := by
  have key : ∀ {a b : List Bool} {x y : Bool}, a[i]? = some x → b[i]? = some y → a <+: b →
      x = y := by
    intro a b x y ha hb hab
    obtain ⟨t, rfl⟩ := hab
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1, ha] at hb
    exact Option.some_injective _ hb
  exact ⟨fun h => hxy (key ha hb h), fun h => hxy (key hb ha h).symm⟩

/-! ### Weights -/

/-- The weight `2^{-ℓ}` of a request for length `ℓ`; a stage with no request weighs `0`. -/
noncomputable def reqWeight (o : Option ℕ) : ℝ≥0∞ := o.elim 0 fun ℓ => 2⁻¹ ^ ℓ

@[simp] theorem reqWeight_none : reqWeight none = 0 := rfl

@[simp] theorem reqWeight_some (ℓ : ℕ) : reqWeight (some ℓ) = 2⁻¹ ^ ℓ := rfl

/-- The total weight `Σ 2^{-|σ|}` of a list of words. -/
noncomputable def weight (F : List (List Bool)) : ℝ≥0∞ :=
  (F.map fun σ => (2⁻¹ : ℝ≥0∞) ^ σ.length).sum

@[simp] theorem weight_nil : weight [] = 0 := rfl

@[simp] theorem weight_cons (σ : List Bool) (F : List (List Bool)) :
    weight (σ :: F) = 2⁻¹ ^ σ.length + weight F := by
  simp [weight]

@[simp] theorem weight_append (F G : List (List Bool)) :
    weight (F ++ G) = weight F + weight G := by
  simp [weight]

theorem inv_two_pow_succ_add_self (n : ℕ) :
    (2⁻¹ : ℝ≥0∞) ^ (n + 1) + 2⁻¹ ^ (n + 1) = 2⁻¹ ^ n := by
  rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-! ### Splitting a free word -/

/-- The words `σ1, σ01, …, σ0^{m-1}1`, longest first: what is left of the cylinder of `σ` after
`σ0^m` has been removed. -/
def split (σ : List Bool) (m : ℕ) : List (List Bool) :=
  ((List.range m).map fun j => σ ++ (List.replicate j false ++ [true])).reverse

theorem mem_split {σ τ : List Bool} {m : ℕ} :
    τ ∈ split σ m ↔ ∃ j < m, τ = σ ++ (List.replicate j false ++ [true]) := by
  simp only [split, List.mem_reverse, List.mem_map, List.mem_range, eq_comm]

theorem split_succ (σ : List Bool) (m : ℕ) :
    split σ (m + 1) = (σ ++ (List.replicate m false ++ [true])) :: split σ m := by
  simp [split, List.range_succ]

/-- The removed word and the pieces left over have the weight of the word that was split. -/
theorem weight_split (σ : List Bool) (m : ℕ) :
    weight (split σ m) + 2⁻¹ ^ (σ.length + m) = 2⁻¹ ^ σ.length := by
  induction m with
  | zero => simp [split]
  | succ m ih =>
    rw [split_succ, weight_cons, ← ih]
    simp only [List.length_append, List.length_replicate, List.length_singleton, ← add_assoc]
    rw [add_comm _ (weight _), add_assoc, inv_two_pow_succ_add_self]

/-! ### The invariant of the free list -/

/-- A free list is sorted when its words have strictly decreasing lengths. -/
def Sorted (F : List (List Bool)) : Prop := F.Pairwise fun a b => b.length < a.length

/-- A free list is an antichain when distinct words in it are incomparable. -/
def Antichain (F : List (List Bool)) : Prop := ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Incomp a b

theorem sorted_split (σ : List Bool) (m : ℕ) : Sorted (split σ m) := by
  rw [Sorted, split, List.pairwise_reverse, List.pairwise_map]
  refine List.pairwise_lt_range.imp fun {i j} hij => ?_
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  omega

theorem Sorted.weight_add_le {F : List (List Bool)} (hF : Sorted F) {ℓ L : ℕ} (hℓL : ℓ ≤ L)
    (h : ∀ τ ∈ F, ℓ < τ.length ∧ τ.length ≤ L) : weight F + 2⁻¹ ^ L ≤ 2⁻¹ ^ ℓ := by
  induction F generalizing L with
  | nil =>
    rw [weight_nil, zero_add]
    exact pow_le_pow_right_of_le_one' (by norm_num) hℓL
  | cons σ F ih =>
    obtain ⟨hσ, hF'⟩ := List.pairwise_cons.1 hF
    have hσL := h σ List.mem_cons_self
    have h1 := ih hF' (L := σ.length - 1) (by omega) fun τ hτ =>
      ⟨(h τ (List.mem_cons_of_mem _ hτ)).1, by have := hσ τ hτ; omega⟩
    have h2 : (2⁻¹ : ℝ≥0∞) ^ L ≤ 2⁻¹ ^ σ.length :=
      pow_le_pow_right_of_le_one' (by norm_num) hσL.2
    calc weight (σ :: F) + 2⁻¹ ^ L
        ≤ 2⁻¹ ^ σ.length + weight F + 2⁻¹ ^ σ.length := by
          rw [weight_cons]; exact add_le_add_right h2 _
      _ = weight F + 2⁻¹ ^ (σ.length - 1) := by
          rw [add_comm _ (weight F), add_assoc]
          congr 1
          obtain ⟨k, hk⟩ : ∃ k, σ.length = k + 1 := ⟨σ.length - 1, by omega⟩
          rw [hk, inv_two_pow_succ_add_self, Nat.add_sub_cancel]
      _ ≤ 2⁻¹ ^ ℓ := h1

/-- **Distinct lengths.** A sorted free list all of whose words are longer than `ℓ` weighs less
than `2^{-ℓ}`. -/
theorem Sorted.weight_lt {F : List (List Bool)} (hF : Sorted F) {ℓ : ℕ}
    (h : ∀ τ ∈ F, ℓ < τ.length) : weight F < 2⁻¹ ^ ℓ := by
  rcases F with - | ⟨σ, F⟩
  · exact ENNReal.pow_pos (by simp) _
  · have hle := hF.weight_add_le (L := σ.length) (h σ List.mem_cons_self).le fun τ hτ =>
      ⟨h τ hτ, by
        rcases List.mem_cons.1 hτ with rfl | hτ'
        · exact le_rfl
        · exact ((List.pairwise_cons.1 hF).1 τ hτ').le⟩
    have hfin : weight (σ :: F) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (le_self_add.trans hle)
    exact (ENNReal.lt_add_right hfin (by simp)).trans_le hle

/-- Replacing the free word `σ` by the pieces of `σ` after removing `σ0^m` keeps the free list
sorted and an antichain; the new free words are incomparable with `σ0^m`; every new free word
extends an old one. -/
theorem transition {A B : List (List Bool)} {σ : List Bool} {m : ℕ}
    (hs : Sorted (A ++ σ :: B)) (ha : Antichain (A ++ σ :: B))
    (hA : ∀ τ ∈ A, σ.length + m < τ.length) :
    Sorted (A ++ (split σ m ++ B)) ∧ Antichain (A ++ (split σ m ++ B)) ∧
      (∀ τ ∈ A ++ (split σ m ++ B), Incomp τ (σ ++ List.replicate m false)) ∧
      ∀ τ ∈ A ++ (split σ m ++ B), ∃ a ∈ A ++ σ :: B, a <+: τ := by
  obtain ⟨hAs, hσB, hAB⟩ := List.pairwise_append.1 hs
  obtain ⟨hσ, hBs⟩ := List.pairwise_cons.1 hσB
  have hσmem : σ ∈ A ++ σ :: B := by simp
  have hpre : ∀ j, σ <+: σ ++ (List.replicate j false ++ [true]) := fun j => List.prefix_append _ _
  -- every new free word is an old one other than `σ`, or a piece of `σ`
  have hcls : ∀ τ ∈ A ++ (split σ m ++ B), (τ ∈ A ++ σ :: B ∧ Incomp τ σ) ∨
      ∃ j < m, τ = σ ++ (List.replicate j false ++ [true]) := by
    intro τ hτ
    rcases List.mem_append.1 hτ with h | h
    · exact .inl ⟨by simp [h], ha τ (by simp [h]) σ hσmem fun e => by
        have := hA τ h; rw [e] at this; omega⟩
    rcases List.mem_append.1 h with h | h
    · exact .inr (mem_split.1 h)
    · exact .inl ⟨by simp [h], ha τ (by simp [h]) σ hσmem fun e => by
        have := hσ τ h; rw [e] at this; omega⟩
  have hpp : ∀ j k, j < k → Incomp (σ ++ (List.replicate j false ++ [true]))
      (σ ++ (List.replicate k false ++ [true])) := fun j k hjk =>
    incomp_of_getElem? (i := σ.length + j) (x := true) (y := false)
      (by simp) (by simp [List.getElem?_append, hjk]) (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine List.pairwise_append.2 ⟨hAs, List.pairwise_append.2 ⟨sorted_split σ m, hBs, ?_⟩, ?_⟩
    · intro a ha' b hb
      obtain ⟨j, -, rfl⟩ := mem_split.1 ha'
      have := hσ b hb
      simp only [List.length_append]
      omega
    · intro a ha' b hb
      rcases List.mem_append.1 hb with h | h
      · obtain ⟨j, hj, rfl⟩ := mem_split.1 h
        have := hA a ha'
        simp only [List.length_append, List.length_replicate, List.length_singleton]
        omega
      · exact hAB a ha' b (List.mem_cons_of_mem _ h)
  · intro a ha' b hb hab
    rcases hcls a ha' with ⟨haF, haσ⟩ | ⟨j, hj, rfl⟩ <;>
      rcases hcls b hb with ⟨hbF, hbσ⟩ | ⟨k, hk, rfl⟩
    · exact ha a haF b hbF hab
    · exact haσ.of_prefix (hpre k)
    · exact (hbσ.of_prefix (hpre j)).symm
    · rcases lt_trichotomy j k with h | h | h
      · exact hpp j k h
      · exact absurd (by rw [h]) hab
      · exact (hpp k j h).symm
  · intro τ hτ
    rcases hcls τ hτ with ⟨-, hτσ⟩ | ⟨j, hj, rfl⟩
    · exact hτσ.of_prefix (List.prefix_append _ _)
    · exact incomp_of_getElem? (i := σ.length + j) (x := true) (y := false)
        (by simp) (by simp [hj]) (by simp)
  · intro τ hτ
    rcases hcls τ hτ with ⟨hτF, -⟩ | ⟨j, hj, rfl⟩
    · exact ⟨τ, hτF, List.prefix_rfl⟩
    · exact ⟨σ, hσmem, hpre j⟩

/-! ### One step of the allocator -/

/-- Serve one request from the free list `F`: the codeword (if the request is `some ℓ` and some
free word has length at most `ℓ`) and the new free list. -/
def step (F : List (List Bool)) : Option ℕ → Option (List Bool) × List (List Bool)
  | none => (none, F)
  | some ℓ =>
    match F.dropWhile fun σ => decide (ℓ < σ.length) with
    | [] => (none, F)
    | σ :: B => (some (σ ++ List.replicate (ℓ - σ.length) false),
        F.takeWhile (fun σ => decide (ℓ < σ.length)) ++ (split σ (ℓ - σ.length) ++ B))

theorem step_some_cases (F : List (List Bool)) (ℓ : ℕ) :
    ((∀ τ ∈ F, ℓ < τ.length) ∧ step F (some ℓ) = (none, F)) ∨
      ∃ A σ B m, F = A ++ σ :: B ∧ (∀ τ ∈ A, ℓ < τ.length) ∧ ℓ = σ.length + m ∧
        step F (some ℓ) = (some (σ ++ List.replicate m false), A ++ (split σ m ++ B)) := by
  rcases h : F.dropWhile (fun σ => decide (ℓ < σ.length)) with - | ⟨σ, B⟩
  · refine .inl ⟨?_, by simp only [step, h]⟩
    simpa using List.dropWhile_eq_nil_iff.1 h
  · refine .inr ⟨F.takeWhile fun σ => decide (ℓ < σ.length), σ, B, ℓ - σ.length, ?_, ?_, ?_,
      by simp only [step, h]⟩
    · rw [← h, List.takeWhile_append_dropWhile]
    · intro τ hτ
      simpa using List.mem_takeWhile_imp hτ
    · have := List.head_dropWhile_not (fun σ : List Bool => decide (ℓ < σ.length)) (l := F)
        (by simp [h])
      simp only [h, List.head_cons, decide_eq_false_iff_not] at this
      omega

/-- What one step does to a sorted antichain. -/
theorem step_spec {F : List (List Bool)} (hs : Sorted F) (ha : Antichain F) (o : Option ℕ) :
    Sorted (step F o).2 ∧ Antichain (step F o).2 ∧
      (∀ τ ∈ (step F o).2, ∃ a ∈ F, a <+: τ) ∧
      (∀ w, (step F o).1 = some w →
        o = some w.length ∧ (∃ a ∈ F, a <+: w) ∧ ∀ τ ∈ (step F o).2, Incomp τ w) ∧
      weight (step F o).2 + reqWeight ((step F o).1.map List.length) = weight F := by
  rcases o with - | ℓ
  · exact ⟨hs, ha, fun τ hτ => ⟨τ, hτ, List.prefix_rfl⟩, fun w hw => by simp [step] at hw,
      by simp [step]⟩
  rcases step_some_cases F ℓ with ⟨-, h⟩ | ⟨A, σ, B, m, rfl, hA, rfl, h⟩
  · rw [h]
    exact ⟨hs, ha, fun τ hτ => ⟨τ, hτ, List.prefix_rfl⟩, fun w hw => by simp at hw, by simp⟩
  · rw [h]
    obtain ⟨h1, h2, h3, h4⟩ := transition hs ha hA
    refine ⟨h1, h2, h4, ?_, ?_⟩
    · rintro w hw
      obtain rfl := Option.some_injective _ hw
      exact ⟨by simp, ⟨σ, by simp, List.prefix_append _ _⟩, h3⟩
    · simp only [weight_append, weight_cons, Option.map_some, reqWeight_some, List.length_append,
        List.length_replicate]
      rw [← weight_split σ m]
      ring

/-! ### The allocator -/

/-- The free list before stage `n` of the request stream `r`. -/
def free (r : ℕ → Option ℕ) : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (step (free r n) (r n)).2

/-- The codeword the allocator gives to request `n` of the stream `r` (`none` if stage `n` has no
request, or the request does not fit). -/
def code (r : ℕ → Option ℕ) (n : ℕ) : Option (List Bool) := (step (free r n) (r n)).1

theorem sorted_antichain_free (r : ℕ → Option ℕ) (n : ℕ) :
    Sorted (free r n) ∧ Antichain (free r n) := by
  induction n with
  | zero =>
    refine ⟨List.pairwise_singleton _ _, fun a ha b hb hab => ?_⟩
    rw [free, List.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | succ n ih => exact ⟨(step_spec ih.1 ih.2 _).1, (step_spec ih.1 ih.2 _).2.1⟩

theorem step_free_spec (r : ℕ → Option ℕ) (n : ℕ) :
    (∀ τ ∈ free r (n + 1), ∃ a ∈ free r n, a <+: τ) ∧
      (∀ w, code r n = some w →
        r n = some w.length ∧ (∃ a ∈ free r n, a <+: w) ∧ ∀ τ ∈ free r (n + 1), Incomp τ w) ∧
      weight (free r (n + 1)) + reqWeight ((code r n).map List.length) = weight (free r n) :=
  (step_spec (sorted_antichain_free r n).1 (sorted_antichain_free r n).2 (r n)).2.2

/-- The answer to a request has the requested length. -/
theorem code_length {r : ℕ → Option ℕ} {n : ℕ} {w : List Bool} (h : code r n = some w) :
    r n = some w.length :=
  ((step_free_spec r n).2.1 w h).1

/-- A codeword stays incomparable with every later free word. -/
theorem incomp_free_code {r : ℕ → Option ℕ} {i n : ℕ} {w : List Bool} (hin : i < n)
    (h : code r i = some w) : ∀ τ ∈ free r n, Incomp τ w := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro τ hτ
    rcases Nat.lt_succ_iff_lt_or_eq.1 hin with hlt | rfl
    · obtain ⟨a, ha, haτ⟩ := (step_free_spec r n).1 τ hτ
      exact ((ih hlt a ha).symm.of_prefix haτ).symm
    · exact ((step_free_spec r i).2.1 w h).2.2 τ hτ

theorem incomp_code_of_lt {r : ℕ → Option ℕ} {i j : ℕ} {w w' : List Bool} (hij : i < j)
    (hi : code r i = some w) (hj : code r j = some w') : Incomp w w' := by
  obtain ⟨a, ha, haw⟩ := ((step_free_spec r j).2.1 w' hj).2.1
  exact (incomp_free_code hij hi a ha).symm.of_prefix haw

/-- **Prefix-freeness.** No codeword is a prefix of the codeword of another stage (in
particular, different stages get different codewords). This holds for every request stream. -/
theorem eq_of_code_prefix {r : ℕ → Option ℕ} {i j : ℕ} {w w' : List Bool}
    (hi : code r i = some w) (hj : code r j = some w') (hpre : w <+: w') : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hpre (incomp_code_of_lt h hi hj).1
  · exact h
  · exact absurd hpre (incomp_code_of_lt h hj hi).2

/-- The set of codewords is prefix-free. -/
theorem isPrefixFree_range_code (r : ℕ → Option ℕ) :
    InformationTheory.IsPrefixFree {w | ∃ n, code r n = some w} := by
  rintro w ⟨i, hi⟩ w' ⟨j, hj⟩ hpre
  obtain rfl := eq_of_code_prefix hi hj hpre
  exact Option.some_injective _ (hi.symm.trans hj)

/-- **Conservation of weight.** The free weight and the weight of the codewords given out so far
add up to `1`. -/
theorem weight_free_add_sum (r : ℕ → Option ℕ) (n : ℕ) :
    weight (free r n) + ∑ i ∈ Finset.range n, reqWeight ((code r i).map List.length) = 1 := by
  induction n with
  | zero => simp [free]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range n, _), ← add_assoc,
      (step_free_spec r n).2.2, ih]

/-- **Kraft's inequality** for the codewords given out. -/
theorem sum_reqWeight_code_le_one (r : ℕ → Option ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, reqWeight ((code r i).map List.length) ≤ 1 :=
  le_add_self.trans (weight_free_add_sum r n).le

theorem weight_free_le_one (r : ℕ → Option ℕ) (n : ℕ) : weight (free r n) ≤ 1 :=
  le_self_add.trans (weight_free_add_sum r n).le

theorem reqWeight_code_le (r : ℕ → Option ℕ) (i : ℕ) :
    reqWeight ((code r i).map List.length) ≤ reqWeight (r i) := by
  rcases h : code r i with - | w
  · simp
  · rw [code_length h]; simp

/-- A request is served exactly when it fits in the free weight. -/
theorem isSome_code_iff (r : ℕ → Option ℕ) (n : ℕ) :
    (code r n).isSome ↔ ∃ ℓ, r n = some ℓ ∧ 2⁻¹ ^ ℓ ≤ weight (free r n) := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
    refine ⟨w.length, code_length hw, ?_⟩
    rw [← (step_free_spec r n).2.2, hw]
    exact le_add_self
  · rintro ⟨ℓ, hℓ, hle⟩
    rcases step_some_cases (free r n) ℓ with ⟨hall, -⟩ | ⟨A, σ, B, m, -, -, -, h⟩
    · exact absurd hle (not_le.2 ((sorted_antichain_free r n).1.weight_lt hall))
    · rw [code, hℓ, h]; rfl

/-- **Kraft–Chaitin theorem**, combinatorial form. If the requests up to and including stage `n`
have total weight at most `1`, then request `n` is served. -/
theorem exists_code {r : ℕ → Option ℕ} {n ℓ : ℕ} (hn : r n = some ℓ)
    (hsum : ∑ i ∈ Finset.range (n + 1), reqWeight (r i) ≤ 1) : ∃ w, code r n = some w := by
  refine Option.isSome_iff_exists.1 ((isSome_code_iff r n).2 ⟨ℓ, hn, ?_⟩)
  rw [Finset.sum_range_succ, hn, reqWeight_some] at hsum
  have hfin : ∑ i ∈ Finset.range n, reqWeight (r i) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hsum)
  have h1 : ∑ i ∈ Finset.range n, reqWeight (r i) + 2⁻¹ ^ ℓ ≤
      ∑ i ∈ Finset.range n, reqWeight (r i) + weight (free r n) :=
    calc _ ≤ 1 := hsum
      _ = weight (free r n) + ∑ i ∈ Finset.range n, reqWeight ((code r i).map List.length) :=
        (weight_free_add_sum r n).symm
      _ ≤ _ := by
        rw [add_comm]
        exact add_le_add_left (Finset.sum_le_sum fun i _ => reqWeight_code_le r i) _
  exact (ENNReal.add_le_add_iff_left hfin).1 h1

/-- **Kraft–Chaitin theorem** for a sequence of lengths: if every partial Kraft sum of `ℓ` is at
most `1`, the allocator gives stage `n` a codeword of length `ℓ n`, and the codewords of
different stages are incomparable. -/
theorem exists_code_of_lengths {ℓ : ℕ → ℕ}
    (h : ∀ n, ∑ i ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ ℓ i ≤ 1) :
    ∃ w : ℕ → List Bool, (∀ n, code (fun i => some (ℓ i)) n = some (w n)) ∧
      (∀ n, (w n).length = ℓ n) ∧ ∀ i j, w i <+: w j → i = j := by
  have hex : ∀ n, ∃ w, code (fun i => some (ℓ i)) n = some w := fun n =>
    exists_code rfl (h (n + 1))
  choose w hw using hex
  exact ⟨w, hw,
    fun n => (Option.some_injective _ (code_length (r := fun i => some (ℓ i)) (hw n))).symm,
    fun i j => eq_of_code_prefix (hw i) (hw j)⟩

/-- **Online.** The free list before stage `n` depends only on the requests before stage `n`. -/
theorem free_congr {r r' : ℕ → Option ℕ} {n : ℕ} (h : ∀ i < n, r i = r' i) :
    free r n = free r' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [free, free, ih fun i hi => h i (Nat.lt_succ_of_lt hi), h n n.lt_succ_self]

/-- **Online.** The codeword of stage `n` depends only on the requests up to stage `n`. -/
theorem code_congr {r r' : ℕ → Option ℕ} {n : ℕ} (h : ∀ i ≤ n, r i = r' i) :
    code r n = code r' n := by
  rw [code, code, free_congr fun i hi => h i hi.le, h n le_rfl]

/-! ### Computability -/

theorem primrec_replicate_false : Primrec fun j : ℕ => List.replicate j false :=
  (Primrec.list_map Primrec.list_range (Primrec.const false).to₂).of_eq fun j => by simp

theorem primrec_split : Primrec₂ split :=
  Primrec.list_reverse.comp (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.list_append.comp (primrec_replicate_false.comp Primrec.snd)
        (Primrec.const [true]))).to₂)

theorem primrec_step : Primrec₂ step := by
  have hidx : Primrec fun a : List (List Bool) × ℕ =>
      a.1.findIdx fun σ => !decide (a.2 < σ.length) :=
    Primrec.list_findIdx Primrec.fst (Primrec.not.comp
      (Primrec.nat_lt.decide.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd))).to₂
  have hm : Primrec fun b : (List (List Bool) × ℕ) × List Bool × List (List Bool) =>
      b.1.2 - b.2.1.length :=
    Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
  have hσ : Primrec fun b : (List (List Bool) × ℕ) × List Bool × List (List Bool) => b.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hsome : Primrec₂ fun (F : List (List Bool)) (ℓ : ℕ) => step F (some ℓ) := by
    refine (Primrec.list_casesOn
      (f := fun a : List (List Bool) × ℕ =>
        a.1.drop (a.1.findIdx fun σ => !decide (a.2 < σ.length)))
      (g := fun a => ((none : Option (List Bool)), a.1))
      (h := fun a b => (some (b.1 ++ List.replicate (a.2 - b.1.length) false),
        a.1.take (a.1.findIdx fun σ => !decide (a.2 < σ.length)) ++
          (split b.1 (a.2 - b.1.length) ++ b.2)))
      (Primrec.list_drop.comp hidx Primrec.fst)
      ((Primrec.const none).pair Primrec.fst)
      (Primrec.pair
        (Primrec.option_some.comp (Primrec.list_append.comp hσ (primrec_replicate_false.comp hm)))
        (Primrec.list_append.comp
          (Primrec.list_take.comp (hidx.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
          (Primrec.list_append.comp (primrec_split.comp hσ hm)
            (Primrec.snd.comp Primrec.snd))))).of_eq fun a => ?_
    simp only [step, List.takeWhile_eq_take_findIdx_not, List.dropWhile_eq_drop_findIdx_not]
    rcases List.drop _ a.1 with - | ⟨σ, B⟩ <;> rfl
  refine (Primrec.option_casesOn Primrec.snd ((Primrec.const none).pair Primrec.fst)
    (hsome.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun a => ?_
  rcases a with ⟨F, - | ℓ⟩ <;> rfl

/-- The free lists of a computable request stream are computable. -/
theorem computable_free {r : ℕ → Option ℕ} (hr : Computable r) : Computable (free r) := by
  have hh : Computable₂ fun (_ : ℕ) (p : ℕ × List (List Bool)) => (step p.2 (r p.1)).2 :=
    Computable.snd.comp (primrec_step.to_comp.comp (Computable.snd.comp Computable.snd)
      (hr.comp (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec Computable.id (Computable.const [[]]) hh).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [free, ← ih]; rfl

/-- **Kraft–Chaitin, computability.** The codewords of a computable request stream are
computable. -/
theorem computable_code {r : ℕ → Option ℕ} (hr : Computable r) : Computable (code r) :=
  Computable.fst.comp (primrec_step.to_comp.comp (computable_free hr) hr)

/-! ### Requests with outputs -/

/-- The lengths requested by a stream of requests `(k, x)`: "a program of length `k` for `x`". -/
def lengths {α : Type} (r : ℕ → Option (ℕ × α)) (n : ℕ) : Option ℕ := (r n).map Prod.fst

/-- The partial map sending the codeword of request `(k, x)` to `x`. -/
def requestRun {α : Type} (r : ℕ → Option (ℕ × α)) (q : List Bool) : Part α :=
  Nat.rfindOpt fun n => if code (lengths r) n = some q then (r n).map Prod.snd else none

theorem mem_requestRun {α : Type} {r : ℕ → Option (ℕ × α)} {q : List Bool} {x : α} :
    x ∈ requestRun r q ↔ ∃ n, code (lengths r) n = some q ∧ r n = some (q.length, x) := by
  have hf : ∀ n y, (y ∈ if code (lengths r) n = some q then (r n).map Prod.snd else none) ↔
      code (lengths r) n = some q ∧ r n = some (q.length, y) := by
    intro n y
    split_ifs with h
    · have hl := code_length h
      rw [lengths] at hl
      rcases hrn : r n with - | ⟨k, z⟩
      · simp [hrn] at hl
      · simp only [hrn, Option.map_some, Option.some.injEq] at hl
        simp [h, hl]
    · simp [h]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec h
    exact ⟨n, (hf n x).1 hn⟩
  · rintro ⟨n, hn⟩
    have hdom : (requestRun r q).Dom := Nat.rfindOpt_dom.2 ⟨n, x, (hf n x).2 hn⟩
    obtain ⟨m, hm⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
    have hm' := (hf m _).1 hm
    obtain rfl := eq_of_code_prefix hm'.1 hn.1 List.prefix_rfl
    have hx := hm'.2.symm.trans hn.2
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hx
    exact hx ▸ Part.get_mem hdom

theorem isPrefixFree_dom_requestRun {α : Type} (r : ℕ → Option (ℕ × α)) :
    InformationTheory.IsPrefixFree {q | (requestRun r q).Dom} := by
  intro q hq q' hq' hpre
  obtain ⟨n, hn, -⟩ := mem_requestRun.1 (Part.get_mem hq)
  obtain ⟨n', hn', -⟩ := mem_requestRun.1 (Part.get_mem hq')
  obtain rfl := eq_of_code_prefix hn hn' hpre
  exact Option.some_injective _ (hn.symm.trans hn')

theorem partrec_requestRun {α : Type} [Primcodable α] {r : ℕ → Option (ℕ × α)} (hr : Computable r) :
    Partrec (requestRun r) := by
  have hcode : Computable (code (lengths r)) :=
    computable_code (Computable.option_map hr (Computable.fst.comp Computable.snd).to₂)
  have hf : Computable₂ fun (q : List Bool) (n : ℕ) =>
      if code (lengths r) n = some q then (r n).map Prod.snd else none := by
    refine (Computable.cond
      (c := fun a : List Bool × ℕ => decide (code (lengths r) a.2 = some a.1))
      (Primrec.eq.decide.to_comp.comp (hcode.comp Computable.snd)
        (Computable.option_some.comp Computable.fst))
      (Computable.option_map (hr.comp Computable.snd) (Computable.snd.comp Computable.snd).to₂)
      (Computable.const none)).of_eq fun a => ?_
    simp only [Bool.cond_decide]
  exact Partrec.rfindOpt hf

end KraftChaitin

/-! ### The prefix machine of a request stream -/

namespace PrefixMachine

open KraftChaitin

variable {α : Type} [Primcodable α]

/-- The prefix machine of a computable stream of requests `(k, x)`: its programs are the
codewords the Kraft–Chaitin allocator gives to the requests, and the program of request `(k, x)`
outputs `x`. -/
def ofRequests (r : ℕ → Option (ℕ × α)) (hr : Computable r) : PrefixMachine α where
  run := requestRun r
  prefixFree := isPrefixFree_dom_requestRun r
  comp := partrec_requestRun hr

/-- The programs of `ofRequests r` are exactly the codewords of served requests, and each has the
requested length and output. -/
theorem mem_run_ofRequests {r : ℕ → Option (ℕ × α)} {hr : Computable r} {q : List Bool} {x : α} :
    x ∈ (ofRequests r hr).run q ↔
      ∃ n, KraftChaitin.code (lengths r) n = some q ∧ r n = some (q.length, x) :=
  mem_requestRun

/-- **Kraft–Chaitin theorem**, machine form. If the requests of a computable stream have total
weight at most `1`, then every request `(k, x)` in the stream is honoured: the machine
`ofRequests r` has a program of length `k` for `x`. -/
theorem exists_program_ofRequests {r : ℕ → Option (ℕ × α)} (hr : Computable r)
    (hsum : ∑' i, reqWeight (lengths r i) ≤ 1) {n k : ℕ} {x : α} (h : r n = some (k, x)) :
    ∃ q : List Bool, q.length = k ∧ x ∈ (ofRequests r hr).run q := by
  have hn : lengths r n = some k := by simp [lengths, h]
  obtain ⟨w, hw⟩ := KraftChaitin.exists_code hn ((sum_le_tsum _).trans hsum)
  have hlen : w.length = k := (Option.some_injective _ ((code_length hw).symm.trans hn))
  exact ⟨w, hlen, mem_run_ofRequests.2 ⟨n, hw, by rw [h, hlen]⟩⟩

/-- A request `(k, x)` in a stream of total weight at most `1` bounds the prefix complexity of `x`
on `ofRequests r` by `k`. -/
theorem KP_ofRequests_le {r : ℕ → Option (ℕ × α)} (hr : Computable r)
    (hsum : ∑' i, reqWeight (lengths r i) ≤ 1) {n k : ℕ} {x : α} (h : r n = some (k, x)) :
    (ofRequests r hr).KP x ≤ k := by
  obtain ⟨q, rfl, hq⟩ := exists_program_ofRequests hr hsum h
  exact KP_le _ hq

end PrefixMachine

/-! ### Instances -/

section Examples

open KraftChaitin

/-- Requests for lengths `2, 1, -, 3, 3` (total weight `1`) are all served, in order, by
`00, 1, -, 010, 011`. -/
example : (List.range 5).map (code fun i => [some 2, some 1, none, some 3, some 3][i]?.join) =
    [some [false, false], some [true], none, some [false, true, false],
      some [false, true, true]] := by
  decide

/-- Kraft's inequality is necessary: after two requests for length `1` the weight is used up,
and a third request (of any length, here `5`) is refused. -/
example : code (fun i => [some 1, some 1, some 5][i]?.join) 2 = none := by decide

/-- The lengths `ℓ i = i + 1` satisfy the hypothesis of `exists_code_of_lengths`. -/
example : ∃ w : ℕ → List Bool, (∀ n, (w n).length = n + 1) ∧ ∀ i j, w i <+: w j → i = j := by
  obtain ⟨w, -, hlen, hpf⟩ := exists_code_of_lengths (ℓ := fun i => i + 1) fun n =>
    (sum_le_tsum _).trans (by rw [ENNReal.tsum_geometric_add_one]; simp)
  exact ⟨w, hlen, hpf⟩

/-- The request stream `(n + 1, n)` has total weight `1`, so `ofRequests` gives a prefix machine
on which `n : ℕ` has complexity at most `n + 1`. -/
example : ∃ V : PrefixMachine ℕ, ∀ n : ℕ, V.KP n ≤ n + 1 := by
  have hr : Computable fun n : ℕ => some (n + 1, n) :=
    Computable.option_some.comp (Computable.pair Computable.succ Computable.id)
  refine ⟨.ofRequests _ hr, fun n => ?_⟩
  have := PrefixMachine.KP_ofRequests_le hr (n := n) (k := n + 1) (x := n) (by
    simp only [lengths, Option.map_some, reqWeight_some]
    rw [ENNReal.tsum_geometric_add_one]; simp) rfl
  exact_mod_cast this

end Examples

end SOA.Solomonoff

#print axioms SOA.Solomonoff.KraftChaitin.exists_code
#print axioms SOA.Solomonoff.KraftChaitin.eq_of_code_prefix
#print axioms SOA.Solomonoff.KraftChaitin.computable_code
#print axioms SOA.Solomonoff.PrefixMachine.KP_ofRequests_le
