import SOA.Logic.ArithPA.PolySigma1.BnumCode
import SOA.Logic.ArithPA.PolySigma1.Pack

set_option autoImplicit false

/-!
# The numeral bank

Inside any model `V` of `𝗜𝚺₁`, a *bank* is a `β`-array of closed term records (`NumBaseV`). For
every `e : V` a bank can be extended by at most `2 * ‖e‖` records so that it contains the binary
numeral of `e`, together with a *relative parse block* (`NumBlockV`): the token string of the
numeral, each token with the length of the subterm it starts and the term record it denotes, and
a Horner array whose first entry is `bnumCodeV e`.

* `beta_splice`: a `β`-array made of a list, a definable function and another list;
* `numBank_extend`: one more numeral in a bank;
* `numBank_vec`: a bank holding finitely many numerals.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Arrays given by lists -/

open Classical in
/-- The function taking the values of `l` at `s, s + 1, …` (the last one from there on). -/
noncomputable def listFn : List V → V → V → V
  | [], _, _ => 0
  | a :: l, s, i => if i < s + 1 then a else listFn l (s + 1) i

open Classical in
lemma listFn_definable (l : List V) (s : V) : 𝚺ᴬ₁-Function₁ (listFn l s) := by
  induction l generalizing s with
  | nil =>
    have h : listFn ([] : List V) s = fun _ => 0 := by funext i; rfl
    rw [h]; definability
  | cons a l ih =>
    have h : listFn (a :: l) s = fun i => if i < s + 1 then a else listFn l (s + 1) i := by
      funext i; rfl
    rw [h]
    exact definable_ite_lt (s + 1) (f := fun _ => a) (by definability) (ih (s + 1))

lemma listFn_get (l : List V) (s : V) (k : ℕ) (v : V) (hk : l[k]? = some v) :
    listFn l s (s + (k : V)) = v := by
  induction l generalizing s k with
  | nil => simp at hk
  | cons a l ih =>
    cases k with
    | zero =>
      have ha : a = v := by simpa using hk
      simp [listFn, ha]
    | succ k =>
      have h : s + ((k + 1 : ℕ) : V) = (s + 1) + (k : V) := by push_cast; ring
      have hnlt : ¬ (s + 1 + (k : V) < s + 1) := not_lt.mpr le_self_add
      rw [h]
      simp only [listFn, hnlt, ↓reduceIte]
      exact ih (s + 1) k (by simpa using hk)

open Classical in
/-- A `β`-array consisting of the list `pre`, then `n` values of a definable function, then the
list `post`. -/
theorem beta_splice (pre : List V) {g : V → V} (hg : 𝚺ᴬ₁-Function₁ g) (n : V) (post : List V) :
    ∃ c d : V,
      (∀ (k : ℕ) (v : V), pre[k]? = some v → beta c d (k : V) = v) ∧
      (∀ i < n, beta c d ((pre.length : V) + i) = g i) ∧
      (∀ (k : ℕ) (v : V), post[k]? = some v → beta c d ((pre.length : V) + n + (k : V)) = v) := by
  have hf : 𝚺ᴬ₁-Function₁ (fun i : V => if i < (pre.length : V) then listFn pre 0 i
      else if i < (pre.length : V) + n then g (i - (pre.length : V))
      else listFn post ((pre.length : V) + n) i) :=
    definable_ite_lt _ (listFn_definable pre 0)
      (definable_ite_lt _ (by definability) (listFn_definable post _))
  obtain ⟨c, d, h⟩ := beta_realize hf ((pre.length : V) + n + (post.length : V))
  refine ⟨c, d, fun k v hk => ?_, fun i hi => ?_, fun k v hk => ?_⟩
  · have hkl : k < pre.length := (List.getElem?_eq_some_iff.mp hk).1
    have hlt : (k : V) < (pre.length : V) := by exact_mod_cast hkl
    rw [h _ (lt_of_lt_of_le hlt (le_trans le_self_add le_self_add))]
    simp only [hlt, ↓reduceIte]
    simpa using listFn_get pre 0 k v hk
  · have hge : ¬ ((pre.length : V) + i < (pre.length : V)) := not_lt.mpr le_self_add
    have hlt : (pre.length : V) + i < (pre.length : V) + n := by simpa using hi
    rw [h _ (lt_of_lt_of_le hlt le_self_add)]
    simp only [hge, hlt, ↓reduceIte, add_tsub_cancel_left]
  · have hkl : k < post.length := (List.getElem?_eq_some_iff.mp hk).1
    have hge1 : ¬ ((pre.length : V) + n + (k : V) < (pre.length : V)) :=
      not_lt.mpr (by rw [add_assoc]; exact le_self_add)
    have hge2 : ¬ ((pre.length : V) + n + (k : V) < (pre.length : V) + n) :=
      not_lt.mpr le_self_add
    have hlt : (k : V) < (post.length : V) := by exact_mod_cast hkl
    rw [h _ (by simpa using hlt)]
    simp only [hge1, hge2, ↓reduceIte]
    exact listFn_get post _ k v hk

/-- A `β`-array with the given finite list of values. -/
lemma beta_list (l : List V) :
    ∃ c d : V, ∀ (k : ℕ) (v : V), l[k]? = some v → beta c d (k : V) = v := by
  obtain ⟨c, d, h, -, -⟩ := beta_splice l (g := fun _ : V => (0 : V)) (by definability) 0 []
  exact ⟨c, d, h⟩

/-- A `β`-array extending the first `n` entries of another by a list. -/
lemma beta_append (c d n : V) (post : List V) :
    ∃ c' d' : V, (∀ i < n, beta c' d' i = beta c d i) ∧
      ∀ (k : ℕ) (v : V), post[k]? = some v → beta c' d' (n + (k : V)) = v := by
  obtain ⟨c', d', -, h2, h3⟩ :=
    beta_splice [] (g := fun i : V => beta c d i) (by definability) n post
  exact ⟨c', d', fun i hi => by simpa using h2 i hi, fun k v hv => by simpa using h3 k v hv⟩

/-! ### Small arithmetic -/

lemma exp_five_eq : Exp.exp (5 : V) = 32 := by
  have h1 : (5 : V) = 4 + 1 := by norm_num
  have h2 : (4 : V) = 3 + 1 := by norm_num
  have h3 : (3 : V) = 2 + 1 := by norm_num
  have h4 : (2 : V) = 1 + 1 := by norm_num
  have h5 : (1 : V) = 0 + 1 := by norm_num
  rw [h1, exp_succ, h2, exp_succ, h3, exp_succ, h4, exp_succ, h5, exp_succ, exp_zero]
  norm_num

lemma lt_succ_cases {x n : V} (h : x < n + 1) : x < n ∨ x = n :=
  lt_or_eq_of_le (le_iff_lt_succ.mpr h)

lemma lt_three_cases {x : V} (h : x < 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat h
  have hm : m < 3 := by exact_mod_cast h
  interval_cases m <;> simp

lemma lt_four_cases {x : V} (h : x < 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat h
  have hm : m < 4 := by exact_mod_cast h
  interval_cases m <;> simp

lemma lt_five_cases {x : V} (h : x < 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat h
  have hm : m < 5 := by exact_mod_cast h
  interval_cases m <;> simp

lemma num_lt_add {a b L : V} (h : a < b) : a < b + L := lt_of_lt_of_le h le_self_add

lemma num_le_add {a b L : V} (h : a ≤ b) : a ≤ b + L := le_trans h le_self_add

/-! ### Closed term records -/

/-- A closed term record: `0`, `1`, a sum or a product of earlier records. -/
def NumTermOkV (c d i : V) : Prop :=
  dagT c d i 3 = 0 ∧ dagT c d i 4 = 1 ∧
  (((dagT c d i 0 = 0 ∨ dagT c d i 0 = 1) ∧ dagT c d i 1 = 0 ∧ dagT c d i 2 = 0) ∨
   ((dagT c d i 0 = 4 ∨ dagT c d i 0 = 5) ∧ dagT c d i 1 < i ∧ dagT c d i 2 < i))

/-- A bank: `nT` closed term records, the first three being `0`, `1` and `1 + 1`. -/
def NumBaseV (c d nT : V) : Prop :=
  3 ≤ nT ∧ dagT c d 0 0 = 0 ∧ dagT c d 1 0 = 1 ∧
  dagT c d 2 0 = 4 ∧ dagT c d 2 1 = 1 ∧ dagT c d 2 2 = 1 ∧
  ∀ i < nT, NumTermOkV c d i

lemma NumTermOkV.congr {c d c' d' i : V} (h : NumTermOkV c d i)
    (hk : ∀ k < 5, dagT c' d' i k = dagT c d i k) : NumTermOkV c' d' i := by
  unfold NumTermOkV
  rw [hk 0 (by norm_num), hk 1 (by norm_num), hk 2 (by norm_num), hk 3 (by norm_num),
    hk 4 (by norm_num)]
  exact h

lemma NumBaseV.termRecOk {c d nT : V} (h : NumBaseV c d nT) {i : V} (hi : i < nT) :
    TermRecOkV c d i := by
  obtain ⟨h3, h4, hc⟩ := h.2.2.2.2.2.2 i hi
  rcases hc with ⟨ht, h1, h2⟩ | ⟨ht, h1, h2⟩
  · exact Or.inl ⟨ht, h1, h2, h3, h4⟩
  · have ha := h.2.2.2.2.2.2 _ (lt_trans h1 hi)
    have hb := h.2.2.2.2.2.2 _ (lt_trans h2 hi)
    exact Or.inr (Or.inr (Or.inr ⟨ht, h1, h2,
      Or.inl ⟨le_of_eq (hb.1.trans ha.1.symm), h3.trans ha.1.symm⟩,
      Or.inl ⟨le_of_eq (ha.2.1.trans hb.2.1.symm), h4.trans ha.2.1.symm⟩⟩))

lemma NumBaseV.minBv {c d nT : V} (h : NumBaseV c d nT) {i : V} (hi : i < nT) :
    dagT c d i 3 = 0 := (h.2.2.2.2.2.2 i hi).1

lemma NumBaseV.pos {c d nT : V} (h : NumBaseV c d nT) {i : V} (hi : i < nT) :
    dagT c d i 4 = 1 := (h.2.2.2.2.2.2 i hi).2.1

/-- The bank holding only `0`, `1` and `1 + 1`. -/
theorem numBase_exists : ∃ c d : V, NumBaseV c d 3 := by
  obtain ⟨c, d, h⟩ := beta_list ([0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 4, 1, 1, 0, 1] : List V)
  have key : ∀ (i k : ℕ) (v : V),
      [0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 4, 1, 1, 0, 1][5 * i + k]? = some v →
      dagT c d (i : V) (k : V) = v := fun i k v hv => by
    rw [dagT, show 5 * (i : V) + (k : V) = ((5 * i + k : ℕ) : V) by push_cast; ring]
    exact h _ v hv
  have t00 : dagT c d 0 0 = 0 := by exact_mod_cast key 0 0 0 rfl
  have t01 : dagT c d 0 1 = 0 := by exact_mod_cast key 0 1 0 rfl
  have t02 : dagT c d 0 2 = 0 := by exact_mod_cast key 0 2 0 rfl
  have t03 : dagT c d 0 3 = 0 := by exact_mod_cast key 0 3 0 rfl
  have t04 : dagT c d 0 4 = 1 := by exact_mod_cast key 0 4 1 rfl
  have t10 : dagT c d 1 0 = 1 := by exact_mod_cast key 1 0 1 rfl
  have t11 : dagT c d 1 1 = 0 := by exact_mod_cast key 1 1 0 rfl
  have t12 : dagT c d 1 2 = 0 := by exact_mod_cast key 1 2 0 rfl
  have t13 : dagT c d 1 3 = 0 := by exact_mod_cast key 1 3 0 rfl
  have t14 : dagT c d 1 4 = 1 := by exact_mod_cast key 1 4 1 rfl
  have t20 : dagT c d 2 0 = 4 := by exact_mod_cast key 2 0 4 rfl
  have t21 : dagT c d 2 1 = 1 := by exact_mod_cast key 2 1 1 rfl
  have t22 : dagT c d 2 2 = 1 := by exact_mod_cast key 2 2 1 rfl
  have t23 : dagT c d 2 3 = 0 := by exact_mod_cast key 2 3 0 rfl
  have t24 : dagT c d 2 4 = 1 := by exact_mod_cast key 2 4 1 rfl
  refine ⟨c, d, le_refl _, t00, t10, t20, t21, t22, fun i hi => ?_⟩
  rcases lt_three_cases hi with rfl | rfl | rfl
  · exact ⟨t03, t04, Or.inl ⟨Or.inl t00, t01, t02⟩⟩
  · exact ⟨t13, t14, Or.inl ⟨Or.inr t10, t11, t12⟩⟩
  · exact ⟨t23, t24, Or.inr ⟨Or.inl t20, by rw [t21]; norm_num, by rw [t22]; norm_num⟩⟩

/-! ### Relative parse blocks -/

/-- Field `k` (token, subterm length, term record) of entry `x` of a parse block. -/
noncomputable def blkF (cb db x k : V) : V := beta cb db (3 * x + k)

@[definability, simp] instance blkF_definable : 𝚺ᴬ₁-Function₄ (blkF : V → V → V → V → V) := by
  unfold blkF; definability

/-- Entry `x` of a parse block of length `L` is a correct term-parse entry, positions being
relative to the start of the block. -/
def BlkRecOkV (c d nT cb db L x : V) : Prop :=
  0 < blkF cb db x 1 ∧ x + blkF cb db x 1 ≤ L ∧ blkF cb db x 2 < nT ∧
  ((blkF cb db x 0 = 1 ∧ blkF cb db x 1 = 1 ∧ dagT c d (blkF cb db x 2) 0 = 0) ∨
   (blkF cb db x 0 = 2 ∧ blkF cb db x 1 = 1 ∧ dagT c d (blkF cb db x 2) 0 = 1) ∨
   ((blkF cb db x 0 = 3 ∨ blkF cb db x 0 = 4) ∧ x + 1 < L ∧
     x + 1 + blkF cb db (x + 1) 1 < L ∧
     x + blkF cb db x 1 =
       x + 1 + blkF cb db (x + 1) 1 + blkF cb db (x + 1 + blkF cb db (x + 1) 1) 1 ∧
     dagT c d (blkF cb db x 2) 0 = blkF cb db x 0 + 1 ∧
     dagT c d (blkF cb db x 2) 1 = blkF cb db (x + 1) 2 ∧
     dagT c d (blkF cb db x 2) 2 = blkF cb db (x + 1 + blkF cb db (x + 1) 1) 2))

/-- A parse block of length `L` for one term, with a Horner array `(ch, dh)` over its tokens
whose first entry is `code`. -/
def NumBlockV (c d nT cb db ch dh L code : V) : Prop :=
  0 < L ∧ blkF cb db 0 1 = L ∧ beta ch dh L = 0 ∧ beta ch dh 0 = code ∧
  ∀ x < L, BlkRecOkV c d nT cb db L x ∧
    beta ch dh x = blkF cb db x 0 + 32 * beta ch dh (x + 1)

lemma BlkRecOkV.tok_le {c d nT cb db L x : V} (h : BlkRecOkV c d nT cb db L x) :
    1 ≤ blkF cb db x 0 ∧ blkF cb db x 0 ≤ 4 := by
  rcases h.2.2.2 with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a | a, -⟩ <;> rw [a] <;> constructor <;> norm_num

/-- A parse block entry stays correct when the block is moved by `s` inside a longer block and
the term array is extended. -/
lemma BlkRecOkV.shift {c d nT cb db L c' d' nT' cb' db' L' s y : V}
    (h : BlkRecOkV c d nT cb db L y)
    (hT : ∀ i < nT, ∀ k < 3, dagT c' d' i k = dagT c d i k) (hnT : nT ≤ nT')
    (hB : ∀ z < L, ∀ k < 3, blkF cb' db' (s + z) k = blkF cb db z k)
    (hL : s + L ≤ L') (hy : y < L) :
    BlkRecOkV c' d' nT' cb' db' L' (s + y) := by
  obtain ⟨h1, h2, h3, hc⟩ := h
  have e0 := hB y hy 0 (by norm_num)
  have e1 := hB y hy 1 (by norm_num)
  have e2 := hB y hy 2 (by norm_num)
  have t0 := hT _ h3 0 (by norm_num)
  have t1 := hT _ h3 1 (by norm_num)
  have t2 := hT _ h3 2 (by norm_num)
  have hsL : ∀ {z : V}, z < L → s + z < L' := fun hz =>
    lt_of_lt_of_le (by simpa using hz) hL
  refine ⟨by rw [e1]; exact h1, ?_, by rw [e2]; exact lt_of_lt_of_le h3 hnT, ?_⟩
  · rw [e1, add_assoc]
    exact le_trans (by simpa using h2) hL
  · rcases hc with ⟨a, b, c0⟩ | ⟨a, b, c0⟩ | ⟨a, b1, b2, b3, c0, c1, c2⟩
    · exact Or.inl ⟨by rw [e0]; exact a, by rw [e1]; exact b, by rw [e2, t0]; exact c0⟩
    · exact Or.inr (Or.inl ⟨by rw [e0]; exact a, by rw [e1]; exact b, by rw [e2, t0]; exact c0⟩)
    · have f1 : ∀ k < 3, blkF cb' db' (s + y + 1) k = blkF cb db (y + 1) k := fun k hk => by
        rw [add_assoc]; exact hB _ b1 k hk
      have f2 : ∀ k < 3, blkF cb' db' (s + y + 1 + blkF cb db (y + 1) 1) k =
          blkF cb db (y + 1 + blkF cb db (y + 1) 1) k := fun k hk => by
        rw [show s + y + 1 + blkF cb db (y + 1) 1 = s + (y + 1 + blkF cb db (y + 1) 1) by ring]
        exact hB _ b2 k hk
      refine Or.inr (Or.inr ⟨by rw [e0]; exact a, ?_, ?_, ?_, ?_, ?_, ?_⟩)
      · rw [add_assoc]; exact hsL b1
      · rw [f1 1 (by norm_num),
          show s + y + 1 + blkF cb db (y + 1) 1 = s + (y + 1 + blkF cb db (y + 1) 1) by ring]
        exact hsL b2
      · rw [f1 1 (by norm_num), f2 1 (by norm_num), e1, add_assoc s y, b3]; ring
      · rw [e2, e0, t0]; exact c0
      · rw [e2, t1, f1 2 (by norm_num)]; exact c1
      · rw [e2, t2, f1 1 (by norm_num), f2 2 (by norm_num)]; exact c2

/-- A parse block stays correct when the term array is extended. -/
lemma NumBlockV.ext {c d nT cb db ch dh L code c' d' nT' : V}
    (h : NumBlockV c d nT cb db ch dh L code)
    (hT : ∀ i < nT, ∀ k < 3, dagT c' d' i k = dagT c d i k) (hnT : nT ≤ nT') :
    NumBlockV c' d' nT' cb db ch dh L code := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun x hx => ⟨?_, (h5 x hx).2⟩⟩
  have := (h5 x hx).1.shift (s := 0) (cb' := cb) (db' := db) hT hnT
    (fun z _ k _ => by rw [zero_add]) (le_of_eq (zero_add L)) hx
  rwa [zero_add] at this

lemma BlkRecOkV.one {c d nT cb db L x : V}
    (htok : blkF cb db x 0 = 2) (hsp : blkF cb db x 1 = 1) (hx : x + 1 ≤ L)
    (hn : blkF cb db x 2 < nT) (htag : dagT c d (blkF cb db x 2) 0 = 1) :
    BlkRecOkV c d nT cb db L x :=
  ⟨by rw [hsp]; norm_num, by rw [hsp]; exact hx, hn, Or.inr (Or.inl ⟨htok, hsp, htag⟩)⟩

lemma BlkRecOkV.bin {c d nT cb db L x p sp : V}
    (htok : blkF cb db x 0 = 3 ∨ blkF cb db x 0 = 4) (hsp : blkF cb db x 1 = sp)
    (hpos : 0 < sp) (hle : x + sp ≤ L) (hn : blkF cb db x 2 < nT) (hx1 : x + 1 < L)
    (hp : x + 1 + blkF cb db (x + 1) 1 = p) (hpL : p < L)
    (hend : x + sp = p + blkF cb db p 1)
    (htag : dagT c d (blkF cb db x 2) 0 = blkF cb db x 0 + 1)
    (ha1 : dagT c d (blkF cb db x 2) 1 = blkF cb db (x + 1) 2)
    (ha2 : dagT c d (blkF cb db x 2) 2 = blkF cb db p 2) :
    BlkRecOkV c d nT cb db L x := by
  subst hp; subst hsp
  exact ⟨hpos, hle, hn, Or.inr (Or.inr ⟨htok, hx1, hpL, hend, htag, ha1, ha2⟩)⟩

/-! ### Definability -/

instance numTermOkV_definable : 𝚺ᴬ₁-Relation₃ (NumTermOkV : V → V → V → Prop) := by
  unfold NumTermOkV; definability

instance numBaseV_definable : 𝚺ᴬ₁-Relation₃ (NumBaseV : V → V → V → Prop) := by
  unfold NumBaseV; definability

/-- Field `k` of term record `n`, as a function. -/
noncomputable def termF (c d n k : V) : V := dagT c d n k

@[definability, simp] instance termF_definable : 𝚺ᴬ₁-Function₄ (termF : V → V → V → V → V) := by
  unfold termF; definability

/-- The position after the subterm starting at `x + 1`. -/
noncomputable def blkNext (cb db x : V) : V := x + 1 + blkF cb db (x + 1) 1

@[definability, simp] instance blkNext_definable : 𝚺ᴬ₁-Function₃ (blkNext : V → V → V → V) := by
  unfold blkNext; definability

private lemma blkDef1 :
    Bounding.HierarchySymbol.Definable 𝚺ᴬ₁ (fun v : Fin 7 → V =>
      0 < blkF (v 3) (v 4) (v 6) 1 ∧ v 6 + blkF (v 3) (v 4) (v 6) 1 ≤ v 5 ∧
      blkF (v 3) (v 4) (v 6) 2 < v 2) := by
  definability

private lemma blkDef2 :
    Bounding.HierarchySymbol.Definable 𝚺ᴬ₁ (fun v : Fin 7 → V =>
      blkF (v 3) (v 4) (v 6) 0 = 1 ∧ blkF (v 3) (v 4) (v 6) 1 = 1 ∧
      termF (v 0) (v 1) (blkF (v 3) (v 4) (v 6) 2) 0 = 0) := by
  definability

private lemma blkDef3 :
    Bounding.HierarchySymbol.Definable 𝚺ᴬ₁ (fun v : Fin 7 → V =>
      blkF (v 3) (v 4) (v 6) 0 = 2 ∧ blkF (v 3) (v 4) (v 6) 1 = 1 ∧
      termF (v 0) (v 1) (blkF (v 3) (v 4) (v 6) 2) 0 = 1) := by
  definability

private lemma blkDef4 :
    Bounding.HierarchySymbol.Definable 𝚺ᴬ₁ (fun v : Fin 7 → V =>
      (blkF (v 3) (v 4) (v 6) 0 = 3 ∨ blkF (v 3) (v 4) (v 6) 0 = 4) ∧ v 6 + 1 < v 5 ∧
      blkNext (v 3) (v 4) (v 6) < v 5) := by
  definability

private lemma blkDef5 :
    Bounding.HierarchySymbol.Definable 𝚺ᴬ₁ (fun v : Fin 7 → V =>
      v 6 + blkF (v 3) (v 4) (v 6) 1 =
        blkNext (v 3) (v 4) (v 6) + blkF (v 3) (v 4) (blkNext (v 3) (v 4) (v 6)) 1) := by
  definability

private lemma blkDef6 :
    Bounding.HierarchySymbol.Definable 𝚺ᴬ₁ (fun v : Fin 7 → V =>
      termF (v 0) (v 1) (blkF (v 3) (v 4) (v 6) 2) 0 = blkF (v 3) (v 4) (v 6) 0 + 1 ∧
      termF (v 0) (v 1) (blkF (v 3) (v 4) (v 6) 2) 1 = blkF (v 3) (v 4) (v 6 + 1) 2) := by
  definability

private lemma blkDef7 :
    Bounding.HierarchySymbol.Definable 𝚺ᴬ₁ (fun v : Fin 7 → V =>
      termF (v 0) (v 1) (blkF (v 3) (v 4) (v 6) 2) 2 =
        blkF (v 3) (v 4) (blkNext (v 3) (v 4) (v 6)) 2) := by
  definability

lemma blkRecOkV_definable :
    Bounding.HierarchySymbol.Definable 𝚺ᴬ₁ (fun v : Fin 7 → V =>
      BlkRecOkV (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  refine ((blkDef1 (V := V)).and (blkDef2.or (blkDef3.or
    (blkDef4.and (blkDef5.and (blkDef6.and blkDef7)))))).of_iff (fun v => ?_)
  unfold BlkRecOkV termF blkNext
  tauto

@[definability] lemma BlkRecOkV.definable_comp {k : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin k → V) → V}
    (h₁ : Bounding.HierarchySymbol.DefinableFunction 𝚺ᴬ₁ f₁) (h₂ : Bounding.HierarchySymbol.DefinableFunction 𝚺ᴬ₁ f₂)
    (h₃ : Bounding.HierarchySymbol.DefinableFunction 𝚺ᴬ₁ f₃) (h₄ : Bounding.HierarchySymbol.DefinableFunction 𝚺ᴬ₁ f₄)
    (h₅ : Bounding.HierarchySymbol.DefinableFunction 𝚺ᴬ₁ f₅) (h₆ : Bounding.HierarchySymbol.DefinableFunction 𝚺ᴬ₁ f₆)
    (h₇ : Bounding.HierarchySymbol.DefinableFunction 𝚺ᴬ₁ f₇) :
    Bounding.HierarchySymbol.Definable 𝚺ᴬ₁ (fun v : Fin k → V =>
      BlkRecOkV (f₁ v) (f₂ v) (f₃ v) (f₄ v) (f₅ v) (f₆ v) (f₇ v)) :=
  Bounding.HierarchySymbol.Definable.substitution (f := ![f₁, f₂, f₃, f₄, f₅, f₆, f₇]) blkRecOkV_definable
    (by simp [Fin.forall_fin_succ, h₁, h₂, h₃, h₄, h₅, h₆, h₇])

lemma numBlockV_definable :
    Bounding.HierarchySymbol.Definable 𝚺ᴬ₁ (fun v : Fin 9 → V =>
      NumBlockV (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) := by
  unfold NumBlockV; definability

@[definability] lemma NumBlockV.definable_comp {k : ℕ}
    {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : (Fin k → V) → V}
    (h₁ : Bounding.HierarchySymbol.DefinableFunction 𝚺ᴬ₁ f₁) (h₂ : Bounding.HierarchySymbol.DefinableFunction 𝚺ᴬ₁ f₂)
    (h₃ : Bounding.HierarchySymbol.DefinableFunction 𝚺ᴬ₁ f₃) (h₄ : Bounding.HierarchySymbol.DefinableFunction 𝚺ᴬ₁ f₄)
    (h₅ : Bounding.HierarchySymbol.DefinableFunction 𝚺ᴬ₁ f₅) (h₆ : Bounding.HierarchySymbol.DefinableFunction 𝚺ᴬ₁ f₆)
    (h₇ : Bounding.HierarchySymbol.DefinableFunction 𝚺ᴬ₁ f₇) (h₈ : Bounding.HierarchySymbol.DefinableFunction 𝚺ᴬ₁ f₈)
    (h₉ : Bounding.HierarchySymbol.DefinableFunction 𝚺ᴬ₁ f₉) :
    Bounding.HierarchySymbol.Definable 𝚺ᴬ₁ (fun v : Fin k → V =>
      NumBlockV (f₁ v) (f₂ v) (f₃ v) (f₄ v) (f₅ v) (f₆ v) (f₇ v) (f₈ v) (f₉ v)) :=
  Bounding.HierarchySymbol.Definable.substitution (f := ![f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉])
    numBlockV_definable (by simp [Fin.forall_fin_succ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉])

/-! ### Doubling -/

/-- From the numeral of `q` to the numeral `(1 + 1) * q` of `2 * q`. -/
lemma numBlock_even {c d nT cb db ch dh L code : V} (hb : NumBaseV c d nT)
    (h : NumBlockV c d nT cb db ch dh L code) :
    ∃ c' d' cb' db' ch' dh' : V,
      (∀ i < 5 * nT, beta c' d' i = beta c d i) ∧ NumBaseV c' d' (nT + 1) ∧
      NumBlockV c' d' (nT + 1) cb' db' ch' dh' (4 + L)
        (4 + 32 * (3 + 32 * (2 + 32 * (2 + 32 * code)))) := by
  obtain ⟨hLpos, hsp0, hhL, hh0, hrec⟩ := h
  obtain ⟨h3n, z0, o0, w0, w1, w2, hterms⟩ := hb
  have h1n : (1 : V) < nT := lt_of_lt_of_le (by norm_num) h3n
  have h2n : (2 : V) < nT := lt_of_lt_of_le (by norm_num) h3n
  have htop : blkF cb db 0 2 < nT := (hrec 0 hLpos).1.2.2.1
  obtain ⟨c', d', hT_old, hT_new⟩ := beta_append c d (5 * nT) [5, 2, blkF cb db 0 2, 0, 1]
  obtain ⟨cb', db', hBpre, hBmid, -⟩ :=
    beta_splice [4, 4 + L, nT, 3, 3, 2, 2, 1, 1, 2, 1, 1]
      (g := fun i : V => beta cb db i) (by definability) (3 * L) []
  obtain ⟨ch', dh', hHpre, hHmid, -⟩ :=
    beta_splice [4 + 32 * (3 + 32 * (2 + 32 * (2 + 32 * code))),
        3 + 32 * (2 + 32 * (2 + 32 * code)), 2 + 32 * (2 + 32 * code), 2 + 32 * code]
      (g := fun i : V => beta ch dh i) (by definability) (L + 1) []
  -- terms
  have hTa : ∀ i < nT, ∀ k < 5, dagT c' d' i k = dagT c d i k := fun i hi k hk =>
    hT_old _ (mul_add_lt_mul' hi hk)
  have hTa3 : ∀ i < nT, ∀ k < 3, dagT c' d' i k = dagT c d i k := fun i hi k hk =>
    hTa i hi k (lt_trans hk (by norm_num))
  have tN0 : dagT c' d' nT 0 = 5 := by exact_mod_cast hT_new 0 5 rfl
  have tN1 : dagT c' d' nT 1 = 2 := by exact_mod_cast hT_new 1 2 rfl
  have tN2 : dagT c' d' nT 2 = blkF cb db 0 2 := by exact_mod_cast hT_new 2 _ rfl
  have tN3 : dagT c' d' nT 3 = 0 := by exact_mod_cast hT_new 3 0 rfl
  have tN4 : dagT c' d' nT 4 = 1 := by exact_mod_cast hT_new 4 1 rfl
  -- block
  have hBm : ∀ z < L, ∀ k < 3, blkF cb' db' (4 + z) k = blkF cb db z k := fun z hz k hk => by
    have := hBmid (3 * z + k) (mul_add_lt_mul' hz hk)
    simp only [List.length_cons, List.length_nil] at this
    rw [blkF, blkF, ← this]; congr 1; push_cast; ring
  have bP : ∀ (x k : ℕ) (v : V),
      [4, 4 + L, nT, 3, 3, 2, 2, 1, 1, 2, 1, 1][3 * x + k]? = some v →
      blkF cb' db' (x : V) (k : V) = v := fun x k v hv => by
    rw [blkF, show 3 * (x : V) + (k : V) = ((3 * x + k : ℕ) : V) by push_cast; ring]
    exact hBpre _ v hv
  have b00 : blkF cb' db' 0 0 = 4 := by exact_mod_cast bP 0 0 4 rfl
  have b01 : blkF cb' db' 0 1 = 4 + L := by exact_mod_cast bP 0 1 _ rfl
  have b02 : blkF cb' db' 0 2 = nT := by exact_mod_cast bP 0 2 _ rfl
  have b10 : blkF cb' db' 1 0 = 3 := by exact_mod_cast bP 1 0 3 rfl
  have b11 : blkF cb' db' 1 1 = 3 := by exact_mod_cast bP 1 1 3 rfl
  have b12 : blkF cb' db' 1 2 = 2 := by exact_mod_cast bP 1 2 2 rfl
  have b20 : blkF cb' db' 2 0 = 2 := by exact_mod_cast bP 2 0 2 rfl
  have b21 : blkF cb' db' 2 1 = 1 := by exact_mod_cast bP 2 1 1 rfl
  have b22 : blkF cb' db' 2 2 = 1 := by exact_mod_cast bP 2 2 1 rfl
  have b30 : blkF cb' db' 3 0 = 2 := by exact_mod_cast bP 3 0 2 rfl
  have b31 : blkF cb' db' 3 1 = 1 := by exact_mod_cast bP 3 1 1 rfl
  have b32 : blkF cb' db' 3 2 = 1 := by exact_mod_cast bP 3 2 1 rfl
  have b41 : blkF cb' db' 4 1 = L := by
    have := hBm 0 hLpos 1 (by norm_num); rwa [add_zero, hsp0] at this
  have b42 : blkF cb' db' 4 2 = blkF cb db 0 2 := by
    have := hBm 0 hLpos 2 (by norm_num); rwa [add_zero] at this
  -- Horner array
  have hHm : ∀ i < L + 1, beta ch' dh' (4 + i) = beta ch dh i := fun i hi => by
    simpa using hHmid i hi
  have g0 : beta ch' dh' 0 = 4 + 32 * (3 + 32 * (2 + 32 * (2 + 32 * code))) := by
    exact_mod_cast hHpre 0 _ rfl
  have g1 : beta ch' dh' 1 = 3 + 32 * (2 + 32 * (2 + 32 * code)) := by
    exact_mod_cast hHpre 1 _ rfl
  have g2 : beta ch' dh' 2 = 2 + 32 * (2 + 32 * code) := by exact_mod_cast hHpre 2 _ rfl
  have g3 : beta ch' dh' 3 = 2 + 32 * code := by exact_mod_cast hHpre 3 _ rfl
  have g4 : beta ch' dh' 4 = code := by
    have := hHm 0 (by simp); rwa [add_zero, hh0] at this
  refine ⟨c', d', cb', db', ch', dh', hT_old, ?_, ?_⟩
  · refine ⟨le_trans h3n le_self_add, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_⟩
    · rw [hTa 0 (lt_trans (by norm_num) h1n) 0 (by norm_num)]; exact z0
    · rw [hTa 1 h1n 0 (by norm_num)]; exact o0
    · rw [hTa 2 h2n 0 (by norm_num)]; exact w0
    · rw [hTa 2 h2n 1 (by norm_num)]; exact w1
    · rw [hTa 2 h2n 2 (by norm_num)]; exact w2
    · rcases lt_succ_cases hi with hi | rfl
      · exact (hterms i hi).congr (hTa i hi)
      · exact ⟨tN3, tN4, Or.inr ⟨Or.inr tN0, by rw [tN1]; exact h2n, by rw [tN2]; exact htop⟩⟩
  · refine ⟨lt_of_lt_of_le hLpos le_add_self, b01, ?_, g0, fun x hx => ?_⟩
    · rw [hHm L (by simp)]; exact hhL
    · rcases lt_or_ge x 4 with hx4 | hx4
      · rcases lt_four_cases hx4 with rfl | rfl | rfl | rfl
        · refine ⟨BlkRecOkV.bin (p := 4) (sp := 4 + L) (Or.inr b00) b01
            (lt_of_lt_of_le hLpos le_add_self) (le_of_eq (zero_add _))
            (by rw [b02]; exact lt_add_one nT)
            (by rw [zero_add]; exact num_lt_add (by norm_num))
            (by rw [zero_add, b11]; norm_num) (lt_add_of_pos_right 4 hLpos)
            (by rw [zero_add, b41])
            (by rw [b02, tN0, b00]; norm_num)
            (by rw [b02, tN1, zero_add, b12])
            (by rw [b02, tN2, b42]), ?_⟩
          rw [g0, b00, zero_add, g1]
        · refine ⟨BlkRecOkV.bin (p := 3) (sp := 3) (Or.inl b10) b11 (by norm_num)
            (by rw [show (1 : V) + 3 = 4 by norm_num]; exact le_self_add)
            (by rw [b12]; exact lt_of_lt_of_le h2n le_self_add)
            (num_lt_add (by norm_num))
            (by rw [one_add_one_eq_two, b21]; norm_num) (num_lt_add (by norm_num))
            (by rw [b31]; norm_num)
            (by rw [b12, b10, hTa 2 h2n 0 (by norm_num), w0]; norm_num)
            (by rw [b12, hTa 2 h2n 1 (by norm_num), w1, one_add_one_eq_two, b22])
            (by rw [b12, hTa 2 h2n 2 (by norm_num), w2, b32]), ?_⟩
          rw [g1, b10, one_add_one_eq_two, g2]
        · refine ⟨BlkRecOkV.one b20 b21 (num_le_add (by norm_num))
            (by rw [b22]; exact lt_of_lt_of_le h1n le_self_add)
            (by rw [b22, hTa 1 h1n 0 (by norm_num)]; exact o0), ?_⟩
          rw [g2, b20, show (2 : V) + 1 = 3 by norm_num, g3]
        · refine ⟨BlkRecOkV.one b30 b31 (num_le_add (by norm_num))
            (by rw [b32]; exact lt_of_lt_of_le h1n le_self_add)
            (by rw [b32, hTa 1 h1n 0 (by norm_num)]; exact o0), ?_⟩
          rw [g3, b30, show (3 : V) + 1 = 4 by norm_num, g4]
      · obtain ⟨y, rfl⟩ := le_iff_exists_add.mp hx4
        have hy : y < L := by simpa using hx
        refine ⟨(hrec y hy).1.shift hTa3 le_self_add hBm (le_refl _) hy, ?_⟩
        rw [hHm y (lt_trans hy (by simp)), hBm y hy 0 (by norm_num), add_assoc,
          hHm (y + 1) (by simpa using hy)]
        exact (hrec y hy).2

/-- From the numeral of `q` to the numeral `(1 + 1) * q + 1` of `2 * q + 1`. -/
lemma numBlock_odd {c d nT cb db ch dh L code : V} (hb : NumBaseV c d nT)
    (h : NumBlockV c d nT cb db ch dh L code) :
    ∃ c' d' cb' db' ch' dh' : V,
      (∀ i < 5 * nT, beta c' d' i = beta c d i) ∧ NumBaseV c' d' (nT + 2) ∧
      NumBlockV c' d' (nT + 2) cb' db' ch' dh' (6 + L)
        (3 + 32 * (4 + 32 * (3 + 32 * (2 + 32 * (2 + 32 * (code + Exp.exp (5 * L) * 2)))))) := by
  obtain ⟨hLpos, hsp0, hhL, hh0, hrec⟩ := h
  obtain ⟨h3n, z0, o0, w0, w1, w2, hterms⟩ := hb
  have h1n : (1 : V) < nT := lt_of_lt_of_le (by norm_num) h3n
  have h2n : (2 : V) < nT := lt_of_lt_of_le (by norm_num) h3n
  have htop : blkF cb db 0 2 < nT := (hrec 0 hLpos).1.2.2.1
  obtain ⟨c', d', hT_old, hT_new⟩ :=
    beta_append c d (5 * nT) [5, 2, blkF cb db 0 2, 0, 1, 4, nT, 1, 0, 1]
  obtain ⟨cb', db', hBpre, hBmid, hBpost⟩ :=
    beta_splice [3, 6 + L, nT + 1, 4, 4 + L, nT, 3, 3, 2, 2, 1, 1, 2, 1, 1]
      (g := fun i : V => beta cb db i) (by definability) (3 * L) [2, 1, 1]
  obtain ⟨ch', dh', hHpre, hHmid, hHpost⟩ :=
    beta_splice
      [3 + 32 * (4 + 32 * (3 + 32 * (2 + 32 * (2 + 32 * (code + Exp.exp (5 * L) * 2))))),
        4 + 32 * (3 + 32 * (2 + 32 * (2 + 32 * (code + Exp.exp (5 * L) * 2)))),
        3 + 32 * (2 + 32 * (2 + 32 * (code + Exp.exp (5 * L) * 2))),
        2 + 32 * (2 + 32 * (code + Exp.exp (5 * L) * 2)),
        2 + 32 * (code + Exp.exp (5 * L) * 2)]
      (g := fun i : V => beta ch dh i + Exp.exp (5 * (L - i)) * 2) (by definability) (L + 1) [0]
  -- terms
  have hTa : ∀ i < nT, ∀ k < 5, dagT c' d' i k = dagT c d i k := fun i hi k hk =>
    hT_old _ (mul_add_lt_mul' hi hk)
  have hTa3 : ∀ i < nT, ∀ k < 3, dagT c' d' i k = dagT c d i k := fun i hi k hk =>
    hTa i hi k (lt_trans hk (by norm_num))
  have tN0 : dagT c' d' nT 0 = 5 := by exact_mod_cast hT_new 0 5 rfl
  have tN1 : dagT c' d' nT 1 = 2 := by exact_mod_cast hT_new 1 2 rfl
  have tN2 : dagT c' d' nT 2 = blkF cb db 0 2 := by exact_mod_cast hT_new 2 _ rfl
  have tN3 : dagT c' d' nT 3 = 0 := by exact_mod_cast hT_new 3 0 rfl
  have tN4 : dagT c' d' nT 4 = 1 := by exact_mod_cast hT_new 4 1 rfl
  have uN : ∀ (k : ℕ) (v : V),
      [5, 2, blkF cb db 0 2, 0, 1, 4, nT, 1, 0, 1][5 + k]? = some v →
      dagT c' d' (nT + 1) (k : V) = v := fun k v hv => by
    rw [dagT, show 5 * (nT + 1) + (k : V) = 5 * nT + ((5 + k : ℕ) : V) by push_cast; ring]
    exact hT_new _ v hv
  have uN0 : dagT c' d' (nT + 1) 0 = 4 := by exact_mod_cast uN 0 4 rfl
  have uN1 : dagT c' d' (nT + 1) 1 = nT := by exact_mod_cast uN 1 _ rfl
  have uN2 : dagT c' d' (nT + 1) 2 = 1 := by exact_mod_cast uN 2 1 rfl
  have uN3 : dagT c' d' (nT + 1) 3 = 0 := by exact_mod_cast uN 3 0 rfl
  have uN4 : dagT c' d' (nT + 1) 4 = 1 := by exact_mod_cast uN 4 1 rfl
  -- block
  have hBm : ∀ z < L, ∀ k < 3, blkF cb' db' (5 + z) k = blkF cb db z k := fun z hz k hk => by
    have := hBmid (3 * z + k) (mul_add_lt_mul' hz hk)
    simp only [List.length_cons, List.length_nil] at this
    rw [blkF, blkF, ← this]; congr 1; push_cast; ring
  have bP : ∀ (x k : ℕ) (v : V),
      [3, 6 + L, nT + 1, 4, 4 + L, nT, 3, 3, 2, 2, 1, 1, 2, 1, 1][3 * x + k]? =
        some v →
      blkF cb' db' (x : V) (k : V) = v := fun x k v hv => by
    rw [blkF, show 3 * (x : V) + (k : V) = ((3 * x + k : ℕ) : V) by push_cast; ring]
    exact hBpre _ v hv
  have bQ : ∀ (k : ℕ) (v : V), [2, 1, 1][k]? = some v →
      blkF cb' db' (5 + L) (k : V) = v := fun k v hv => by
    have := hBpost k v hv
    simp only [List.length_cons, List.length_nil] at this
    rw [blkF, ← this]; congr 1; push_cast; ring
  have b00 : blkF cb' db' 0 0 = 3 := by exact_mod_cast bP 0 0 3 rfl
  have b01 : blkF cb' db' 0 1 = 6 + L := by exact_mod_cast bP 0 1 _ rfl
  have b02 : blkF cb' db' 0 2 = nT + 1 := by exact_mod_cast bP 0 2 _ rfl
  have b10 : blkF cb' db' 1 0 = 4 := by exact_mod_cast bP 1 0 4 rfl
  have b11 : blkF cb' db' 1 1 = 4 + L := by exact_mod_cast bP 1 1 _ rfl
  have b12 : blkF cb' db' 1 2 = nT := by exact_mod_cast bP 1 2 _ rfl
  have b20 : blkF cb' db' 2 0 = 3 := by exact_mod_cast bP 2 0 3 rfl
  have b21 : blkF cb' db' 2 1 = 3 := by exact_mod_cast bP 2 1 3 rfl
  have b22 : blkF cb' db' 2 2 = 2 := by exact_mod_cast bP 2 2 2 rfl
  have b30 : blkF cb' db' 3 0 = 2 := by exact_mod_cast bP 3 0 2 rfl
  have b31 : blkF cb' db' 3 1 = 1 := by exact_mod_cast bP 3 1 1 rfl
  have b32 : blkF cb' db' 3 2 = 1 := by exact_mod_cast bP 3 2 1 rfl
  have b40 : blkF cb' db' 4 0 = 2 := by exact_mod_cast bP 4 0 2 rfl
  have b41 : blkF cb' db' 4 1 = 1 := by exact_mod_cast bP 4 1 1 rfl
  have b42 : blkF cb' db' 4 2 = 1 := by exact_mod_cast bP 4 2 1 rfl
  have b51 : blkF cb' db' 5 1 = L := by
    have := hBm 0 hLpos 1 (by norm_num); rwa [add_zero, hsp0] at this
  have b52 : blkF cb' db' 5 2 = blkF cb db 0 2 := by
    have := hBm 0 hLpos 2 (by norm_num); rwa [add_zero] at this
  have q0 : blkF cb' db' (5 + L) 0 = 2 := by exact_mod_cast bQ 0 2 rfl
  have q1 : blkF cb' db' (5 + L) 1 = 1 := by exact_mod_cast bQ 1 1 rfl
  have q2 : blkF cb' db' (5 + L) 2 = 1 := by exact_mod_cast bQ 2 1 rfl
  -- Horner array
  have hHm : ∀ i < L + 1, beta ch' dh' (5 + i) = beta ch dh i + Exp.exp (5 * (L - i)) * 2 :=
    fun i hi => by simpa using hHmid i hi
  have g0 : beta ch' dh' 0 =
      3 + 32 * (4 + 32 * (3 + 32 * (2 + 32 * (2 + 32 * (code + Exp.exp (5 * L) * 2))))) := by
    exact_mod_cast hHpre 0 _ rfl
  have g1 : beta ch' dh' 1 =
      4 + 32 * (3 + 32 * (2 + 32 * (2 + 32 * (code + Exp.exp (5 * L) * 2)))) := by
    exact_mod_cast hHpre 1 _ rfl
  have g2 : beta ch' dh' 2 = 3 + 32 * (2 + 32 * (2 + 32 * (code + Exp.exp (5 * L) * 2))) := by
    exact_mod_cast hHpre 2 _ rfl
  have g3 : beta ch' dh' 3 = 2 + 32 * (2 + 32 * (code + Exp.exp (5 * L) * 2)) := by
    exact_mod_cast hHpre 3 _ rfl
  have g4 : beta ch' dh' 4 = 2 + 32 * (code + Exp.exp (5 * L) * 2) := by
    exact_mod_cast hHpre 4 _ rfl
  have g5 : beta ch' dh' 5 = code + Exp.exp (5 * L) * 2 := by
    have := hHm 0 (by simp); rwa [add_zero, hh0, tsub_zero] at this
  have gL : beta ch' dh' (5 + L) = 2 := by
    rw [hHm L (by simp), hhL, tsub_self, mul_zero, exp_zero]; norm_num
  have gE : beta ch' dh' (6 + L) = 0 := by
    have := hHpost 0 0 rfl
    simp only [List.length_cons, List.length_nil] at this
    rw [← this]; congr 1; push_cast; ring
  refine ⟨c', d', cb', db', ch', dh', hT_old, ?_, ?_⟩
  · refine ⟨le_trans h3n le_self_add, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_⟩
    · rw [hTa 0 (lt_trans (by norm_num) h1n) 0 (by norm_num)]; exact z0
    · rw [hTa 1 h1n 0 (by norm_num)]; exact o0
    · rw [hTa 2 h2n 0 (by norm_num)]; exact w0
    · rw [hTa 2 h2n 1 (by norm_num)]; exact w1
    · rw [hTa 2 h2n 2 (by norm_num)]; exact w2
    · rw [show nT + 2 = nT + 1 + 1 by ring] at hi
      rcases lt_succ_cases hi with hi | rfl
      · rcases lt_succ_cases hi with hi | rfl
        · exact (hterms i hi).congr (hTa i hi)
        · exact ⟨tN3, tN4, Or.inr ⟨Or.inr tN0, by rw [tN1]; exact h2n, by rw [tN2]; exact htop⟩⟩
      · exact ⟨uN3, uN4, Or.inr ⟨Or.inl uN0, by rw [uN1]; exact lt_add_one nT,
          by rw [uN2]; exact lt_of_lt_of_le h1n le_self_add⟩⟩
  · have hpos6 : (0 : V) < 6 + L := lt_of_lt_of_le hLpos le_add_self
    refine ⟨hpos6, b01, ?_, g0, fun x hx => ?_⟩
    · exact gE
    · rcases lt_or_ge x 5 with hx5 | hx5
      · rcases lt_five_cases hx5 with rfl | rfl | rfl | rfl | rfl
        · refine ⟨BlkRecOkV.bin (p := 5 + L) (sp := 6 + L) (Or.inl b00) b01 hpos6
            (le_of_eq (zero_add _))
            (by rw [b02]; exact add_lt_add_right (show (1 : V) < 2 by norm_num) nT)
            (by rw [zero_add]; exact num_lt_add (by norm_num))
            (by rw [zero_add, b11]; ring) (add_lt_add_left (show (5 : V) < 6 by norm_num) L)
            (by rw [zero_add, q1]; ring)
            (by rw [b02, uN0, b00]; norm_num)
            (by rw [b02, uN1, zero_add, b12])
            (by rw [b02, uN2, q2]), ?_⟩
          rw [g0, b00, zero_add, g1]
        · refine ⟨BlkRecOkV.bin (p := 5) (sp := 4 + L) (Or.inr b10) b11
            (lt_of_lt_of_le hLpos le_add_self)
            (by rw [← add_assoc]; exact add_le_add_left (show (1 : V) + 4 ≤ 6 by norm_num) L)
            (by rw [b12]; exact lt_add_of_pos_right nT (by norm_num))
            (num_lt_add (by norm_num))
            (by rw [one_add_one_eq_two, b21]; norm_num) (num_lt_add (by norm_num))
            (by rw [b51]; ring)
            (by rw [b12, tN0, b10]; norm_num)
            (by rw [b12, tN1, one_add_one_eq_two, b22])
            (by rw [b12, tN2, b52]), ?_⟩
          rw [g1, b10, one_add_one_eq_two, g2]
        · refine ⟨BlkRecOkV.bin (p := 4) (sp := 3) (Or.inl b20) b21 (by norm_num)
            (by rw [show (2 : V) + 3 = 5 by norm_num]; exact num_le_add (by norm_num))
            (by rw [b22]; exact lt_of_lt_of_le h2n le_self_add)
            (num_lt_add (by norm_num))
            (by rw [show (2 : V) + 1 = 3 by norm_num, b31]; norm_num) (num_lt_add (by norm_num))
            (by rw [b41]; norm_num)
            (by rw [b22, b20, hTa 2 h2n 0 (by norm_num), w0]; norm_num)
            (by rw [b22, hTa 2 h2n 1 (by norm_num), w1, show (2 : V) + 1 = 3 by norm_num, b32])
            (by rw [b22, hTa 2 h2n 2 (by norm_num), w2, b42]), ?_⟩
          rw [g2, b20, show (2 : V) + 1 = 3 by norm_num, g3]
        · refine ⟨BlkRecOkV.one b30 b31 (num_le_add (by norm_num))
            (by rw [b32]; exact lt_of_lt_of_le h1n le_self_add)
            (by rw [b32, hTa 1 h1n 0 (by norm_num)]; exact o0), ?_⟩
          rw [g3, b30, show (3 : V) + 1 = 4 by norm_num, g4]
        · refine ⟨BlkRecOkV.one b40 b41 (num_le_add (by norm_num))
            (by rw [b42]; exact lt_of_lt_of_le h1n le_self_add)
            (by rw [b42, hTa 1 h1n 0 (by norm_num)]; exact o0), ?_⟩
          rw [g4, b40, show (4 : V) + 1 = 5 by norm_num, g5]
      · obtain ⟨y, rfl⟩ := le_iff_exists_add.mp hx5
        have hy1 : y < L + 1 := by
          have : 5 + y < 5 + (L + 1) := by
            rw [show (5 : V) + (L + 1) = 6 + L by ring]; exact hx
          simpa using this
        rcases lt_succ_cases hy1 with hy | rfl
        · refine ⟨(hrec y hy).1.shift hTa3 le_self_add hBm
            (add_le_add_left (show (5 : V) ≤ 6 by norm_num) L) hy, ?_⟩
          obtain ⟨z, hz⟩ := le_iff_exists_add.mp (lt_iff_succ_le.mp hy)
          have e1 : L - y = 1 + z := by rw [hz, add_assoc, add_tsub_cancel_left]
          have e2 : L - (y + 1) = z := by rw [hz, add_tsub_cancel_left]
          rw [hHm y hy1, hBm y hy 0 (by norm_num), add_assoc, hHm (y + 1) (by simpa using hy),
            (hrec y hy).2, e1, e2, mul_add, mul_one, exp_add, exp_five_eq]
          ring
        · refine ⟨BlkRecOkV.one q0 q1 (le_of_eq (by ring))
            (by rw [q2]; exact lt_of_lt_of_le h1n le_self_add)
            (by rw [q2, hTa 1 h1n 0 (by norm_num)]; exact o0), ?_⟩
          rw [gL, q0, show (5 : V) + y + 1 = 6 + y by ring, gE]; norm_num

/-! ### The bank -/

/-- **One more numeral.** A bank can be extended by at most `2 * ‖e‖` records so that it holds
the binary numeral of `e`, with its parse block. -/
theorem numBank_extend {c d nT : V} (hb : NumBaseV c d nT) (e : V) :
    ∃ c' d' nT' cb db ch dh : V,
      nT ≤ nT' ∧ nT' ≤ nT + 2 * ‖e‖ ∧ (∀ i < 5 * nT, beta c' d' i = beta c d i) ∧
      NumBaseV c' d' nT' ∧ NumBlockV c' d' nT' cb db ch dh (bnumLenV e) (bnumCodeV e) := by
  induction e using ISigma1.sigma1_order_induction with
  | hP => definability
  | ind e ih =>
    have h1n : (1 : V) < nT := lt_of_lt_of_le (by norm_num) hb.1
    by_cases h0 : e = 0
    · subst h0
      obtain ⟨cb, db, hB⟩ := beta_list ([1, 1, 0] : List V)
      obtain ⟨ch, dh, hH⟩ := beta_list ([1, 0] : List V)
      have b0 : blkF cb db 0 0 = 1 := by simpa [blkF] using hB 0 1 rfl
      have b1 : blkF cb db 0 1 = 1 := by simpa [blkF] using hB 1 1 rfl
      have b2 : blkF cb db 0 2 = 0 := by simpa [blkF] using hB 2 0 rfl
      have g0 : beta ch dh 0 = 1 := by exact_mod_cast hH 0 1 rfl
      have g1 : beta ch dh 1 = 0 := by exact_mod_cast hH 1 0 rfl
      refine ⟨c, d, nT, cb, db, ch, dh, le_refl _, le_self_add, fun _ _ => rfl, hb, ?_⟩
      rw [bnumLenV_zero, bnumCodeV_zero]
      refine ⟨by norm_num, b1, g1, g0, fun x hx => ?_⟩
      obtain rfl : x = 0 := by
        rcases lt_succ_cases (show x < 0 + 1 by simpa using hx) with h | h
        · exact absurd h (by simp)
        · exact h
      refine ⟨⟨by rw [b1]; norm_num, by rw [b1]; norm_num,
        by rw [b2]; exact lt_trans (by norm_num) h1n,
        Or.inl ⟨b0, b1, by rw [b2]; exact hb.2.1⟩⟩, ?_⟩
      rw [g0, b0, zero_add, g1]; norm_num
    · by_cases h1 : e = 1
      · subst h1
        obtain ⟨cb, db, hB⟩ := beta_list ([2, 1, 1] : List V)
        obtain ⟨ch, dh, hH⟩ := beta_list ([2, 0] : List V)
        have b0 : blkF cb db 0 0 = 2 := by simpa [blkF] using hB 0 2 rfl
        have b1 : blkF cb db 0 1 = 1 := by simpa [blkF] using hB 1 1 rfl
        have b2 : blkF cb db 0 2 = 1 := by simpa [blkF] using hB 2 1 rfl
        have g0 : beta ch dh 0 = 2 := by exact_mod_cast hH 0 2 rfl
        have g1 : beta ch dh 1 = 0 := by exact_mod_cast hH 1 0 rfl
        refine ⟨c, d, nT, cb, db, ch, dh, le_refl _, le_self_add, fun _ _ => rfl, hb, ?_⟩
        rw [bnumLenV_one, bnumCodeV_one]
        refine ⟨by norm_num, b1, g1, g0, fun x hx => ?_⟩
        obtain rfl : x = 0 := by
          rcases lt_succ_cases (show x < 0 + 1 by simpa using hx) with h | h
          · exact absurd h (by simp)
          · exact h
        refine ⟨BlkRecOkV.one b0 b1 (by norm_num) (by rw [b2]; exact h1n)
          (by rw [b2]; exact hb.2.2.1), ?_⟩
        rw [g0, b0, zero_add, g1]; norm_num
      · have hge2 : (2 : V) ≤ e := by
          have hn1 : (1 : V) ≤ e := pos_iff_one_le.mp (pos_iff_ne_zero.mpr h0)
          have hgt1 : (1 : V) < e := lt_of_le_of_ne hn1 fun heq => h1 heq.symm
          rw [← one_add_one_eq_two]
          exact lt_iff_succ_le.mp hgt1
        set q := e / 2
        set r := e % 2
        have hr_lt : r < 2 := mod_lt e (by norm_num)
        have hdiv : 2 * q + r = e := div_add_mod e 2
        have hq_pos : 0 < q := by
          by_contra h
          have hz : q = 0 := le_antisymm (not_lt.mp h) (Arithmetic.zero_le _)
          rw [hz, mul_zero, zero_add] at hdiv
          exact not_lt_of_ge hge2 (hdiv ▸ hr_lt)
        have hq_lt : q < e := by
          calc q < q + q := lt_add_of_pos_right q hq_pos
            _ = 2 * q := (two_mul q).symm
            _ ≤ 2 * q + r := le_self_add
            _ = e := hdiv
        obtain ⟨c1, d1, n1, cb, db, ch, dh, hn, hbd, hpre, hbase, hblk⟩ := ih q hq_lt
        have h5 : 5 * nT ≤ 5 * n1 := mul_le_mul_left hn
        rcases eq_zero_or_pos r with hr0 | hrpos
        · have he : e = 2 * q := by rw [← hdiv, hr0, add_zero]
          obtain ⟨c2, d2, cb2, db2, ch2, dh2, hpre2, hbase2, hblk2⟩ := numBlock_even hbase hblk
          refine ⟨c2, d2, n1 + 1, cb2, db2, ch2, dh2, le_trans hn le_self_add, ?_,
            fun i hi => ?_, hbase2, ?_⟩
          · rw [he, length_two_mul_of_pos hq_pos]
            calc n1 + 1 ≤ (nT + 2 * ‖q‖) + 2 := add_le_add hbd (by norm_num)
              _ = nT + 2 * (‖q‖ + 1) := by ring
          · rw [hpre2 i (lt_of_lt_of_le hi h5), hpre i hi]
          · have hcode : bnumCodeV (2 * q) =
                4 + 32 * (3 + 32 * (2 + 32 * (2 + 32 * bnumCodeV q))) := by
              rw [bnumCodeV_even hq_pos]; ring
            rw [he, bnumLenV_even hq_pos, hcode]
            exact hblk2
        · have hr1 : r = 1 :=
            le_antisymm (le_iff_lt_succ.mpr (by simpa [one_add_one_eq_two] using hr_lt))
              (pos_iff_one_le.mp hrpos)
          have he : e = 2 * q + 1 := by rw [← hdiv, hr1]
          obtain ⟨c2, d2, cb2, db2, ch2, dh2, hpre2, hbase2, hblk2⟩ := numBlock_odd hbase hblk
          refine ⟨c2, d2, n1 + 2, cb2, db2, ch2, dh2, le_trans hn le_self_add, ?_,
            fun i hi => ?_, hbase2, ?_⟩
          · rw [he, length_two_mul_add_one]
            calc n1 + 2 ≤ (nT + 2 * ‖q‖) + 2 := add_le_add hbd (le_refl _)
              _ = nT + 2 * (‖q‖ + 1) := by ring
          · rw [hpre2 i (lt_of_lt_of_le hi h5), hpre i hi]
          · have hcode : bnumCodeV (2 * q + 1) =
                3 + 32 * (4 + 32 * (3 + 32 * (2 + 32 * (2 + 32 *
                  (bnumCodeV q + Exp.exp (5 * bnumLenV q) * 2))))) := by
              rw [bnumCodeV_odd hq_pos, bnumPowV]; ring
            rw [he, bnumLenV_odd hq_pos, hcode]
            exact hblk2

/-- **A bank for finitely many numerals.** Its size is linear in the total length of the
numbers, and every numeral has a parse block in it. -/
theorem numBank_vec : ∀ {k : ℕ} (es : Fin k → V),
    ∃ c d nT : V, NumBaseV c d nT ∧ nT ≤ 3 + 2 * ∑ i, ‖es i‖ ∧
      ∀ i, ∃ cb db ch dh : V,
        NumBlockV c d nT cb db ch dh (bnumLenV (es i)) (bnumCodeV (es i))
  | 0, _ => by
    obtain ⟨c, d, h⟩ := numBase_exists (V := V)
    exact ⟨c, d, 3, h, by simp, fun i => i.elim0⟩
  | k + 1, es => by
    obtain ⟨c, d, nT, hb, hbd, hblk⟩ := numBank_vec (fun i : Fin k => es i.succ)
    obtain ⟨c', d', nT', cb, db, ch, dh, hn, hbd', hpre, hb', hblk'⟩ := numBank_extend hb (es 0)
    refine ⟨c', d', nT', hb', ?_, fun i => ?_⟩
    · rw [Fin.sum_univ_succ]
      calc nT' ≤ nT + 2 * ‖es 0‖ := hbd'
        _ ≤ (3 + 2 * ∑ i : Fin k, ‖es i.succ‖) + 2 * ‖es 0‖ := add_le_add hbd (le_refl _)
        _ = 3 + 2 * (‖es 0‖ + ∑ i : Fin k, ‖es i.succ‖) := by ring
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨cb, db, ch, dh, hblk'⟩
      · obtain ⟨cb₀, db₀, ch₀, dh₀, h₀⟩ := hblk j
        exact ⟨cb₀, db₀, ch₀, dh₀, h₀.ext
          (fun i hi k hk => hpre _ (mul_add_lt_mul' hi (lt_trans hk (by norm_num)))) hn⟩

end SOA.Logic.ArithPA
