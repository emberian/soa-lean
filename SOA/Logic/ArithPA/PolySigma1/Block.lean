import SOA.Logic.ArithPA.PolySigma1.Numeral

set_option autoImplicit false

/-!
# Relative parse blocks

A *parse block* is a `β`-array holding the Polish token string of one term or formula: for every
token its code, the length of the subexpression it starts, the record it denotes and whether that
record is a formula. Lengths are relative, so a block can be moved without change. Blocks come with
a Horner array over their tokens.

* `PBlockV.leaf`, `PBlockV.unary`, `PBlockV.binary`: blocks for compound expressions;
* `PBlockV.ofNum`: the block of a numeral from the bank, read at a copy of its top record.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

open Classical in
/-- A function defined by cases on a comparison of two definable functions. -/
lemma definable_ite_lt' {a b f g : V → V} (ha : 𝚺ᴬ₁-Function₁ a) (hb : 𝚺ᴬ₁-Function₁ b)
    (hf : 𝚺ᴬ₁-Function₁ f) (hg : 𝚺ᴬ₁-Function₁ g) :
    𝚺ᴬ₁-Function₁ (fun x : V => if a x < b x then f x else g x) := by
  have h : 𝚺ᴬ₁-Relation (fun y x : V => (a x < b x ∧ y = f x) ∨ (b x ≤ a x ∧ y = g x)) := by
    definability
  refine .of_iff h (fun v => ?_)
  by_cases hx : a (v 1) < b (v 1)
  · simp [hx, not_le.mpr hx]
  · simp [hx, not_lt.mp hx]

/-- Field `k` (token, length, record, formula flag) of entry `x` of a parse block. -/
noncomputable def pbF (cb db x k : V) : V := beta cb db (4 * x + k)

section

variable (tF fF : V → V → V) (nT nF : V)

/-- A one-token entry: `0`, `1`, the bound variable `#0`, `⊤` or `⊥`. -/
def LeafOk (tok node isF : V) : Prop :=
  (isF = 0 ∧ node < nT ∧ ((tok = 1 ∧ tF node 0 = 0) ∨ (tok = 2 ∧ tF node 0 = 1) ∨
     (tok = 5 ∧ tF node 0 = 2 ∧ tF node 1 = 0))) ∨
  (isF = 1 ∧ node < nF ∧ ((tok = 7 ∧ fF node 0 = 0) ∨ (tok = 8 ∧ fF node 0 = 1)))

/-- An entry with one subexpression: a bound variable `#(k + 1)` or a quantifier. -/
def UnOk (tok node isF n1 f1 : V) : Prop :=
  (isF = 0 ∧ node < nT ∧ tok = 6 ∧ f1 = 0 ∧ tF node 0 = 2 ∧ n1 < nT ∧ tF n1 0 = 2 ∧
     tF node 1 = tF n1 1 + 1) ∨
  (isF = 1 ∧ node < nF ∧ (tok = 15 ∨ tok = 16) ∧ f1 = 1 ∧ fF node 0 + 7 = tok ∧ fF node 1 = n1)

/-- An entry with two subexpressions: a sum, a product, an atom or a connective. -/
def BinOk (tok node isF n1 f1 n2 f2 : V) : Prop :=
  (isF = 0 ∧ node < nT ∧ (tok = 3 ∨ tok = 4) ∧ f1 = 0 ∧ f2 = 0 ∧
     tF node 0 = tok + 1 ∧ tF node 1 = n1 ∧ tF node 2 = n2) ∨
  (isF = 1 ∧ node < nF ∧ fF node 0 + 7 = tok ∧ fF node 1 = n1 ∧ fF node 2 = n2 ∧
     (((tok = 9 ∨ tok = 10 ∨ tok = 11 ∨ tok = 12) ∧ f1 = 0 ∧ f2 = 0) ∨
      ((tok = 13 ∨ tok = 14) ∧ f1 = 1 ∧ f2 = 1)))

/-- Entry `x` of a parse block of length `L` is correct. -/
def PRecOkV (cb db L x : V) : Prop :=
  0 < pbF cb db x 1 ∧ x + pbF cb db x 1 ≤ L ∧
  ((pbF cb db x 1 = 1 ∧ LeafOk tF fF nT nF (pbF cb db x 0) (pbF cb db x 2) (pbF cb db x 3)) ∨
   (x + 1 < L ∧ pbF cb db x 1 = 1 + pbF cb db (x + 1) 1 ∧
     UnOk tF fF nT nF (pbF cb db x 0) (pbF cb db x 2) (pbF cb db x 3)
       (pbF cb db (x + 1) 2) (pbF cb db (x + 1) 3)) ∨
   (x + 1 < L ∧ x + 1 + pbF cb db (x + 1) 1 < L ∧
     pbF cb db x 1 = 1 + pbF cb db (x + 1) 1 + pbF cb db (x + 1 + pbF cb db (x + 1) 1) 1 ∧
     BinOk tF fF nT nF (pbF cb db x 0) (pbF cb db x 2) (pbF cb db x 3)
       (pbF cb db (x + 1) 2) (pbF cb db (x + 1) 3)
       (pbF cb db (x + 1 + pbF cb db (x + 1) 1) 2) (pbF cb db (x + 1 + pbF cb db (x + 1) 1) 3)))

/-- A parse block of length `L` for the record `node`, with a Horner array `(ch, dh)` over its
tokens whose first entry is `code`. -/
def PBlockV (cb db ch dh L code node isF : V) : Prop :=
  0 < L ∧ pbF cb db 0 1 = L ∧ pbF cb db 0 2 = node ∧ pbF cb db 0 3 = isF ∧
  beta ch dh L = 0 ∧ beta ch dh 0 = code ∧
  ∀ x < L, PRecOkV tF fF nT nF cb db L x ∧
    beta ch dh x = pbF cb db x 0 + 32 * beta ch dh (x + 1)

variable {tF fF nT nF}

/-- A block entry stays correct when the block is moved by `s` inside a longer block. -/
lemma PRecOkV.shift {cb db L cb' db' L' s y : V} (h : PRecOkV tF fF nT nF cb db L y)
    (hB : ∀ z < L, ∀ k < 4, pbF cb' db' (s + z) k = pbF cb db z k)
    (hL : s + L ≤ L') (hy : y < L) : PRecOkV tF fF nT nF cb' db' L' (s + y) := by
  obtain ⟨h1, h2, hc⟩ := h
  have e0 := hB y hy 0 (by norm_num)
  have e1 := hB y hy 1 (by norm_num)
  have e2 := hB y hy 2 (by norm_num)
  have e3 := hB y hy 3 (by norm_num)
  have hsL : ∀ {z : V}, z < L → s + z < L' := fun hz =>
    lt_of_lt_of_le (by simpa using hz) hL
  refine ⟨by rw [e1]; exact h1, ?_, ?_⟩
  · rw [e1, add_assoc]
    exact le_trans (by simpa using h2) hL
  · rw [e0, e1, e2, e3]
    rcases hc with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, a2, b, c⟩
    · exact Or.inl ⟨a, b⟩
    · have f : ∀ k < 4, pbF cb' db' (s + y + 1) k = pbF cb db (y + 1) k := fun k hk => by
        rw [add_assoc]; exact hB _ a k hk
      refine Or.inr (Or.inl ⟨by rw [add_assoc]; exact hsL a, ?_, ?_⟩)
      · rw [f 1 (by norm_num)]; exact b
      · rw [f 2 (by norm_num), f 3 (by norm_num)]; exact c
    · have f : ∀ k < 4, pbF cb' db' (s + y + 1) k = pbF cb db (y + 1) k := fun k hk => by
        rw [add_assoc]; exact hB _ a k hk
      have g : ∀ k < 4, pbF cb' db' (s + y + 1 + pbF cb db (y + 1) 1) k =
          pbF cb db (y + 1 + pbF cb db (y + 1) 1) k := fun k hk => by
        rw [show s + y + 1 + pbF cb db (y + 1) 1 = s + (y + 1 + pbF cb db (y + 1) 1) by ring]
        exact hB _ a2 k hk
      refine Or.inr (Or.inr ⟨by rw [add_assoc]; exact hsL a, ?_, ?_, ?_⟩)
      · rw [f 1 (by norm_num),
          show s + y + 1 + pbF cb db (y + 1) 1 = s + (y + 1 + pbF cb db (y + 1) 1) by ring]
        exact hsL a2
      · rw [f 1 (by norm_num), g 1 (by norm_num)]; exact b
      · rw [f 1 (by norm_num), f 2 (by norm_num), f 3 (by norm_num), g 2 (by norm_num),
          g 3 (by norm_num)]
        exact c

/-- Tokens of a parse block lie in `1 … 16`. -/
lemma PRecOkV.tok_le {cb db L x : V} (h : PRecOkV tF fF nT nF cb db L x) :
    1 ≤ pbF cb db x 0 ∧ pbF cb db x 0 ≤ 16 := by
  rcases h.2.2 with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, -, h⟩
  · rcases h with ⟨-, -, ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩⟩ | ⟨-, -, ⟨a, -⟩ | ⟨a, -⟩⟩ <;> rw [a] <;>
      constructor <;> norm_num
  · rcases h with ⟨-, -, a, -⟩ | ⟨-, -, a | a, -⟩ <;> rw [a] <;> constructor <;> norm_num
  · rcases h with ⟨-, -, a | a, -⟩ | ⟨-, -, -, -, -, ⟨a | a | a | a, -⟩ | ⟨a | a, -⟩⟩ <;>
      rw [a] <;> constructor <;> norm_num

/-! ### Building blocks -/

lemma lt_one_cases {x : V} (h : x < 1) : x = 0 := by
  rcases lt_succ_cases (show x < 0 + 1 by simpa using h) with h | h
  · exact absurd h (by simp)
  · exact h

lemma exp_five_mul_succ' (k : V) : Exp.exp (5 * (k + 1)) = 32 * Exp.exp (5 * k) := by
  rw [mul_add, mul_one, exp_add, mul_comm (Exp.exp (5 * k)), exp_five_eq]

/-- The block of a one-token expression. -/
lemma PBlockV.leaf {tok node isF : V} (h : LeafOk tF fF nT nF tok node isF) :
    ∃ cb db ch dh : V, PBlockV tF fF nT nF cb db ch dh 1 tok node isF := by
  obtain ⟨cb, db, hB⟩ := beta_list [tok, 1, node, isF]
  obtain ⟨ch, dh, hH⟩ := beta_list [tok, 0]
  have b0 : pbF cb db 0 0 = tok := by simpa [pbF] using hB 0 _ rfl
  have b1 : pbF cb db 0 1 = 1 := by simpa [pbF] using hB 1 _ rfl
  have b2 : pbF cb db 0 2 = node := by simpa [pbF] using hB 2 _ rfl
  have b3 : pbF cb db 0 3 = isF := by simpa [pbF] using hB 3 _ rfl
  have g0 : beta ch dh 0 = tok := by simpa using hH 0 _ rfl
  have g1 : beta ch dh 1 = 0 := by simpa using hH 1 _ rfl
  refine ⟨cb, db, ch, dh, by norm_num, b1, b2, b3, g1, g0, fun x hx => ?_⟩
  obtain rfl := lt_one_cases hx
  refine ⟨⟨by rw [b1]; norm_num, by rw [b1, zero_add], Or.inl ⟨b1, ?_⟩⟩, ?_⟩
  · rw [b0, b2, b3]; exact h
  · rw [g0, b0, zero_add, g1]; norm_num

/-- The block of an expression with one subexpression. -/
lemma PBlockV.unary {tok node isF cb1 db1 ch1 dh1 L1 code1 n1 f1 : V}
    (hb : PBlockV tF fF nT nF cb1 db1 ch1 dh1 L1 code1 n1 f1)
    (h : UnOk tF fF nT nF tok node isF n1 f1) :
    ∃ cb db ch dh : V, PBlockV tF fF nT nF cb db ch dh (1 + L1) (tok + 32 * code1) node isF := by
  obtain ⟨hL1, s1, m1, i1, e1, c1, r1⟩ := hb
  obtain ⟨cb, db, hBpre, hBmid, -⟩ :=
    beta_splice [tok, 1 + L1, node, isF] (g := fun i : V => beta cb1 db1 i) (by definability)
      (4 * L1) []
  obtain ⟨ch, dh, hHpre, hHmid, -⟩ :=
    beta_splice [tok + 32 * code1] (g := fun i : V => beta ch1 dh1 i) (by definability)
      (L1 + 1) []
  have b0 : pbF cb db 0 0 = tok := by simpa [pbF] using hBpre 0 _ rfl
  have b1 : pbF cb db 0 1 = 1 + L1 := by simpa [pbF] using hBpre 1 _ rfl
  have b2 : pbF cb db 0 2 = node := by simpa [pbF] using hBpre 2 _ rfl
  have b3 : pbF cb db 0 3 = isF := by simpa [pbF] using hBpre 3 _ rfl
  have hBm : ∀ z < L1, ∀ k < 4, pbF cb db (1 + z) k = pbF cb1 db1 z k := fun z hz k hk => by
    have := hBmid (4 * z + k) (mul_add_lt_mul' hz hk)
    simp only [List.length_cons, List.length_nil] at this
    rw [pbF, pbF, ← this]; congr 1; push_cast; ring
  have k1 : ∀ k < 4, pbF cb db 1 k = pbF cb1 db1 0 k := fun k hk => by
    have := hBm 0 hL1 k hk; rwa [add_zero] at this
  have hHm : ∀ i < L1 + 1, beta ch dh (1 + i) = beta ch1 dh1 i := fun i hi => by
    simpa using hHmid i hi
  have g0 : beta ch dh 0 = tok + 32 * code1 := by simpa using hHpre 0 _ rfl
  have hpos : (0 : V) < 1 + L1 := lt_of_lt_of_le hL1 le_add_self
  refine ⟨cb, db, ch, dh, hpos, b1, b2, b3, ?_, g0, fun x hx => ?_⟩
  · rw [hHm L1 (by simp)]; exact e1
  · rcases eq_zero_or_pos x with rfl | hxpos
    · refine ⟨⟨by rw [b1]; exact hpos, by rw [b1, zero_add], Or.inr (Or.inl ⟨?_, ?_, ?_⟩)⟩, ?_⟩
      · rw [zero_add]; exact lt_add_of_pos_right 1 hL1
      · rw [b1, zero_add, k1 1 (by norm_num), s1]
      · rw [b0, b2, b3, zero_add, k1 2 (by norm_num), k1 3 (by norm_num), m1, i1]; exact h
      · have := hHm 0 (by simp)
        rw [add_zero, c1] at this
        rw [g0, b0, zero_add, this]
    · obtain ⟨y, rfl⟩ := le_iff_exists_add.mp (pos_iff_one_le.mp hxpos)
      have hy : y < L1 := by simpa using hx
      refine ⟨(r1 y hy).1.shift hBm (le_refl _) hy, ?_⟩
      rw [hHm y (lt_trans hy (by simp)), hBm y hy 0 (by norm_num), add_assoc,
        hHm (y + 1) (by simpa using hy)]
      exact (r1 y hy).2

/-- The block of an expression with two subexpressions. -/
lemma PBlockV.binary {tok node isF cb1 db1 ch1 dh1 L1 code1 n1 f1 cb2 db2 ch2 dh2 L2 code2 n2 f2 : V}
    (hb1 : PBlockV tF fF nT nF cb1 db1 ch1 dh1 L1 code1 n1 f1)
    (hb2 : PBlockV tF fF nT nF cb2 db2 ch2 dh2 L2 code2 n2 f2)
    (h : BinOk tF fF nT nF tok node isF n1 f1 n2 f2) :
    ∃ cb db ch dh : V, PBlockV tF fF nT nF cb db ch dh (1 + L1 + L2)
      (tok + 32 * (code1 + Exp.exp (5 * L1) * code2)) node isF := by
  obtain ⟨hL1, s1, m1, i1, e1, c1, r1⟩ := hb1
  obtain ⟨hL2, s2, m2, i2, e2, c2, r2⟩ := hb2
  obtain ⟨cb, db, hBpre, hBmid, -⟩ :=
    beta_splice [tok, 1 + L1 + L2, node, isF]
      (g := fun i : V => if i < 4 * L1 then beta cb1 db1 i else beta cb2 db2 (i - 4 * L1))
      (definable_ite_lt _ (by definability) (by definability)) (4 * L1 + 4 * L2) []
  obtain ⟨ch, dh, hHpre, hHmid, -⟩ :=
    beta_splice [tok + 32 * (code1 + Exp.exp (5 * L1) * code2)]
      (g := fun i : V => if i < L1 then beta ch1 dh1 i + Exp.exp (5 * (L1 - i)) * code2
        else beta ch2 dh2 (i - L1))
      (definable_ite_lt _ (by definability) (by definability)) (L1 + L2 + 1) []
  have b0 : pbF cb db 0 0 = tok := by simpa [pbF] using hBpre 0 _ rfl
  have b1 : pbF cb db 0 1 = 1 + L1 + L2 := by simpa [pbF] using hBpre 1 _ rfl
  have b2 : pbF cb db 0 2 = node := by simpa [pbF] using hBpre 2 _ rfl
  have b3 : pbF cb db 0 3 = isF := by simpa [pbF] using hBpre 3 _ rfl
  have hBm1 : ∀ z < L1, ∀ k < 4, pbF cb db (1 + z) k = pbF cb1 db1 z k := fun z hz k hk => by
    have hlt : 4 * z + k < 4 * L1 := mul_add_lt_mul' hz hk
    have := hBmid (4 * z + k) (lt_of_lt_of_le hlt le_self_add)
    simp only [List.length_cons, List.length_nil, hlt, ↓reduceIte] at this
    rw [pbF, pbF, ← this]; congr 1; push_cast; ring
  have hBm2 : ∀ z < L2, ∀ k < 4, pbF cb db (1 + L1 + z) k = pbF cb2 db2 z k := fun z hz k hk => by
    have hlt : 4 * z + k < 4 * L2 := mul_add_lt_mul' hz hk
    have hge : ¬ (4 * L1 + (4 * z + k) < 4 * L1) := not_lt.mpr le_self_add
    have := hBmid (4 * L1 + (4 * z + k)) (by simpa using hlt)
    simp only [List.length_cons, List.length_nil, hge, ↓reduceIte, add_tsub_cancel_left] at this
    rw [pbF, pbF, ← this]; congr 1; push_cast; ring
  have k1 : ∀ k < 4, pbF cb db 1 k = pbF cb1 db1 0 k := fun k hk => by
    have := hBm1 0 hL1 k hk; rwa [add_zero] at this
  have k2 : ∀ k < 4, pbF cb db (1 + L1) k = pbF cb2 db2 0 k := fun k hk => by
    have := hBm2 0 hL2 k hk; rwa [add_zero] at this
  have hH1 : ∀ x ≤ L1, beta ch dh (1 + x) =
      beta ch1 dh1 x + Exp.exp (5 * (L1 - x)) * code2 := fun x hx => by
    have := hHmid x (lt_of_le_of_lt hx (lt_of_le_of_lt le_self_add (lt_add_one _)))
    simp only [List.length_cons, List.length_nil, Nat.cast_one, zero_add] at this
    rcases lt_or_eq_of_le hx with hlt | rfl
    · simpa [hlt] using this
    · simpa [e1, c2] using this
  have hH2 : ∀ x ≤ L2, beta ch dh (1 + L1 + x) = beta ch2 dh2 x := fun x hx => by
    have hge : ¬ (L1 + x < L1) := not_lt.mpr le_self_add
    have := hHmid (L1 + x) (by
      rw [add_assoc]; simpa using lt_of_le_of_lt hx (lt_add_one L2))
    simp only [List.length_cons, List.length_nil, Nat.cast_one, zero_add, hge,
      ↓reduceIte, add_tsub_cancel_left] at this
    rw [← this, add_assoc]
  have g0 : beta ch dh 0 = tok + 32 * (code1 + Exp.exp (5 * L1) * code2) := by
    simpa using hHpre 0 _ rfl
  have hpos : (0 : V) < 1 + L1 + L2 := lt_of_lt_of_le hL2 le_add_self
  refine ⟨cb, db, ch, dh, hpos, b1, b2, b3, ?_, g0, fun x hx => ?_⟩
  · rw [hH2 L2 (le_refl _)]; exact e2
  · rcases eq_zero_or_pos x with rfl | hxpos
    · refine ⟨⟨by rw [b1]; exact hpos, by rw [b1, zero_add],
        Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩)⟩, ?_⟩
      · rw [zero_add, add_assoc]; exact lt_add_of_pos_right 1 (lt_of_lt_of_le hL1 le_self_add)
      · rw [zero_add, k1 1 (by norm_num), s1]; exact lt_add_of_pos_right _ hL2
      · rw [b1, zero_add, k1 1 (by norm_num), s1, k2 1 (by norm_num), s2]
      · rw [b0, b2, b3, zero_add, k1 1 (by norm_num), s1, k1 2 (by norm_num),
          k1 3 (by norm_num), k2 2 (by norm_num), k2 3 (by norm_num), m1, i1, m2, i2]
        exact h
      · have := hH1 0 (Arithmetic.zero_le _)
        rw [add_zero, c1, tsub_zero] at this
        rw [g0, b0, zero_add, this]
    · obtain ⟨y, rfl⟩ := le_iff_exists_add.mp (pos_iff_one_le.mp hxpos)
      have hy : y < L1 + L2 := by
        have : 1 + y < 1 + (L1 + L2) := by rw [← add_assoc]; exact hx
        simpa using this
      rcases lt_or_ge y L1 with hy1 | hy1
      · refine ⟨(r1 y hy1).1.shift hBm1 le_self_add hy1, ?_⟩
        obtain ⟨z, hz⟩ := le_iff_exists_add.mp (lt_iff_succ_le.mp hy1)
        have q1 : L1 - y = z + 1 := by rw [hz, add_assoc, add_tsub_cancel_left, add_comm]
        have q2 : L1 - (y + 1) = z := by rw [hz, add_tsub_cancel_left]
        rw [hH1 y (le_of_lt hy1), hBm1 y hy1 0 (by norm_num), add_assoc,
          hH1 (y + 1) (lt_iff_succ_le.mp hy1), (r1 y hy1).2, q1, q2, exp_five_mul_succ']
        ring
      · obtain ⟨z, rfl⟩ := le_iff_exists_add.mp hy1
        have hz : z < L2 := by simpa using hy
        rw [← add_assoc]
        refine ⟨(r2 z hz).1.shift hBm2 (le_refl _) hz, ?_⟩
        rw [hH2 z (le_of_lt hz), hBm2 z hz 0 (by norm_num), add_assoc (1 + L1) z 1,
          hH2 (z + 1) (lt_iff_succ_le.mp hz)]
        exact (r2 z hz).2

end

/-! ### Numerals -/

open Classical in
/-- The parse block of a numeral of the bank, with the record `p` (a copy of the numeral's top
record) in place of the top record. -/
lemma PBlockV.ofNum {tF fF : V → V → V} {nT nF c d nB cb db ch dh L code p : V}
    (hb : NumBlockV c d nB cb db ch dh L code)
    (hT : ∀ i < nB, ∀ k < 3, tF i k = dagT c d i k) (hnB : nB ≤ nT) (hp : p < nT)
    (hpk : ∀ k < 3, tF p k = tF (blkF cb db 0 2) k) :
    ∃ cb' db' : V, PBlockV tF fF nT nF cb' db' ch dh L code p 0 := by
  obtain ⟨hL, hsp0, hhL, hh0, hrec⟩ := hb
  have hf : 𝚺ᴬ₁-Function₁ (fun i : V => if i < 4 then listFn [blkF cb db 0 0, L, p, 0] 0 i
      else if i % 4 < 3 then beta cb db (3 * (i / 4) + i % 4) else 0) :=
    definable_ite_lt _ (listFn_definable _ 0)
      (definable_ite_lt' (by definability) (by definability) (by definability) (by definability))
  obtain ⟨cb', db', hB⟩ := beta_realize hf (4 * L)
  have hhead : ∀ (k : ℕ) (v : V), [blkF cb db 0 0, L, p, 0][k]? = some v →
      pbF cb' db' 0 (k : V) = v := fun k v hv => by
    have hk : k < 4 := by
      have := (List.getElem?_eq_some_iff.mp hv).1; simpa using this
    have hk4 : (k : V) < 4 := by exact_mod_cast hk
    have hlt : (k : V) < 4 * L :=
      lt_of_lt_of_le hk4 (le_mul_of_one_le_right (by norm_num) (pos_iff_one_le.mp hL))
    rw [pbF, mul_zero, zero_add, hB _ hlt]
    simp only [hk4, ↓reduceIte]
    simpa using listFn_get _ 0 k v hv
  have b0 : pbF cb' db' 0 0 = blkF cb db 0 0 := by exact_mod_cast hhead 0 _ rfl
  have b1 : pbF cb' db' 0 1 = L := by exact_mod_cast hhead 1 _ rfl
  have b2 : pbF cb' db' 0 2 = p := by exact_mod_cast hhead 2 _ rfl
  have b3 : pbF cb' db' 0 3 = 0 := by exact_mod_cast hhead 3 _ rfl
  have htail : ∀ x < L, 0 < x → ∀ k < 4,
      pbF cb' db' x k = if k < 3 then blkF cb db x k else 0 := fun x hx hx0 k hk => by
    have hlt : 4 * x + k < 4 * L := mul_add_lt_mul' hx hk
    have hge : ¬ (4 * x + k < 4) :=
      not_lt.mpr (le_trans (le_mul_of_one_le_right (by norm_num) (pos_iff_one_le.mp hx0))
        le_self_add)
    rw [pbF, hB _ hlt]
    simp only [hge, ↓reduceIte]
    rw [div_mul_add' x 4 hk, mul_comm 4 x, mod_mul_add_of_lt x 4 hk]
    rfl
  have f0 : ∀ x < L, pbF cb' db' x 0 = blkF cb db x 0 := fun x hx => by
    rcases eq_zero_or_pos x with rfl | h0
    · exact b0
    · rw [htail x hx h0 0 (by norm_num), ite_eq_left (by norm_num)]
  have f1 : ∀ x < L, pbF cb' db' x 1 = blkF cb db x 1 := fun x hx => by
    rcases eq_zero_or_pos x with rfl | h0
    · rw [b1, hsp0]
    · rw [htail x hx h0 1 (by norm_num), ite_eq_left (by norm_num)]
  have f2 : ∀ x < L, 0 < x → pbF cb' db' x 2 = blkF cb db x 2 := fun x hx h0 => by
    rw [htail x hx h0 2 (by norm_num), ite_eq_left (by norm_num)]
  have f3 : ∀ x < L, pbF cb' db' x 3 = 0 := fun x hx => by
    rcases eq_zero_or_pos x with rfl | h0
    · exact b3
    · rw [htail x hx h0 3 (by norm_num), ite_eq_right (_root_.lt_irrefl _)]
  -- the record read at entry `x` has the fields of the bank record
  have hnode : ∀ x < L, pbF cb' db' x 2 < nT ∧
      ∀ k < 3, tF (pbF cb' db' x 2) k = dagT c d (blkF cb db x 2) k := fun x hx => by
    have hn := (hrec x hx).1.2.2.1
    rcases eq_zero_or_pos x with rfl | h0
    · rw [b2]
      exact ⟨hp, fun k hk => by rw [hpk k hk, hT _ hn k hk]⟩
    · rw [f2 x hx h0]
      exact ⟨lt_of_lt_of_le hn hnB, fun k hk => hT _ hn k hk⟩
  refine ⟨cb', db', hL, b1, b2, b3, hhL, hh0, fun x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨q1, q2, q3, hc⟩ := (hrec x hx).1
    obtain ⟨hn, ht⟩ := hnode x hx
    refine ⟨by rw [f1 x hx]; exact q1, by rw [f1 x hx]; exact q2, ?_⟩
    rw [f0 x hx, f1 x hx, f3 x hx]
    rcases hc with ⟨a, b, c0⟩ | ⟨a, b, c0⟩ | ⟨a, x1, pL, sp, c0, c1, c2⟩
    · exact Or.inl ⟨b, Or.inl ⟨rfl, hn, Or.inl ⟨a, by rw [ht 0 (by norm_num)]; exact c0⟩⟩⟩
    · exact Or.inl ⟨b, Or.inl ⟨rfl, hn,
        Or.inr (Or.inl ⟨a, by rw [ht 0 (by norm_num)]; exact c0⟩)⟩⟩
    · have hx1pos : 0 < x + 1 := by simp
      have hppos : 0 < x + 1 + blkF cb db (x + 1) 1 := lt_of_lt_of_le hx1pos le_self_add
      refine Or.inr (Or.inr ⟨x1, by rw [f1 _ x1]; exact pL, ?_, ?_⟩)
      · rw [f1 _ x1, f1 _ pL]
        have : x + blkF cb db x 1 =
            x + (1 + blkF cb db (x + 1) 1 + blkF cb db (x + 1 + blkF cb db (x + 1) 1) 1) := by
          rw [sp]; ring
        exact add_left_cancel this
      · rw [f1 _ x1, f2 _ x1 hx1pos, f3 _ x1, f2 _ pL hppos, f3 _ pL]
        exact Or.inl ⟨rfl, hn, a, rfl, rfl, by rw [ht 0 (by norm_num)]; exact c0,
          by rw [ht 1 (by norm_num)]; exact c1, by rw [ht 2 (by norm_num)]; exact c2⟩
  · rw [f0 x hx]; exact (hrec x hx).2

end SOA.Logic.ArithPA
