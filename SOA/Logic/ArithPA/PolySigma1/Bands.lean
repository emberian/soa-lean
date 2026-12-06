import SOA.Logic.ArithPA.PolySigma1.Block

set_option autoImplicit false

/-!
# The bands of the instantiation proof

The term, formula, rewrite, step and parse bands of the proof of `∀¹ θ 🡒 θ` at numerals, as
explicit `𝚺₁`-definable functions of a record index and a field index:

* `allT`: a numeral bank, then the skeleton's term records moved up by `N`, each free-variable
  leaf replaced by a copy of the top record of its numeral;
* `allF`: the skeleton's formula records, the arguments of atoms moved up by `N`;
* `allR`: an identity rewrite record for every bank record at every depth, then the skeleton's
  rewrite records for the instantiation (any other record replaced by a fixed one);
* `allS`: the single instantiation step;
* `allP`: a parse block read with absolute end positions.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Tables -/

lemma listFn_ge (l : List V) (s i : V) (h : s + (l.length : V) ≤ i) : listFn l s i = 0 := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have h' : s + 1 + (l.length : V) ≤ i := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
      rw [add_assoc, add_comm 1]; exact h
    have hn : ¬ i < s + 1 := not_lt.mpr (le_trans le_self_add h')
    simp only [listFn, hn, ↓reduceIte]
    exact ih (s + 1) h'

open Classical in
/-- The function of a record index `x` and a field index `k` whose field `s + j` is `l[j] x`. -/
noncomputable def fnTab : List (V → V) → V → V → V → V
  | [], _, _, _ => 0
  | f :: l, s, x, k => if k < s + 1 then f x else fnTab l (s + 1) x k

lemma fnTab_eq (l : List (V → V)) (s x k : V) :
    fnTab l s x k = listFn (l.map (fun f => f x)) s k := by
  induction l generalizing s with
  | nil => rfl
  | cons f l ih => simp only [fnTab, List.map_cons, listFn, ih]

lemma fnTab_get (l : List (V → V)) (x : V) (k : ℕ) (f : V → V) (hk : l[k]? = some f) :
    fnTab l 0 x (k : V) = f x := by
  rw [fnTab_eq]
  have := listFn_get (l.map (fun f => f x)) 0 k (f x) (by simp [hk])
  simpa using this

lemma fnTab_get' {l : List (V → V)} {T : V → V → V} (hT : T = fnTab l 0) (x : V) (k : ℕ)
    {f : V → V} (hk : l[k]? = some f) : T x (k : V) = f x := by
  rw [hT]; exact fnTab_get l x k f hk

lemma fnTab_getN {l : List (V → V)} {T : V → V → V} (hT : T = fnTab l 0) (x : V) (k : ℕ)
    (kv : V) (hkv : (k : V) = kv) {f : V → V} (hk : l[k]? = some f) : T x kv = f x := by
  subst hkv; exact fnTab_get' hT x k hk

lemma fnTab_def_nil (s : V) : 𝚺ᴬ₁-Function₂ (fnTab ([] : List (V → V)) s) := by
  have h : fnTab ([] : List (V → V)) s = fun _ _ => 0 := by funext x k; rfl
  rw [h]; definability

open Classical in
lemma fnTab_def_cons {f : V → V} {l : List (V → V)} (hf : 𝚺ᴬ₁-Function₁ f)
    (hl : ∀ s : V, 𝚺ᴬ₁-Function₂ (fnTab l s)) (s : V) : 𝚺ᴬ₁-Function₂ (fnTab (f :: l) s) := by
  have hl' := hl (s + 1)
  have h : 𝚺ᴬ₁-Relation₃ (fun y x k : V =>
      (k < s + 1 ∧ y = f x) ∨ (s + 1 ≤ k ∧ y = fnTab l (s + 1) x k)) := by
    definability
  refine .of_iff h (fun v => ?_)
  by_cases hx : v 2 < s + 1
  · simp [fnTab, hx, not_le.mpr hx]
  · simp [fnTab, hx, not_lt.mp hx]

/-! ### Definability of the pieces -/

lemma def_comp {f g : V → V} (hf : 𝚺ᴬ₁-Function₁ f) (hg : 𝚺ᴬ₁-Function₁ g) :
    𝚺ᴬ₁-Function₁ (fun x : V => f (g x)) := by definability

lemma def_add {f g : V → V} (hf : 𝚺ᴬ₁-Function₁ f) (hg : 𝚺ᴬ₁-Function₁ g) :
    𝚺ᴬ₁-Function₁ (fun x : V => f x + g x) := by definability

lemma def_addc (a : V) {f : V → V} (hf : 𝚺ᴬ₁-Function₁ f) :
    𝚺ᴬ₁-Function₁ (fun x : V => a + f x) := by definability

lemma def_mulc (a : V) {f : V → V} (hf : 𝚺ᴬ₁-Function₁ f) :
    𝚺ᴬ₁-Function₁ (fun x : V => a * f x) := by definability

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma def_const (a : V) : 𝚺ᴬ₁-Function₁ (fun _ : V => a) := by definability

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma def_id : 𝚺ᴬ₁-Function₁ (fun x : V => x) := by definability

lemma def_sub (N : V) : 𝚺ᴬ₁-Function₁ (fun x : V => x - N) := by definability

lemma def_div (N : V) : 𝚺ᴬ₁-Function₁ (fun x : V => x / N) := by definability

lemma def_mod (N : V) : 𝚺ᴬ₁-Function₁ (fun x : V => x % N) := by definability

lemma def_dagT (c d k : V) : 𝚺ᴬ₁-Function₁ (fun i : V => dagT c d i k) := by
  show 𝚺ᴬ₁-Function₁ (fun i : V => beta c d (5 * i + k))
  definability

lemma def_dagF (c d off k : V) : 𝚺ᴬ₁-Function₁ (fun i : V => dagF c d off i k) := by
  show 𝚺ᴬ₁-Function₁ (fun i : V => beta c d (off + 7 * i + k))
  definability

lemma def_dagR (c d off k : V) : 𝚺ᴬ₁-Function₁ (fun i : V => dagR c d off i k) := by
  show 𝚺ᴬ₁-Function₁ (fun i : V => beta c d (off + 8 * i + k))
  definability

lemma def_pbF (cb db k : V) : 𝚺ᴬ₁-Function₁ (fun j : V => pbF cb db j k) := by
  unfold pbF; definability

/-! ### The term band -/

open Classical in
/-- Field `k` of term record `i`: a bank record, or a skeleton record with its arguments moved by
`sh`, or the top record of a numeral in place of a free-variable leaf. -/
noncomputable def tBand (cN dN c₀ d₀ N : V) (tops : List V) (sh k i : V) : V :=
  if i < N then dagT cN dN i k
  else if dagT c₀ d₀ (i - N) 0 < 3 then dagT c₀ d₀ (i - N) k
  else if dagT c₀ d₀ (i - N) 0 < 4 then dagT cN dN (listFn tops 0 (dagT c₀ d₀ (i - N) 1)) k
  else sh + dagT c₀ d₀ (i - N) k

lemma tBand_definable (cN dN c₀ d₀ N : V) (tops : List V) (sh k : V) :
    𝚺ᴬ₁-Function₁ (tBand cN dN c₀ d₀ N tops sh k) := by
  have hs := def_sub N
  have tg := def_comp (def_dagT c₀ d₀ 0) hs
  have a1 := def_comp (def_dagT c₀ d₀ 1) hs
  have fk := def_comp (def_dagT c₀ d₀ k) hs
  have lf := def_comp (def_dagT cN dN k) (def_comp (listFn_definable tops 0) a1)
  unfold tBand
  exact definable_ite_lt N (def_dagT cN dN k)
    (definable_ite_lt' tg (def_const 3) fk
      (definable_ite_lt' tg (def_const 4) lf (def_addc sh fk)))

/-- The term band. -/
noncomputable def allT (cN dN c₀ d₀ N : V) (tops : List V) : V → V → V :=
  fnTab [tBand cN dN c₀ d₀ N tops 0 0, tBand cN dN c₀ d₀ N tops N 1,
    tBand cN dN c₀ d₀ N tops N 2, tBand cN dN c₀ d₀ N tops 0 3, tBand cN dN c₀ d₀ N tops 0 4] 0

lemma allT_definable (cN dN c₀ d₀ N : V) (tops : List V) :
    𝚺ᴬ₁-Function₂ (allT cN dN c₀ d₀ N tops) :=
  fnTab_def_cons (tBand_definable ..) (fnTab_def_cons (tBand_definable ..)
    (fnTab_def_cons (tBand_definable ..) (fnTab_def_cons (tBand_definable ..)
      (fnTab_def_cons (tBand_definable ..) fnTab_def_nil)))) 0

section

variable {cN dN c₀ d₀ N : V} {tops : List V}

lemma allT_val (i : V) :
    allT cN dN c₀ d₀ N tops i 0 = tBand cN dN c₀ d₀ N tops 0 0 i ∧
    allT cN dN c₀ d₀ N tops i 1 = tBand cN dN c₀ d₀ N tops N 1 i ∧
    allT cN dN c₀ d₀ N tops i 2 = tBand cN dN c₀ d₀ N tops N 2 i ∧
    allT cN dN c₀ d₀ N tops i 3 = tBand cN dN c₀ d₀ N tops 0 3 i ∧
    allT cN dN c₀ d₀ N tops i 4 = tBand cN dN c₀ d₀ N tops 0 4 i :=
  ⟨fnTab_getN (T := allT cN dN c₀ d₀ N tops) rfl i 0 0 (by simp) (by rfl), fnTab_getN (T := allT cN dN c₀ d₀ N tops) rfl i 1 1 (by simp) (by rfl),
    fnTab_getN (T := allT cN dN c₀ d₀ N tops) rfl i 2 2 (by simp) (by rfl), fnTab_getN (T := allT cN dN c₀ d₀ N tops) rfl i 3 3 (by simp) (by rfl),
    fnTab_getN (T := allT cN dN c₀ d₀ N tops) rfl i 4 4 (by simp) (by rfl)⟩

lemma tBand_bank {sh k i : V} (h : i < N) :
    tBand cN dN c₀ d₀ N tops sh k i = dagT cN dN i k := by
  rw [tBand, ite_eq_left h]

open Classical in
lemma tBand_skel (sh k j : V) :
    tBand cN dN c₀ d₀ N tops sh k (N + j) =
      if dagT c₀ d₀ j 0 < 3 then dagT c₀ d₀ j k
      else if dagT c₀ d₀ j 0 < 4 then dagT cN dN (listFn tops 0 (dagT c₀ d₀ j 1)) k
      else sh + dagT c₀ d₀ j k := by
  rw [tBand, ite_eq_right (not_lt.mpr le_self_add), add_tsub_cancel_left]

/-- Bank records. -/
theorem allT_bank {i : V} (hi : i < N) :
    ∀ k < 5, allT cN dN c₀ d₀ N tops i k = dagT cN dN i k := by
  intro k hk
  obtain ⟨a0, a1, a2, a3, a4⟩ := allT_val (cN := cN) (dN := dN) (c₀ := c₀) (d₀ := d₀) (N := N)
    (tops := tops) i
  rcases lt_five_cases hk with rfl | rfl | rfl | rfl | rfl
  · rw [a0, tBand_bank hi]
  · rw [a1, tBand_bank hi]
  · rw [a2, tBand_bank hi]
  · rw [a3, tBand_bank hi]
  · rw [a4, tBand_bank hi]

/-- Skeleton records `0`, `1` and bound variables are copied. -/
theorem allT_low {j : V} (h : dagT c₀ d₀ j 0 < 3) :
    ∀ k < 5, allT cN dN c₀ d₀ N tops (N + j) k = dagT c₀ d₀ j k := by
  intro k hk
  obtain ⟨a0, a1, a2, a3, a4⟩ := allT_val (cN := cN) (dN := dN) (c₀ := c₀) (d₀ := d₀) (N := N)
    (tops := tops) (N + j)
  rcases lt_five_cases hk with rfl | rfl | rfl | rfl | rfl
  · rw [a0, tBand_skel, ite_eq_left h]
  · rw [a1, tBand_skel, ite_eq_left h]
  · rw [a2, tBand_skel, ite_eq_left h]
  · rw [a3, tBand_skel, ite_eq_left h]
  · rw [a4, tBand_skel, ite_eq_left h]

/-- A free-variable leaf is the top record of its numeral. -/
theorem allT_leaf {j : V} (h : dagT c₀ d₀ j 0 = 3) :
    ∀ k < 5, allT cN dN c₀ d₀ N tops (N + j) k =
      dagT cN dN (listFn tops 0 (dagT c₀ d₀ j 1)) k := by
  intro k hk
  obtain ⟨a0, a1, a2, a3, a4⟩ := allT_val (cN := cN) (dN := dN) (c₀ := c₀) (d₀ := d₀) (N := N)
    (tops := tops) (N + j)
  have n3 : ¬ dagT c₀ d₀ j 0 < 3 := by rw [h]; exact _root_.lt_irrefl _
  have l4 : dagT c₀ d₀ j 0 < 4 := by rw [h]; norm_num
  rcases lt_five_cases hk with rfl | rfl | rfl | rfl | rfl
  · rw [a0, tBand_skel, ite_eq_right n3, ite_eq_left l4]
  · rw [a1, tBand_skel, ite_eq_right n3, ite_eq_left l4]
  · rw [a2, tBand_skel, ite_eq_right n3, ite_eq_left l4]
  · rw [a3, tBand_skel, ite_eq_right n3, ite_eq_left l4]
  · rw [a4, tBand_skel, ite_eq_right n3, ite_eq_left l4]

/-- Sums and products have their arguments moved by `N`. -/
theorem allT_bin {j : V} (h : 4 ≤ dagT c₀ d₀ j 0) :
    allT cN dN c₀ d₀ N tops (N + j) 0 = dagT c₀ d₀ j 0 ∧
    allT cN dN c₀ d₀ N tops (N + j) 1 = N + dagT c₀ d₀ j 1 ∧
    allT cN dN c₀ d₀ N tops (N + j) 2 = N + dagT c₀ d₀ j 2 ∧
    allT cN dN c₀ d₀ N tops (N + j) 3 = dagT c₀ d₀ j 3 ∧
    allT cN dN c₀ d₀ N tops (N + j) 4 = dagT c₀ d₀ j 4 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := allT_val (cN := cN) (dN := dN) (c₀ := c₀) (d₀ := d₀) (N := N)
    (tops := tops) (N + j)
  have n3 : ¬ dagT c₀ d₀ j 0 < 3 := not_lt.mpr (le_trans (by norm_num) h)
  have n4 : ¬ dagT c₀ d₀ j 0 < 4 := not_lt.mpr h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [a0, tBand_skel, ite_eq_right n3, ite_eq_right n4, zero_add]
  · rw [a1, tBand_skel, ite_eq_right n3, ite_eq_right n4]
  · rw [a2, tBand_skel, ite_eq_right n3, ite_eq_right n4]
  · rw [a3, tBand_skel, ite_eq_right n3, ite_eq_right n4, zero_add]
  · rw [a4, tBand_skel, ite_eq_right n3, ite_eq_right n4, zero_add]

end

/-! ### The formula band -/

open Classical in
/-- Argument `k` of formula record `i`, moved by `sh` if the record is an atom. -/
noncomputable def fBand (c₀ d₀ offF₀ sh k i : V) : V :=
  if dagF c₀ d₀ offF₀ i 0 < 2 then dagF c₀ d₀ offF₀ i k
  else if dagF c₀ d₀ offF₀ i 0 < 6 then sh + dagF c₀ d₀ offF₀ i k
  else dagF c₀ d₀ offF₀ i k

lemma fBand_definable (c₀ d₀ offF₀ sh k : V) : 𝚺ᴬ₁-Function₁ (fBand c₀ d₀ offF₀ sh k) := by
  unfold fBand
  exact definable_ite_lt' (def_dagF c₀ d₀ offF₀ 0) (def_const 2) (def_dagF c₀ d₀ offF₀ k)
    (definable_ite_lt' (def_dagF c₀ d₀ offF₀ 0) (def_const 6)
      (def_addc sh (def_dagF c₀ d₀ offF₀ k)) (def_dagF c₀ d₀ offF₀ k))

/-- The formula band. -/
noncomputable def allF (c₀ d₀ offF₀ N : V) : V → V → V :=
  fnTab [fun i => dagF c₀ d₀ offF₀ i 0, fBand c₀ d₀ offF₀ N 1, fBand c₀ d₀ offF₀ N 2,
    fun i => dagF c₀ d₀ offF₀ i 3, fun i => dagF c₀ d₀ offF₀ i 4, fun i => dagF c₀ d₀ offF₀ i 5,
    fun i => dagF c₀ d₀ offF₀ i 6] 0

lemma allF_definable (c₀ d₀ offF₀ N : V) : 𝚺ᴬ₁-Function₂ (allF c₀ d₀ offF₀ N) :=
  fnTab_def_cons (def_dagF ..) (fnTab_def_cons (fBand_definable ..)
    (fnTab_def_cons (fBand_definable ..) (fnTab_def_cons (def_dagF ..)
      (fnTab_def_cons (def_dagF ..) (fnTab_def_cons (def_dagF ..)
        (fnTab_def_cons (def_dagF ..) fnTab_def_nil)))))) 0

section

variable {c₀ d₀ offF₀ N : V}

theorem allF_fix (i : V) :
    allF c₀ d₀ offF₀ N i 0 = dagF c₀ d₀ offF₀ i 0 ∧ allF c₀ d₀ offF₀ N i 3 = dagF c₀ d₀ offF₀ i 3 ∧
    allF c₀ d₀ offF₀ N i 4 = dagF c₀ d₀ offF₀ i 4 ∧ allF c₀ d₀ offF₀ N i 5 = dagF c₀ d₀ offF₀ i 5 ∧
    allF c₀ d₀ offF₀ N i 6 = dagF c₀ d₀ offF₀ i 6 :=
  ⟨fnTab_getN (T := allF c₀ d₀ offF₀ N) rfl i 0 0 (by simp) (by rfl), fnTab_getN (T := allF c₀ d₀ offF₀ N) rfl i 3 3 (by simp) (by rfl),
    fnTab_getN (T := allF c₀ d₀ offF₀ N) rfl i 4 4 (by simp) (by rfl), fnTab_getN (T := allF c₀ d₀ offF₀ N) rfl i 5 5 (by simp) (by rfl),
    fnTab_getN (T := allF c₀ d₀ offF₀ N) rfl i 6 6 (by simp) (by rfl)⟩

lemma allF_arg (i : V) :
    allF c₀ d₀ offF₀ N i 1 = fBand c₀ d₀ offF₀ N 1 i ∧
    allF c₀ d₀ offF₀ N i 2 = fBand c₀ d₀ offF₀ N 2 i :=
  ⟨fnTab_getN (T := allF c₀ d₀ offF₀ N) rfl i 1 1 (by simp) (by rfl), fnTab_getN (T := allF c₀ d₀ offF₀ N) rfl i 2 2 (by simp) (by rfl)⟩

theorem allF_atom {i : V} (h2 : 2 ≤ dagF c₀ d₀ offF₀ i 0) (h6 : dagF c₀ d₀ offF₀ i 0 < 6) :
    allF c₀ d₀ offF₀ N i 1 = N + dagF c₀ d₀ offF₀ i 1 ∧
    allF c₀ d₀ offF₀ N i 2 = N + dagF c₀ d₀ offF₀ i 2 := by
  obtain ⟨a1, a2⟩ := allF_arg (c₀ := c₀) (d₀ := d₀) (offF₀ := offF₀) (N := N) i
  exact ⟨by rw [a1, fBand, ite_eq_right (not_lt.mpr h2), ite_eq_left h6],
    by rw [a2, fBand, ite_eq_right (not_lt.mpr h2), ite_eq_left h6]⟩

theorem allF_other {i : V} (h : dagF c₀ d₀ offF₀ i 0 < 2 ∨ 6 ≤ dagF c₀ d₀ offF₀ i 0) :
    allF c₀ d₀ offF₀ N i 1 = dagF c₀ d₀ offF₀ i 1 ∧
    allF c₀ d₀ offF₀ N i 2 = dagF c₀ d₀ offF₀ i 2 := by
  obtain ⟨a1, a2⟩ := allF_arg (c₀ := c₀) (d₀ := d₀) (offF₀ := offF₀) (N := N) i
  rcases h with h | h
  · exact ⟨by rw [a1, fBand, ite_eq_left h], by rw [a2, fBand, ite_eq_left h]⟩
  · have n2 : ¬ dagF c₀ d₀ offF₀ i 0 < 2 := not_lt.mpr (le_trans (by norm_num) h)
    exact ⟨by rw [a1, fBand, ite_eq_right n2, ite_eq_right (not_lt.mpr h)],
      by rw [a2, fBand, ite_eq_right n2, ite_eq_right (not_lt.mpr h)]⟩

end

/-! ### The rewrite band -/

open Classical in
/-- A field of the rewrite band: `front` on the identity records, `kept` on a skeleton record of
kind `0` with instantiation term `t0`, and `dummy` on any other skeleton record. -/
noncomputable def rWrap (c₀ d₀ offR₀ Rf t0 dummy : V) (front kept : V → V) (e : V) : V :=
  if e < Rf then front e
  else if 0 < dagR c₀ d₀ offR₀ (e - Rf) 1 then dummy
  else if dagR c₀ d₀ offR₀ (e - Rf) 2 < t0 then dummy
  else if t0 < dagR c₀ d₀ offR₀ (e - Rf) 2 then dummy
  else kept (e - Rf)

lemma rWrap_definable (c₀ d₀ offR₀ Rf t0 dummy : V) {front kept : V → V}
    (hf : 𝚺ᴬ₁-Function₁ front) (hk : 𝚺ᴬ₁-Function₁ kept) :
    𝚺ᴬ₁-Function₁ (rWrap c₀ d₀ offR₀ Rf t0 dummy front kept) := by
  have hs := def_sub Rf
  have k1 := def_comp (def_dagR c₀ d₀ offR₀ 1) hs
  have k2 := def_comp (def_dagR c₀ d₀ offR₀ 2) hs
  unfold rWrap
  exact definable_ite_lt Rf hf
    (definable_ite_lt' (def_const 0) k1 (def_const dummy)
      (definable_ite_lt' k2 (def_const t0) (def_const dummy)
        (definable_ite_lt' (def_const t0) k2 (def_const dummy) (def_comp hk hs))))

section

variable {c₀ d₀ offR₀ Rf t0 dummy : V} {front kept : V → V}

lemma rWrap_front {e : V} (h : e < Rf) :
    rWrap c₀ d₀ offR₀ Rf t0 dummy front kept e = front e := by
  rw [rWrap, ite_eq_left h]

lemma rWrap_kept {x : V} (h1 : dagR c₀ d₀ offR₀ x 1 = 0) (h2 : dagR c₀ d₀ offR₀ x 2 = t0) :
    rWrap c₀ d₀ offR₀ Rf t0 dummy front kept (Rf + x) = kept x := by
  rw [rWrap, ite_eq_right (not_lt.mpr le_self_add), add_tsub_cancel_left,
    ite_eq_right (by rw [h1]; exact _root_.lt_irrefl _), ite_eq_right (by rw [h2]; exact _root_.lt_irrefl _),
    ite_eq_right (by rw [h2]; exact _root_.lt_irrefl _)]

lemma rWrap_dummy {x : V} (h : dagR c₀ d₀ offR₀ x 1 ≠ 0 ∨ dagR c₀ d₀ offR₀ x 2 ≠ t0) :
    rWrap c₀ d₀ offR₀ Rf t0 dummy front kept (Rf + x) = dummy := by
  rw [rWrap, ite_eq_right (not_lt.mpr le_self_add), add_tsub_cancel_left]
  by_cases a : 0 < dagR c₀ d₀ offR₀ x 1
  · rw [ite_eq_left a]
  · rw [ite_eq_right a]
    by_cases b : dagR c₀ d₀ offR₀ x 2 < t0
    · rw [ite_eq_left b]
    · rw [ite_eq_right b]
      by_cases c : t0 < dagR c₀ d₀ offR₀ x 2
      · rw [ite_eq_left c]
      · exfalso
        rcases h with h | h
        · exact a (pos_iff_ne_zero.mpr h)
        · exact h (le_antisymm (not_lt.mp c) (not_lt.mp b))

end

open Classical in
/-- The child pointer of an identity rewrite record at depth `dp` for the bank record `b`. -/
noncomputable def numC (cN dN N dp b kk : V) : V :=
  if dagT cN dN b 0 < 4 then 0 else N * dp + dagT cN dN b kk

open Classical in
/-- Source or destination of a kept rewrite record: moved by `N` for a term rewrite. -/
noncomputable def keptSD (c₀ d₀ offR₀ N k x : V) : V :=
  if dagR c₀ d₀ offR₀ x 0 < 1 then N + dagR c₀ d₀ offR₀ x k else dagR c₀ d₀ offR₀ x k

open Classical in
/-- Child pointer `k` of a kept rewrite record. -/
noncomputable def keptC (cN dN c₀ d₀ offF₀ offR₀ N Rf : V) (tops : List V) (k kk hi x : V) : V :=
  if dagR c₀ d₀ offR₀ x 0 < 1 then
    (if dagT c₀ d₀ (dagR c₀ d₀ offR₀ x 4) 0 < 3 then 0
     else if dagT c₀ d₀ (dagR c₀ d₀ offR₀ x 4) 0 < 4 then
       numC cN dN N (dagR c₀ d₀ offR₀ x 3)
         (listFn tops 0 (dagT c₀ d₀ (dagR c₀ d₀ offR₀ x 4) 1)) kk
     else Rf + dagR c₀ d₀ offR₀ x k)
  else
    (if dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ x 4) 0 < 2 then 0
     else if dagF c₀ d₀ offF₀ (dagR c₀ d₀ offR₀ x 4) 0 < hi then Rf + dagR c₀ d₀ offR₀ x k
     else 0)

lemma numC_front_definable (cN dN N kk : V) :
    𝚺ᴬ₁-Function₁ (fun e : V => numC cN dN N (e / N) (e % N) kk) := by
  have t0 := def_comp (def_dagT cN dN 0) (def_mod N)
  have tk := def_comp (def_dagT cN dN kk) (def_mod N)
  unfold numC
  exact definable_ite_lt' t0 (def_const 4) (def_const 0) (def_add (def_mulc N (def_div N)) tk)

lemma keptSD_definable (c₀ d₀ offR₀ N k : V) : 𝚺ᴬ₁-Function₁ (keptSD c₀ d₀ offR₀ N k) := by
  unfold keptSD
  exact definable_ite_lt' (def_dagR c₀ d₀ offR₀ 0) (def_const 1)
    (def_addc N (def_dagR c₀ d₀ offR₀ k)) (def_dagR c₀ d₀ offR₀ k)

lemma keptC_definable (cN dN c₀ d₀ offF₀ offR₀ N Rf : V) (tops : List V) (k kk hi : V) :
    𝚺ᴬ₁-Function₁ (keptC cN dN c₀ d₀ offF₀ offR₀ N Rf tops k kk hi) := by
  have src := def_dagR c₀ d₀ offR₀ 4
  have tgT := def_comp (def_dagT c₀ d₀ 0) src
  have tgF := def_comp (def_dagF c₀ d₀ offF₀ 0) src
  have tp := def_comp (listFn_definable tops 0) (def_comp (def_dagT c₀ d₀ 1) src)
  have hn : 𝚺ᴬ₁-Function₁ (fun x : V => numC cN dN N (dagR c₀ d₀ offR₀ x 3)
      (listFn tops 0 (dagT c₀ d₀ (dagR c₀ d₀ offR₀ x 4) 1)) kk) := by
    have t0 := def_comp (def_dagT cN dN 0) tp
    have tk := def_comp (def_dagT cN dN kk) tp
    unfold numC
    exact definable_ite_lt' t0 (def_const 4) (def_const 0)
      (def_add (def_mulc N (def_dagR c₀ d₀ offR₀ 3)) tk)
  unfold keptC
  exact definable_ite_lt' (def_dagR c₀ d₀ offR₀ 0) (def_const 1)
    (definable_ite_lt' tgT (def_const 3) (def_const 0)
      (definable_ite_lt' tgT (def_const 4) hn (def_addc Rf (def_dagR c₀ d₀ offR₀ k))))
    (definable_ite_lt' tgF (def_const 2) (def_const 0)
      (definable_ite_lt' tgF (def_const hi) (def_addc Rf (def_dagR c₀ d₀ offR₀ k)) (def_const 0)))

/-- The rewrite band. -/
noncomputable def allR (cN dN c₀ d₀ offF₀ offR₀ N Rf t0 : V) (tops : List V) : V → V → V :=
  fnTab [rWrap c₀ d₀ offR₀ Rf t0 0 (fun _ => 0) (fun x => dagR c₀ d₀ offR₀ x 0),
    rWrap c₀ d₀ offR₀ Rf t0 0 (fun _ => 0) (fun _ => 0),
    rWrap c₀ d₀ offR₀ Rf t0 (N + t0) (fun _ => N + t0) (fun _ => N + t0),
    rWrap c₀ d₀ offR₀ Rf t0 0 (fun e => e / N) (fun x => dagR c₀ d₀ offR₀ x 3),
    rWrap c₀ d₀ offR₀ Rf t0 0 (fun e => e % N) (keptSD c₀ d₀ offR₀ N 4),
    rWrap c₀ d₀ offR₀ Rf t0 0 (fun e => e % N) (keptSD c₀ d₀ offR₀ N 5),
    rWrap c₀ d₀ offR₀ Rf t0 0 (fun e => numC cN dN N (e / N) (e % N) 1)
      (keptC cN dN c₀ d₀ offF₀ offR₀ N Rf tops 6 1 10),
    rWrap c₀ d₀ offR₀ Rf t0 0 (fun e => numC cN dN N (e / N) (e % N) 2)
      (keptC cN dN c₀ d₀ offF₀ offR₀ N Rf tops 7 2 8)] 0

lemma allR_definable (cN dN c₀ d₀ offF₀ offR₀ N Rf t0 : V) (tops : List V) :
    𝚺ᴬ₁-Function₂ (allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops) :=
  fnTab_def_cons (rWrap_definable _ _ _ _ _ _ (def_const _) (def_dagR ..))
    (fnTab_def_cons (rWrap_definable _ _ _ _ _ _ (def_const _) (def_const _))
    (fnTab_def_cons (rWrap_definable _ _ _ _ _ _ (def_const _) (def_const _))
    (fnTab_def_cons (rWrap_definable _ _ _ _ _ _ (def_div _) (def_dagR ..))
    (fnTab_def_cons (rWrap_definable _ _ _ _ _ _ (def_mod _) (keptSD_definable ..))
    (fnTab_def_cons (rWrap_definable _ _ _ _ _ _ (def_mod _) (keptSD_definable ..))
    (fnTab_def_cons (rWrap_definable _ _ _ _ _ _ (numC_front_definable ..) (keptC_definable ..))
    (fnTab_def_cons (rWrap_definable _ _ _ _ _ _ (numC_front_definable ..) (keptC_definable ..))
      fnTab_def_nil))))))) 0

section

variable {cN dN c₀ d₀ offF₀ offR₀ N Rf t0 : V} {tops : List V}

lemma allR_val (e : V) :
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops e 0 =
      rWrap c₀ d₀ offR₀ Rf t0 0 (fun _ => 0) (fun x => dagR c₀ d₀ offR₀ x 0) e ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops e 1 =
      rWrap c₀ d₀ offR₀ Rf t0 0 (fun _ => 0) (fun _ => 0) e ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops e 2 =
      rWrap c₀ d₀ offR₀ Rf t0 (N + t0) (fun _ => N + t0) (fun _ => N + t0) e ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops e 3 =
      rWrap c₀ d₀ offR₀ Rf t0 0 (fun e => e / N) (fun x => dagR c₀ d₀ offR₀ x 3) e ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops e 4 =
      rWrap c₀ d₀ offR₀ Rf t0 0 (fun e => e % N) (keptSD c₀ d₀ offR₀ N 4) e ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops e 5 =
      rWrap c₀ d₀ offR₀ Rf t0 0 (fun e => e % N) (keptSD c₀ d₀ offR₀ N 5) e ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops e 6 =
      rWrap c₀ d₀ offR₀ Rf t0 0 (fun e => numC cN dN N (e / N) (e % N) 1)
        (keptC cN dN c₀ d₀ offF₀ offR₀ N Rf tops 6 1 10) e ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops e 7 =
      rWrap c₀ d₀ offR₀ Rf t0 0 (fun e => numC cN dN N (e / N) (e % N) 2)
        (keptC cN dN c₀ d₀ offF₀ offR₀ N Rf tops 7 2 8) e :=
  ⟨fnTab_getN (T := allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops) rfl e 0 0 (by simp) (by rfl), fnTab_getN (T := allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops) rfl e 1 1 (by simp) (by rfl),
    fnTab_getN (T := allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops) rfl e 2 2 (by simp) (by rfl), fnTab_getN (T := allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops) rfl e 3 3 (by simp) (by rfl),
    fnTab_getN (T := allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops) rfl e 4 4 (by simp) (by rfl), fnTab_getN (T := allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops) rfl e 5 5 (by simp) (by rfl),
    fnTab_getN (T := allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops) rfl e 6 6 (by simp) (by rfl), fnTab_getN (T := allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops) rfl e 7 7 (by simp) (by rfl)⟩

/-- The identity records. -/
theorem allR_front {e : V} (he : e < Rf) :
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops e 0 = 0 ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops e 1 = 0 ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops e 2 = N + t0 ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops e 3 = e / N ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops e 4 = e % N ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops e 5 = e % N ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops e 6 = numC cN dN N (e / N) (e % N) 1 ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops e 7 = numC cN dN N (e / N) (e % N) 2 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := allR_val (cN := cN) (dN := dN) (c₀ := c₀) (d₀ := d₀)
    (offF₀ := offF₀) (offR₀ := offR₀) (N := N) (Rf := Rf) (t0 := t0) (tops := tops) e
  exact ⟨by rw [a0, rWrap_front he], by rw [a1, rWrap_front he], by rw [a2, rWrap_front he],
    by rw [a3, rWrap_front he], by rw [a4, rWrap_front he], by rw [a5, rWrap_front he],
    by rw [a6, rWrap_front he], by rw [a7, rWrap_front he]⟩

/-- A skeleton record that is not an instantiation by `t0` is replaced by a fixed record. -/
theorem allR_dummy {x : V} (h : dagR c₀ d₀ offR₀ x 1 ≠ 0 ∨ dagR c₀ d₀ offR₀ x 2 ≠ t0) :
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops (Rf + x) 0 = 0 ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops (Rf + x) 1 = 0 ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops (Rf + x) 2 = N + t0 ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops (Rf + x) 3 = 0 ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops (Rf + x) 4 = 0 ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops (Rf + x) 5 = 0 ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops (Rf + x) 6 = 0 ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops (Rf + x) 7 = 0 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := allR_val (cN := cN) (dN := dN) (c₀ := c₀) (d₀ := d₀)
    (offF₀ := offF₀) (offR₀ := offR₀) (N := N) (Rf := Rf) (t0 := t0) (tops := tops) (Rf + x)
  exact ⟨by rw [a0, rWrap_dummy h], by rw [a1, rWrap_dummy h], by rw [a2, rWrap_dummy h],
    by rw [a3, rWrap_dummy h], by rw [a4, rWrap_dummy h], by rw [a5, rWrap_dummy h],
    by rw [a6, rWrap_dummy h], by rw [a7, rWrap_dummy h]⟩

/-- A skeleton record that is an instantiation by `t0`. -/
theorem allR_kept {x : V} (h1 : dagR c₀ d₀ offR₀ x 1 = 0) (h2 : dagR c₀ d₀ offR₀ x 2 = t0) :
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops (Rf + x) 0 = dagR c₀ d₀ offR₀ x 0 ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops (Rf + x) 1 = 0 ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops (Rf + x) 2 = N + t0 ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops (Rf + x) 3 = dagR c₀ d₀ offR₀ x 3 ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops (Rf + x) 4 = keptSD c₀ d₀ offR₀ N 4 x ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops (Rf + x) 5 = keptSD c₀ d₀ offR₀ N 5 x ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops (Rf + x) 6 =
      keptC cN dN c₀ d₀ offF₀ offR₀ N Rf tops 6 1 10 x ∧
    allR cN dN c₀ d₀ offF₀ offR₀ N Rf t0 tops (Rf + x) 7 =
      keptC cN dN c₀ d₀ offF₀ offR₀ N Rf tops 7 2 8 x := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := allR_val (cN := cN) (dN := dN) (c₀ := c₀) (d₀ := d₀)
    (offF₀ := offF₀) (offR₀ := offR₀) (N := N) (Rf := Rf) (t0 := t0) (tops := tops) (Rf + x)
  exact ⟨by rw [a0, rWrap_kept h1 h2], by rw [a1, rWrap_kept h1 h2], by rw [a2, rWrap_kept h1 h2],
    by rw [a3, rWrap_kept h1 h2], by rw [a4, rWrap_kept h1 h2], by rw [a5, rWrap_kept h1 h2],
    by rw [a6, rWrap_kept h1 h2], by rw [a7, rWrap_kept h1 h2]⟩

end

/-! ### The step and parse bands -/

/-- The step band: one instantiation step for the formula `iImp` with rewrite record `a1`. -/
noncomputable def allS (iImp a1 : V) : V → V → V :=
  fnTab [fun _ => iImp, fun _ => 4, fun _ => a1, fun _ => 0, fun _ => 0, fun _ => 0] 0

lemma allS_definable (iImp a1 : V) : 𝚺ᴬ₁-Function₂ (allS iImp a1) :=
  fnTab_def_cons (def_const _) (fnTab_def_cons (def_const _)
    (fnTab_def_cons (def_const _) (fnTab_def_cons (def_const _)
      (fnTab_def_cons (def_const _) (fnTab_def_cons (def_const _) fnTab_def_nil))))) 0

theorem allS_val (iImp a1 i : V) :
    allS iImp a1 i 0 = iImp ∧ allS iImp a1 i 1 = 4 ∧ allS iImp a1 i 2 = a1 ∧
    allS iImp a1 i 3 = 0 ∧ allS iImp a1 i 4 = 0 ∧ allS iImp a1 i 5 = 0 :=
  ⟨fnTab_getN (T := allS iImp a1) rfl i 0 0 (by simp) (by rfl), fnTab_getN (T := allS iImp a1) rfl i 1 1 (by simp) (by rfl),
    fnTab_getN (T := allS iImp a1) rfl i 2 2 (by simp) (by rfl), fnTab_getN (T := allS iImp a1) rfl i 3 3 (by simp) (by rfl),
    fnTab_getN (T := allS iImp a1) rfl i 4 4 (by simp) (by rfl), fnTab_getN (T := allS iImp a1) rfl i 5 5 (by simp) (by rfl)⟩

/-- The parse band: a block read with absolute end positions. -/
noncomputable def allP (cb db : V) : V → V → V :=
  fnTab [fun j => pbF cb db j 0, fun j => j + pbF cb db j 1, fun j => pbF cb db j 2,
    fun j => pbF cb db j 3] 0

lemma allP_definable (cb db : V) : 𝚺ᴬ₁-Function₂ (allP cb db) :=
  fnTab_def_cons (def_pbF ..) (fnTab_def_cons (def_add def_id (def_pbF ..))
    (fnTab_def_cons (def_pbF ..) (fnTab_def_cons (def_pbF ..) fnTab_def_nil))) 0

theorem allP_val (cb db j : V) :
    allP cb db j 0 = pbF cb db j 0 ∧ allP cb db j 1 = j + pbF cb db j 1 ∧
    allP cb db j 2 = pbF cb db j 2 ∧ allP cb db j 3 = pbF cb db j 3 :=
  ⟨fnTab_getN (T := allP cb db) rfl j 0 0 (by simp) (by rfl), fnTab_getN (T := allP cb db) rfl j 1 1 (by simp) (by rfl),
    fnTab_getN (T := allP cb db) rfl j 2 2 (by simp) (by rfl), fnTab_getN (T := allP cb db) rfl j 3 3 (by simp) (by rfl)⟩

end SOA.Logic.ArithPA
