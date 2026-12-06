import SOA.Logic.ArithPA.PolySigma1.Bands
import SOA.Logic.ArithPA.PolySigma1.RwShift

set_option autoImplicit false

/-!
# Validity of the term, formula and rewrite bands

`AEPack` says that an array `(c, d)` carries the bands `allT`, `allF`, `allR` built from a numeral
bank `(cN, dN)` and a valid skeleton `(c₀, d₀)`. Under it every term record (`AEPack.termOk`),
formula record (`AEPack.formOk`) and rewrite record (`AEPack.rwOk`) of `(c, d)` is locally valid.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Small facts about tags -/

lemma leaf_fields {c d j : V} (hok : TermRecOkV c d j) (ht : dagT c d j 0 = 3) :
    dagT c d j 3 = 0 ∧ dagT c d j 4 = 1 := by
  simp only [TermRecOkV] at hok
  rcases hok with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, a, b⟩ | ⟨e, -⟩
  · rcases e with e | e <;> (rw [ht] at e; norm_num at e)
  · rw [ht] at e; norm_num at e
  · exact ⟨a, b⟩
  · rcases e with e | e <;> (rw [ht] at e; norm_num at e)

lemma numTag_ne_two {c d i : V} (h : NumTermOkV c d i) : dagT c d i 0 ≠ 2 := by
  rcases h.2.2 with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases e with e | e <;> rw [e] <;> norm_num

lemma numTag_ne_three {c d i : V} (h : NumTermOkV c d i) : dagT c d i 0 ≠ 3 := by
  rcases h.2.2 with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases e with e | e <;> rw [e] <;> norm_num

lemma atom_ge {t : V} (h : IsAtomTag t) : 2 ≤ t := by
  rcases h with rfl | rfl | rfl | rfl <;> norm_num

lemma atom_lt {t : V} (h : IsAtomTag t) : t < 6 := by
  rcases h with rfl | rfl | rfl | rfl <;> norm_num

lemma not_atom_range {t : V} (h : ¬IsAtomTag t) : t < 2 ∨ 6 ≤ t := by
  by_cases h2 : t < 2
  · exact Or.inl h2
  by_cases h6 : 6 ≤ t
  · exact Or.inr h6
  exfalso
  obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat (not_le.mp h6)
  have m2 : 2 ≤ m := by exact_mod_cast not_lt.mp h2
  have m6 : m < 6 := by exact_mod_cast not_le.mp h6
  rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl | rfl
  · exact h (Or.inl (by norm_num))
  · exact h (Or.inr (Or.inl (by norm_num)))
  · exact h (Or.inr (Or.inr (Or.inl (by norm_num))))
  · exact h (Or.inr (Or.inr (Or.inr (by norm_num))))

/-! ### The packed bands -/

/-- The array `(c, d)` carries the term, formula and rewrite bands built from the bank `(cN, dN)`
of `N` records and the skeleton `(c₀, d₀)` with `nT₀` term, `nF` formula and `nR₀` rewrite
records; `tops` lists the top records of the numerals and `t0` is the instantiation term. -/
structure AEPack (cN dN c₀ d₀ c d N nT₀ nF nR₀ t0 : V) (tops : List V) : Prop where
  bank : NumBaseV cN dN N
  hT : ∀ i < N + nT₀, ∀ k < 5, dagT c d i k = allT cN dN c₀ d₀ N tops i k
  hF : ∀ i < nF, ∀ k < 7,
    dagF c d (dagOffF (N + nT₀)) i k = allF c₀ d₀ (dagOffF nT₀) N i k
  hR : ∀ e < N * (nF + 1) + nR₀, ∀ k < 8, dagR c d (dagOffR (N + nT₀) nF) e k =
    allR cN dN c₀ d₀ (dagOffF nT₀) (dagOffR nT₀ nF) N (N * (nF + 1)) t0 tops e k
  skT : ∀ j < nT₀, TermRecOkV c₀ d₀ j
  skF : ∀ i < nF, FormStructOkV c₀ d₀ nT₀ nF (dagOffF nT₀) i ∧ FormNegOkV c₀ d₀ nF (dagOffF nT₀) i
  skR : ∀ e < nR₀, RwRecOkV c₀ d₀ nT₀ nF (dagOffF nT₀) (dagOffR nT₀ nF) e
  top : ∀ j < nT₀, dagT c₀ d₀ j 0 = 3 → listFn tops 0 (dagT c₀ d₀ j 1) < N
  t0_lt : t0 < nT₀
  t0_bv : dagT c₀ d₀ t0 3 = 0

namespace AEPack

variable {cN dN c₀ d₀ c d N nT₀ nF nR₀ t0 : V} {tops : List V}
  (h : AEPack cN dN c₀ d₀ c d N nT₀ nF nR₀ t0 tops)

include h

lemma N_pos : 0 < N := lt_of_lt_of_le (by norm_num) h.bank.1

lemma bankT {i : V} (hi : i < N) : ∀ k < 5, dagT c d i k = dagT cN dN i k := fun k hk => by
  rw [h.hT i (lt_of_lt_of_le hi le_self_add) k hk, allT_bank hi k hk]

lemma numBase : NumBaseV c d N := by
  obtain ⟨h3, a, b, c2, d2, e2, hall⟩ := h.bank
  have l0 : (0 : V) < N := lt_of_lt_of_le (by norm_num) h3
  have l1 : (1 : V) < N := lt_of_lt_of_le (by norm_num) h3
  have l2 : (2 : V) < N := lt_of_lt_of_le (by norm_num) h3
  exact ⟨h3, by rw [h.bankT l0 0 (by norm_num)]; exact a,
    by rw [h.bankT l1 0 (by norm_num)]; exact b, by rw [h.bankT l2 0 (by norm_num)]; exact c2,
    by rw [h.bankT l2 1 (by norm_num)]; exact d2, by rw [h.bankT l2 2 (by norm_num)]; exact e2,
    fun i hi => (hall i hi).congr (h.bankT hi)⟩

/-- The three kinds of skeleton term record. -/
lemma skel {j : V} (hj : j < nT₀) :
    (dagT c₀ d₀ j 0 < 3 ∧ ∀ k < 5, dagT c d (N + j) k = dagT c₀ d₀ j k) ∨
    (dagT c₀ d₀ j 0 = 3 ∧ listFn tops 0 (dagT c₀ d₀ j 1) < N ∧
      ∀ k < 5, dagT c d (N + j) k = dagT cN dN (listFn tops 0 (dagT c₀ d₀ j 1)) k) ∨
    ((dagT c₀ d₀ j 0 = 4 ∨ dagT c₀ d₀ j 0 = 5) ∧ dagT c d (N + j) 0 = dagT c₀ d₀ j 0 ∧
      dagT c d (N + j) 1 = N + dagT c₀ d₀ j 1 ∧ dagT c d (N + j) 2 = N + dagT c₀ d₀ j 2 ∧
      dagT c d (N + j) 3 = dagT c₀ d₀ j 3 ∧ dagT c d (N + j) 4 = dagT c₀ d₀ j 4) := by
  have hi : N + j < N + nT₀ := add_lt_add_right hj N
  have hsk := h.skT j hj
  simp only [TermRecOkV] at hsk
  rcases hsk with ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩
  · have l3 : dagT c₀ d₀ j 0 < 3 := by rcases ht with e | e <;> rw [e] <;> norm_num
    exact Or.inl ⟨l3, fun k hk => by rw [h.hT _ hi k hk, allT_low l3 k hk]⟩
  · have l3 : dagT c₀ d₀ j 0 < 3 := by rw [ht]; norm_num
    exact Or.inl ⟨l3, fun k hk => by rw [h.hT _ hi k hk, allT_low l3 k hk]⟩
  · exact Or.inr (Or.inl ⟨ht, h.top j hj ht,
      fun k hk => by rw [h.hT _ hi k hk, allT_leaf ht k hk]⟩)
  · have h4 : 4 ≤ dagT c₀ d₀ j 0 := by
      rcases ht with e | e <;> rw [e]
      norm_num
    obtain ⟨b0, b1, b2, b3, b4⟩ := allT_bin (cN := cN) (dN := dN) (N := N) (tops := tops) h4
    exact Or.inr (Or.inr ⟨ht, by rw [h.hT _ hi 0 (by norm_num), b0],
      by rw [h.hT _ hi 1 (by norm_num), b1], by rw [h.hT _ hi 2 (by norm_num), b2],
      by rw [h.hT _ hi 3 (by norm_num), b3], by rw [h.hT _ hi 4 (by norm_num), b4]⟩)

lemma termShift : TermShift c₀ d₀ c d N nT₀ (N + nT₀) where
  nT_eq := rfl
  minBv := fun j hj => by
    rcases h.skel hj with ⟨-, hk⟩ | ⟨ht, htp, hk⟩ | ⟨-, -, -, -, e3, -⟩
    · exact hk 3 (by norm_num)
    · rw [hk 3 (by norm_num), h.bank.minBv htp, (leaf_fields (h.skT j hj) ht).1]
    · exact e3
  pos := fun j hj => by
    rcases h.skel hj with ⟨-, hk⟩ | ⟨ht, htp, hk⟩ | ⟨-, -, -, -, -, e4⟩
    · exact hk 4 (by norm_num)
    · rw [hk 4 (by norm_num), h.bank.pos htp, (leaf_fields (h.skT j hj) ht).2]
    · exact e4
  bvar_iff := fun j hj => by
    rcases h.skel hj with ⟨-, hk⟩ | ⟨ht, htp, hk⟩ | ⟨-, e0, -⟩
    · rw [hk 0 (by norm_num)]
    · rw [hk 0 (by norm_num), ht]
      exact ⟨fun e => absurd e (numTag_ne_two (h.bank.2.2.2.2.2.2 _ htp)),
        fun e => by norm_num at e⟩
    · rw [e0]
  bvar_idx := fun j hj ht2 => by
    rcases h.skel hj with ⟨-, hk⟩ | ⟨ht, -⟩ | ⟨ht, -⟩
    · exact hk 1 (by norm_num)
    · rw [ht2] at ht; norm_num at ht
    · rcases ht with e | e <;> (rw [ht2] at e; norm_num at e)

/-- Every term record is valid. -/
theorem termOk {i : V} (hi : i < N + nT₀) : TermRecOkV c d i := by
  rcases lt_or_ge i N with hlt | hge
  · exact h.numBase.termRecOk hlt
  · obtain ⟨j, rfl⟩ := le_iff_exists_add.mp hge
    have hj : j < nT₀ := lt_of_add_lt_add_left hi
    rcases h.skel hj with ⟨ht, hk⟩ | ⟨-, htp, hk⟩ | ⟨ht, e0, e1, e2, -, -⟩
    · exact TermRecOkV_shift h.termShift hj (hk 0 (by norm_num))
        (fun h45 => by rcases h45 with e | e <;> (rw [e] at ht; norm_num at ht))
        (fun _ => ⟨hk 1 (by norm_num), hk 2 (by norm_num)⟩) (h.skT j hj)
    · obtain ⟨m3, m4, hc⟩ := h.bank.2.2.2.2.2.2 _ htp
      simp only [TermRecOkV]
      rw [hk 0 (by norm_num), hk 1 (by norm_num), hk 2 (by norm_num), hk 3 (by norm_num),
        hk 4 (by norm_num)]
      rcases hc with ⟨t, a1, a2⟩ | ⟨t, a1, a2⟩
      · exact Or.inl ⟨t, a1, a2, m3, m4⟩
      · have l1 := lt_trans a1 htp
        have l2 := lt_trans a2 htp
        refine Or.inr (Or.inr (Or.inr ⟨t, lt_of_lt_of_le l1 le_self_add,
          lt_of_lt_of_le l2 le_self_add, ?_, ?_⟩))
        · rw [h.numBase.minBv l1, h.numBase.minBv l2, m3]; exact Or.inl ⟨le_refl _, rfl⟩
        · rw [h.numBase.pos l1, h.numBase.pos l2, m4]; exact Or.inl ⟨le_refl _, rfl⟩
    · exact TermRecOkV_shift h.termShift hj e0 (fun _ => ⟨e1, e2⟩) (fun hn => absurd ht hn)
        (h.skT j hj)

lemma formShift : FormShift c₀ d₀ (dagOffF nT₀) c d (dagOffF (N + nT₀)) N nF where
  tag := fun i hi => by rw [h.hF i hi 0 (by norm_num)]; exact (allF_fix i).1
  bv := fun i hi => by rw [h.hF i hi 3 (by norm_num)]; exact (allF_fix i).2.1
  neg := fun i hi => by rw [h.hF i hi 4 (by norm_num)]; exact (allF_fix i).2.2.1
  sr := fun i hi => by rw [h.hF i hi 5 (by norm_num)]; exact (allF_fix i).2.2.2.1
  pr := fun i hi => by rw [h.hF i hi 6 (by norm_num)]; exact (allF_fix i).2.2.2.2
  atom_a1 := fun i hi hat => by
    rw [h.hF i hi 1 (by norm_num)]; exact (allF_atom (atom_ge hat) (atom_lt hat)).1
  atom_a2 := fun i hi hat => by
    rw [h.hF i hi 2 (by norm_num)]; exact (allF_atom (atom_ge hat) (atom_lt hat)).2
  other_a1 := fun i hi hna => by
    rw [h.hF i hi 1 (by norm_num)]; exact (allF_other (not_atom_range hna)).1
  other_a2 := fun i hi hna => by
    rw [h.hF i hi 2 (by norm_num)]; exact (allF_other (not_atom_range hna)).2

/-- Every formula record is valid. -/
theorem formOk {i : V} (hi : i < nF) :
    FormStructOkV c d (N + nT₀) nF (dagOffF (N + nT₀)) i ∧
    FormNegOkV c d nF (dagOffF (N + nT₀)) i :=
  ⟨FormStructOkV_shift h.termShift h.formShift hi (h.skF i hi).1,
    FormNegOkV_shift h.formShift hi (h.skF i hi).2⟩

/-! ### Rewrite records -/

/-- A term rewrite record whose source and destination are copies of the bank record `tp` and
whose children are the identity records of the arguments of `tp` is valid. -/
lemma rw_numCopy {E dp s s' tp : V}
    (f0 : dagR c d (dagOffR (N + nT₀) nF) E 0 = 0) (f1 : dagR c d (dagOffR (N + nT₀) nF) E 1 = 0)
    (f2 : dagR c d (dagOffR (N + nT₀) nF) E 2 = N + t0)
    (f3 : dagR c d (dagOffR (N + nT₀) nF) E 3 = dp) (f4 : dagR c d (dagOffR (N + nT₀) nF) E 4 = s)
    (f5 : dagR c d (dagOffR (N + nT₀) nF) E 5 = s')
    (f6 : dagR c d (dagOffR (N + nT₀) nF) E 6 = numC cN dN N dp tp 1)
    (f7 : dagR c d (dagOffR (N + nT₀) nF) E 7 = numC cN dN N dp tp 2)
    (hdp : dp ≤ nF) (hs : s < N + nT₀) (hs' : s' < N + nT₀) (htp : tp < N)
    (hsk : ∀ k < 3, dagT c d s k = dagT cN dN tp k)
    (hsk' : ∀ k < 3, dagT c d s' k = dagT cN dN tp k)
    (hE : ∀ a < tp, N * dp + a < E) :
    RwRecOkV c d (N + nT₀) nF (dagOffF (N + nT₀)) (dagOffR (N + nT₀) nF) E := by
  obtain ⟨-, -, hc⟩ := h.bank.2.2.2.2.2.2 tp htp
  have ht0 : N + t0 < N + nT₀ := add_lt_add_right h.t0_lt N
  have hm : dagT c d (N + t0) 3 = 0 := by rw [h.termShift.minBv t0 h.t0_lt]; exact h.t0_bv
  have child : ∀ a < tp, RwChildMatchV c d (dagOffR (N + nT₀) nF) 0 0 (N + t0) dp a a
      (N * dp + a) := fun a ha => by
    have haN := lt_trans ha htp
    have hlt : N * dp + a < N * (nF + 1) := mul_add_lt_mul' (le_iff_lt_succ.mp hdp) haN
    have r := h.hR _ (lt_of_lt_of_le hlt le_self_add)
    obtain ⟨b0, b1, b2, b3, b4, b5, -, -⟩ := allR_front (cN := cN) (dN := dN) (c₀ := c₀)
      (d₀ := d₀) (offF₀ := dagOffF nT₀) (offR₀ := dagOffR nT₀ nF) (t0 := t0) (tops := tops) hlt
    unfold RwChildMatchV
    exact ⟨by rw [r 0 (by norm_num), b0], by rw [r 1 (by norm_num), b1],
      by rw [r 2 (by norm_num), b2], by rw [r 3 (by norm_num), b3, div_mul_add' dp N haN],
      by rw [r 4 (by norm_num), b4, mul_comm N dp, mod_mul_add_of_lt dp N haN],
      by rw [r 5 (by norm_num), b5, mul_comm N dp, mod_mul_add_of_lt dp N haN]⟩
  simp only [RwRecOkV]
  rw [f0, f1, f2, f3, f4, f5, f6, f7, hsk 0 (by norm_num), hsk 1 (by norm_num),
    hsk 2 (by norm_num), hsk' 0 (by norm_num), hsk' 1 (by norm_num), hsk' 2 (by norm_num)]
  refine ⟨by norm_num, hdp, Or.inl ⟨rfl, ht0, hm⟩, Or.inl ⟨rfl, hs, hs', ?_⟩⟩
  rcases hc with ⟨t, -, -⟩ | ⟨t, a1, a2⟩
  · have l4 : dagT cN dN tp 0 < 4 := by rcases t with e | e <;> rw [e] <;> norm_num
    exact Or.inl ⟨t, by rw [numC, ite_eq_left l4], by rw [numC, ite_eq_left l4], rfl⟩
  · have n4 : ¬ dagT cN dN tp 0 < 4 := by rcases t with e | e <;> rw [e] <;> norm_num
    exact Or.inr (Or.inr (Or.inr ⟨t, rfl, by rw [numC, ite_eq_right n4]; exact hE _ a1,
      by rw [numC, ite_eq_right n4]; exact hE _ a2,
      by rw [numC, ite_eq_right n4]; exact child _ a1,
      by rw [numC, ite_eq_right n4]; exact child _ a2⟩))

lemma rwFront {e : V} (he : e < N * (nF + 1)) :
    RwRecOkV c d (N + nT₀) nF (dagOffF (N + nT₀)) (dagOffR (N + nT₀) nF) e := by
  have r := h.hR e (lt_of_lt_of_le he le_self_add)
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := allR_front (cN := cN) (dN := dN) (c₀ := c₀)
    (d₀ := d₀) (offF₀ := dagOffF nT₀) (offR₀ := dagOffR nT₀ nF) (t0 := t0) (tops := tops) he
  have hm : e % N < N := mod_lt e h.N_pos
  have hd : e / N ≤ nF := le_iff_lt_succ.mpr (div_lt_of_lt_mul (by rw [mul_comm]; exact he))
  have hmT : e % N < N + nT₀ := lt_of_lt_of_le hm le_self_add
  exact h.rw_numCopy (by rw [r 0 (by norm_num), b0]) (by rw [r 1 (by norm_num), b1])
    (by rw [r 2 (by norm_num), b2]) (by rw [r 3 (by norm_num), b3])
    (by rw [r 4 (by norm_num), b4]) (by rw [r 5 (by norm_num), b5])
    (by rw [r 6 (by norm_num), b6]) (by rw [r 7 (by norm_num), b7]) hd hmT hmT hm
    (fun k hk => h.bankT hm k (lt_trans hk (by norm_num)))
    (fun k hk => h.bankT hm k (lt_trans hk (by norm_num)))
    (fun a ha => lt_of_lt_of_eq (add_lt_add_right ha _) (div_add_mod e N))

lemma rwDummy {x : V} (hx : x < nR₀)
    (hne : dagR c₀ d₀ (dagOffR nT₀ nF) x 1 ≠ 0 ∨ dagR c₀ d₀ (dagOffR nT₀ nF) x 2 ≠ t0) :
    RwRecOkV c d (N + nT₀) nF (dagOffF (N + nT₀)) (dagOffR (N + nT₀) nF) (N * (nF + 1) + x) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := allR_dummy (cN := cN) (dN := dN)
    (offF₀ := dagOffF nT₀) (N := N) (Rf := N * (nF + 1)) (tops := tops) hne
  have r := h.hR _ (add_lt_add_right hx (N * (nF + 1)))
  have l4 : dagT cN dN 0 0 < 4 := by rw [h.bank.2.1]; norm_num
  have hz : (0 : V) < N + nT₀ := lt_of_lt_of_le h.N_pos le_self_add
  exact h.rw_numCopy (tp := 0) (dp := 0) (by rw [r 0 (by norm_num), b0])
    (by rw [r 1 (by norm_num), b1]) (by rw [r 2 (by norm_num), b2])
    (by rw [r 3 (by norm_num), b3]) (by rw [r 4 (by norm_num), b4])
    (by rw [r 5 (by norm_num), b5]) (by rw [r 6 (by norm_num), b6, numC, ite_eq_left l4])
    (by rw [r 7 (by norm_num), b7, numC, ite_eq_left l4]) (by simp) hz hz h.N_pos
    (fun k hk => h.bankT h.N_pos k (lt_trans hk (by norm_num)))
    (fun k hk => h.bankT h.N_pos k (lt_trans hk (by norm_num)))
    (fun a ha => absurd ha (by simp))

lemma shiftAt {x : V} (hx : x < nR₀) (h1 : dagR c₀ d₀ (dagOffR nT₀ nF) x 1 = 0)
    (h2 : dagR c₀ d₀ (dagOffR nT₀ nF) x 2 = t0) :
    RwShiftAt c₀ d₀ (dagOffF nT₀) (dagOffR nT₀ nF) c d (dagOffR (N + nT₀) nF) N
      (N * (nF + 1)) x := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := allR_kept (cN := cN) (dN := dN)
    (offF₀ := dagOffF nT₀) (N := N) (Rf := N * (nF + 1)) (tops := tops) h1 h2
  have r := h.hR _ (add_lt_add_right hx (N * (nF + 1)))
  refine ⟨by rw [r 0 (by norm_num), a0], by rw [r 1 (by norm_num), a1, h1],
    by rw [r 2 (by norm_num), a2, h2], by rw [r 3 (by norm_num), a3], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hif
    have i1 : dagR c₀ d₀ (dagOffR nT₀ nF) x 0 < 1 := by rw [hif]; norm_num
    exact ⟨by rw [r 4 (by norm_num), a4, keptSD, ite_eq_left i1],
      by rw [r 5 (by norm_num), a5, keptSD, ite_eq_left i1]⟩
  · intro hif
    have i1 : ¬ dagR c₀ d₀ (dagOffR nT₀ nF) x 0 < 1 := by rw [hif]; exact _root_.lt_irrefl _
    exact ⟨by rw [r 4 (by norm_num), a4, keptSD, ite_eq_right i1],
      by rw [r 5 (by norm_num), a5, keptSD, ite_eq_right i1]⟩
  · intro hif ht
    have i1 : dagR c₀ d₀ (dagOffR nT₀ nF) x 0 < 1 := by rw [hif]; norm_num
    have n3 : ¬ dagT c₀ d₀ (dagR c₀ d₀ (dagOffR nT₀ nF) x 4) 0 < 3 := by
      rcases ht with e | e <;> rw [e] <;> norm_num
    have n4 : ¬ dagT c₀ d₀ (dagR c₀ d₀ (dagOffR nT₀ nF) x 4) 0 < 4 := by
      rcases ht with e | e <;> rw [e] <;> norm_num
    exact ⟨by rw [r 6 (by norm_num), a6, keptC, ite_eq_left i1, ite_eq_right n3, ite_eq_right n4],
      by rw [r 7 (by norm_num), a7, keptC, ite_eq_left i1, ite_eq_right n3, ite_eq_right n4]⟩
  · intro hif ht
    have i1 : dagR c₀ d₀ (dagOffR nT₀ nF) x 0 < 1 := by rw [hif]; norm_num
    have l3 : dagT c₀ d₀ (dagR c₀ d₀ (dagOffR nT₀ nF) x 4) 0 < 3 := by
      rcases ht with e | e | e <;> rw [e] <;> norm_num
    exact ⟨by rw [r 6 (by norm_num), a6, keptC, ite_eq_left i1, ite_eq_left l3],
      by rw [r 7 (by norm_num), a7, keptC, ite_eq_left i1, ite_eq_left l3]⟩
  · intro hif ht
    have i1 : ¬ dagR c₀ d₀ (dagOffR nT₀ nF) x 0 < 1 := by rw [hif]; exact _root_.lt_irrefl _
    have l2 : dagF c₀ d₀ (dagOffF nT₀) (dagR c₀ d₀ (dagOffR nT₀ nF) x 4) 0 < 2 := by
      rcases ht with e | e <;> rw [e] <;> norm_num
    exact ⟨by rw [r 6 (by norm_num), a6, keptC, ite_eq_right i1, ite_eq_left l2],
      by rw [r 7 (by norm_num), a7, keptC, ite_eq_right i1, ite_eq_left l2]⟩
  · intro hif ht
    have i1 : ¬ dagR c₀ d₀ (dagOffR nT₀ nF) x 0 < 1 := by rw [hif]; exact _root_.lt_irrefl _
    have n2 : ¬ dagF c₀ d₀ (dagOffF nT₀) (dagR c₀ d₀ (dagOffR nT₀ nF) x 4) 0 < 2 := by
      rcases ht with e | e | e | e | e | e <;> rw [e] <;> norm_num
    have l8 : dagF c₀ d₀ (dagOffF nT₀) (dagR c₀ d₀ (dagOffR nT₀ nF) x 4) 0 < 8 := by
      rcases ht with e | e | e | e | e | e <;> rw [e] <;> norm_num
    have l10 : dagF c₀ d₀ (dagOffF nT₀) (dagR c₀ d₀ (dagOffR nT₀ nF) x 4) 0 < 10 :=
      lt_trans l8 (by norm_num)
    exact ⟨by rw [r 6 (by norm_num), a6, keptC, ite_eq_right i1, ite_eq_right n2, ite_eq_left l10],
      by rw [r 7 (by norm_num), a7, keptC, ite_eq_right i1, ite_eq_right n2, ite_eq_left l8]⟩
  · intro hif ht
    have i1 : ¬ dagR c₀ d₀ (dagOffR nT₀ nF) x 0 < 1 := by rw [hif]; exact _root_.lt_irrefl _
    have n2 : ¬ dagF c₀ d₀ (dagOffF nT₀) (dagR c₀ d₀ (dagOffR nT₀ nF) x 4) 0 < 2 := by
      rcases ht with e | e <;> rw [e] <;> norm_num
    have n8 : ¬ dagF c₀ d₀ (dagOffF nT₀) (dagR c₀ d₀ (dagOffR nT₀ nF) x 4) 0 < 8 := by
      rcases ht with e | e <;> rw [e] <;> norm_num
    have l10 : dagF c₀ d₀ (dagOffF nT₀) (dagR c₀ d₀ (dagOffR nT₀ nF) x 4) 0 < 10 := by
      rcases ht with e | e <;> rw [e] <;> norm_num
    exact ⟨by rw [r 6 (by norm_num), a6, keptC, ite_eq_right i1, ite_eq_right n2, ite_eq_left l10],
      by rw [r 7 (by norm_num), a7, keptC, ite_eq_right i1, ite_eq_right n2, ite_eq_right n8]⟩

lemma rwLeaf {x : V} (hx : x < nR₀) (h1 : dagR c₀ d₀ (dagOffR nT₀ nF) x 1 = 0)
    (h2 : dagR c₀ d₀ (dagOffR nT₀ nF) x 2 = t0) (hif : dagR c₀ d₀ (dagOffR nT₀ nF) x 0 = 0)
    (ht3 : dagT c₀ d₀ (dagR c₀ d₀ (dagOffR nT₀ nF) x 4) 0 = 3) :
    RwRecOkV c d (N + nT₀) nF (dagOffF (N + nT₀)) (dagOffR (N + nT₀) nF) (N * (nF + 1) + x) := by
  have hok := h.skR x hx
  simp only [RwRecOkV] at hok
  obtain ⟨-, hd, -, hc⟩ := hok
  rcases hc with ⟨-, hs, hdst, hcase⟩ | ⟨hif', -⟩
  swap
  · rw [hif] at hif'; norm_num at hif'
  have hd3 : dagT c₀ d₀ (dagR c₀ d₀ (dagOffR nT₀ nF) x 5) 0 = 3 ∧
      dagT c₀ d₀ (dagR c₀ d₀ (dagOffR nT₀ nF) x 5) 1 =
        dagT c₀ d₀ (dagR c₀ d₀ (dagOffR nT₀ nF) x 4) 1 := by
    rcases hcase with ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨-, -, -, hk⟩ | ⟨ht, -⟩
    · rcases ht with e | e <;> (rw [ht3] at e; norm_num at e)
    · rw [ht3] at ht; norm_num at ht
    · rcases hk with ⟨k2, -⟩ | ⟨-, a, b⟩
      · rw [h1] at k2; norm_num at k2
      · exact ⟨a, b⟩
    · rcases ht with e | e <;> (rw [ht3] at e; norm_num at e)
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := allR_kept (cN := cN) (dN := dN)
    (offF₀ := dagOffF nT₀) (N := N) (Rf := N * (nF + 1)) (tops := tops) h1 h2
  have r := h.hR _ (add_lt_add_right hx (N * (nF + 1)))
  have i1 : dagR c₀ d₀ (dagOffR nT₀ nF) x 0 < 1 := by rw [hif]; norm_num
  have n3 : ¬ dagT c₀ d₀ (dagR c₀ d₀ (dagOffR nT₀ nF) x 4) 0 < 3 := by
    rw [ht3]; exact _root_.lt_irrefl _
  have l4 : dagT c₀ d₀ (dagR c₀ d₀ (dagOffR nT₀ nF) x 4) 0 < 4 := by rw [ht3]; norm_num
  rcases h.skel hs with ⟨lt3, -⟩ | ⟨-, htp, hk⟩ | ⟨h45, -⟩
  · exact absurd lt3 n3
  swap
  · rcases h45 with e | e <;> (rw [ht3] at e; norm_num at e)
  rcases h.skel hdst with ⟨lt3, -⟩ | ⟨-, -, hk'⟩ | ⟨h45, -⟩
  · rw [hd3.1] at lt3; exact absurd lt3 (_root_.lt_irrefl _)
  swap
  · rcases h45 with e | e <;> (rw [hd3.1] at e; norm_num at e)
  exact h.rw_numCopy (by rw [r 0 (by norm_num), a0, hif]) (by rw [r 1 (by norm_num), a1])
    (by rw [r 2 (by norm_num), a2]) (by rw [r 3 (by norm_num), a3])
    (by rw [r 4 (by norm_num), a4, keptSD, ite_eq_left i1])
    (by rw [r 5 (by norm_num), a5, keptSD, ite_eq_left i1])
    (by rw [r 6 (by norm_num), a6, keptC, ite_eq_left i1, ite_eq_right n3, ite_eq_left l4])
    (by rw [r 7 (by norm_num), a7, keptC, ite_eq_left i1, ite_eq_right n3, ite_eq_left l4])
    hd (add_lt_add_right hs N) (add_lt_add_right hdst N) htp
    (fun k hk3 => hk k (lt_trans hk3 (by norm_num)))
    (fun k hk3 => by rw [hk' k (lt_trans hk3 (by norm_num)), hd3.2])
    (fun a ha => lt_of_lt_of_le
      (mul_add_lt_mul' (le_iff_lt_succ.mp hd) (lt_trans ha htp)) le_self_add)

lemma rwKept {x : V} (hx : x < nR₀) (h1 : dagR c₀ d₀ (dagOffR nT₀ nF) x 1 = 0)
    (h2 : dagR c₀ d₀ (dagOffR nT₀ nF) x 2 = t0) :
    RwRecOkV c d (N + nT₀) nF (dagOffF (N + nT₀)) (dagOffR (N + nT₀) nF) (N * (nF + 1) + x) := by
  refine RwRecOkV_shift h.termShift h.formShift ?_ ?_ (fun y hy k1 k2 => h.shiftAt hy k1 k2)
    hx h1 h2 (fun hif ht3 => h.rwLeaf hx h1 h2 hif ht3) (h.skR x hx)
  · intro j hj hne
    rcases h.skel hj with ⟨-, hk⟩ | ⟨ht, -⟩ | ⟨-, e0, -⟩
    · exact hk 0 (by norm_num)
    · exact absurd ht hne
    · exact e0
  · intro j hj h45
    rcases h.skel hj with ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨-, -, e1, e2, -⟩
    · rcases h45 with e | e <;> (rw [e] at ht; norm_num at ht)
    · rcases h45 with e | e <;> (rw [ht] at e; norm_num at e)
    · exact ⟨e1, e2⟩

/-- Every rewrite record is valid. -/
theorem rwOk {e : V} (he : e < N * (nF + 1) + nR₀) :
    RwRecOkV c d (N + nT₀) nF (dagOffF (N + nT₀)) (dagOffR (N + nT₀) nF) e := by
  rcases lt_or_ge e (N * (nF + 1)) with hlt | hge
  · exact h.rwFront hlt
  · obtain ⟨x, rfl⟩ := le_iff_exists_add.mp hge
    have hx : x < nR₀ := lt_of_add_lt_add_left he
    by_cases hk : dagR c₀ d₀ (dagOffR nT₀ nF) x 1 = 0 ∧ dagR c₀ d₀ (dagOffR nT₀ nF) x 2 = t0
    · exact h.rwKept hx hk.1 hk.2
    · exact h.rwDummy hx (not_and_or.mp hk)

end AEPack

end SOA.Logic.ArithPA
