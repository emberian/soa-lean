import SOA.Logic.ArithPA.PolySigma1.Assemble
import SOA.Logic.ArithPA.PolySigma1.ParseOk
import SOA.Logic.ArithPA.PolySigma1.ConclBlock
import SOA.Logic.ArithPA.PolySigma1.Lift

set_option autoImplicit false

/-!
# Universal instantiation at numerals

`boxCoreV_allElim_bnum`: in every model of `𝗜𝚺₁`, the instance `∀¹ θ 🡒 θ` at binary numerals has a
rank-bounded proof whose length is linear in the lengths of the numbers.

The proof packs the bands of `PolySigma1.Bands` for the skeleton of `PolySigma1.Skeleton`; the
term, formula and rewrite records are valid by `PolySigma1.Assemble`, the parse band is the block of
`PolySigma1.ConclBlock`, and the single step is the instantiation rule.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### The tops of the numerals -/

section

variable {n : ℕ} (cb db : Fin n → V)

/-- The top records of the numeral blocks. -/
noncomputable def topList : List V := List.ofFn (fun i => blkF (cb i) (db i) 0 2)

lemma topList_get (p : ℕ) (hp : p < n) :
    listFn (topList cb db) 0 (p : V) = blkF (cb ⟨p, hp⟩) (db ⟨p, hp⟩) 0 2 := by
  have := listFn_get (topList cb db) 0 p (blkF (cb ⟨p, hp⟩) (db ⟨p, hp⟩) 0 2)
    (by simp [topList, hp])
  rwa [zero_add] at this

lemma topList_ge (p : ℕ) (hp : ¬ p < n) : listFn (topList cb db) 0 (p : V) = 0 :=
  listFn_ge _ _ _ (by
    rw [zero_add, topList, List.length_ofFn]; exact_mod_cast not_lt.mp hp)

variable {cb db}

lemma topList_lt {es : Fin n → V} {cN dN N : V} {ch dh : Fin n → V} (hbank : NumBaseV cN dN N)
    (hnb : ∀ i, NumBlockV cN dN N (cb i) (db i) (ch i) (dh i) (bnumLenV (es i))
      (bnumCodeV (es i))) (p : ℕ) : listFn (topList cb db) 0 (p : V) < N := by
  by_cases hp : p < n
  · rw [topList_get cb db p hp]
    exact ((hnb ⟨p, hp⟩).2.2.2.2 0 (hnb ⟨p, hp⟩).1).1.2.2.1
  · rw [topList_ge cb db p hp]
    exact lt_of_lt_of_le (by norm_num) hbank.1

/-- The bands hold the records of the builder, with a numeral block at every free variable. -/
theorem skelCtx_of_lift {B : DAGBuilder} {es : Fin n → V} {cN dN c₀ d₀ offF₀ N : V}
    {ch dh : Fin n → V}
    (hlT : ∀ j (hj : j < B.terms.length),
      dagT c₀ d₀ ((j : ℕ) : V) 0 = ((B.terms[j].tag : ℕ) : V) ∧
      dagT c₀ d₀ ((j : ℕ) : V) 1 = ((B.terms[j].a1 : ℕ) : V) ∧
      dagT c₀ d₀ ((j : ℕ) : V) 2 = ((B.terms[j].a2 : ℕ) : V))
    (hlF : ∀ i (hi : i < B.forms.length),
      dagF c₀ d₀ offF₀ ((i : ℕ) : V) 0 = ((B.forms[i].tag : ℕ) : V) ∧
      dagF c₀ d₀ offF₀ ((i : ℕ) : V) 1 = ((B.forms[i].a1 : ℕ) : V) ∧
      dagF c₀ d₀ offF₀ ((i : ℕ) : V) 2 = ((B.forms[i].a2 : ℕ) : V))
    (hbank : NumBaseV cN dN N)
    (hnb : ∀ i, NumBlockV cN dN N (cb i) (db i) (ch i) (dh i) (bnumLenV (es i))
      (bnumCodeV (es i))) :
    SkelCtx B es (allT cN dN c₀ d₀ N (topList cb db)) (allF c₀ d₀ offF₀ N)
      (N + ((B.terms.length : ℕ) : V)) ((B.forms.length : ℕ) : V) N where
  nT_le := le_refl _
  nF_le := le_refl _
  tT := fun j hj hne => by
    obtain ⟨e0, -, -⟩ := hlT j hj
    rcases Nat.lt_or_ge B.terms[j].tag 3 with h3 | h3
    · have l3 : dagT c₀ d₀ ((j : ℕ) : V) 0 < 3 := by rw [e0]; exact_mod_cast h3
      rw [allT_low l3 0 (by norm_num), e0]
    · have h4 : 4 ≤ dagT c₀ d₀ ((j : ℕ) : V) 0 := by
        rw [e0]; exact_mod_cast (by omega : 4 ≤ B.terms[j].tag)
      rw [(allT_bin h4).1, e0]
  tBv := fun j hj ht => by
    obtain ⟨e0, e1, -⟩ := hlT j hj
    have l3 : dagT c₀ d₀ ((j : ℕ) : V) 0 < 3 := by rw [e0, ht]; norm_num
    rw [allT_low l3 1 (by norm_num), e1]
  tBin := fun j hj ht => by
    obtain ⟨e0, e1, e2⟩ := hlT j hj
    have h4 : 4 ≤ dagT c₀ d₀ ((j : ℕ) : V) 0 := by
      rw [e0]; exact_mod_cast (by omega : 4 ≤ B.terms[j].tag)
    obtain ⟨-, b1, b2, -, -⟩ := allT_bin (cN := cN) (dN := dN) (N := N) (tops := topList cb db) h4
    exact ⟨by rw [b1, e1], by rw [b2, e2]⟩
  leaf := fun j hj ht => by
    obtain ⟨e0, e1, -⟩ := hlT j hj
    have t3 : dagT c₀ d₀ ((j : ℕ) : V) 0 = 3 := by rw [e0, ht]; norm_num
    have hjV : ((j : ℕ) : V) < ((B.terms.length : ℕ) : V) := by exact_mod_cast hj
    have hnode : N + ((j : ℕ) : V) < N + ((B.terms.length : ℕ) : V) := add_lt_add_right hjV N
    have hleaf : ∀ k < 5, allT cN dN c₀ d₀ N (topList cb db) (N + ((j : ℕ) : V)) k =
        dagT cN dN (listFn (topList cb db) 0 ((B.terms[j].a1 : ℕ) : V)) k := fun k hk => by
      rw [allT_leaf t3 k hk, e1]
    by_cases hp : B.terms[j].a1 < n
    · have hch : (if hp' : B.terms[j].a1 < n then [SubstChunk.param ⟨B.terms[j].a1, hp'⟩]
          else [SubstChunk.const TOK_ZERO]) = [SubstChunk.param ⟨B.terms[j].a1, hp⟩] := by
        simp [hp]
      rw [hch]
      have hev : evalChunksPairV [SubstChunk.param (⟨B.terms[j].a1, hp⟩ : Fin n)] es =
          (bnumCodeV (es ⟨B.terms[j].a1, hp⟩), bnumLenV (es ⟨B.terms[j].a1, hp⟩)) := by
        simp [evalChunksPairV]
      rw [hev]
      have htop := ((hnb ⟨_, hp⟩).2.2.2.2 0 (hnb ⟨_, hp⟩).1).1.2.2.1
      obtain ⟨cb', db', hb'⟩ := PBlockV.ofNum (tF := allT cN dN c₀ d₀ N (topList cb db))
        (fF := allF c₀ d₀ offF₀ N) (nT := N + ((B.terms.length : ℕ) : V))
        (nF := ((B.forms.length : ℕ) : V)) (p := N + ((j : ℕ) : V)) (hnb ⟨_, hp⟩)
        (fun i hi k hk => allT_bank hi k (lt_trans hk (by norm_num))) le_self_add hnode
        (fun k hk => by
          rw [hleaf k (lt_trans hk (by norm_num)), topList_get cb db _ hp,
            allT_bank htop k (lt_trans hk (by norm_num))])
      exact ⟨cb', db', _, _, hb'⟩
    · have hch : (if hp' : B.terms[j].a1 < n then [SubstChunk.param ⟨B.terms[j].a1, hp'⟩]
          else [SubstChunk.const TOK_ZERO]) = [SubstChunk.const TOK_ZERO] := by
        simp [hp]
      rw [hch, evalChunks_one]
      exact PBlockV.leaf (Or.inl ⟨rfl, hnode, Or.inl ⟨by norm_num [TOK_ZERO], by
        rw [hleaf 0 (by norm_num), topList_ge cb db _ hp]; exact hbank.2.1⟩⟩)
  fT := fun i hi => by rw [(allF_fix _).1, (hlF i hi).1]
  fAtom := fun i hi h2 h5 => by
    obtain ⟨e0, e1, e2⟩ := hlF i hi
    have a := allF_atom (c₀ := c₀) (d₀ := d₀) (offF₀ := offF₀) (N := N) (i := ((i : ℕ) : V))
      (by rw [e0]; exact_mod_cast h2) (by rw [e0]; exact_mod_cast (by omega : B.forms[i].tag < 6))
    exact ⟨by rw [a.1, e1], by rw [a.2, e2]⟩
  fOther := fun i hi h6 => by
    obtain ⟨e0, e1, e2⟩ := hlF i hi
    have a := allF_other (c₀ := c₀) (d₀ := d₀) (offF₀ := offF₀) (N := N) (i := ((i : ℕ) : V))
      (Or.inr (by rw [e0]; exact_mod_cast h6))
    exact ⟨by rw [a.1, e1], by rw [a.2, e2]⟩

end

/-! ### The cost band -/

/-- The cost of a skeleton term record in the instantiation proof: a free-variable leaf has become
a closed term record. -/
def skCost (r : TermRec) : ℕ := if r.tag = 2 then 1 + r.a1 else 1

/-- The cost of the first `j` skeleton term records. -/
def skSum (B : DAGBuilder) (j : ℕ) : ℕ := ((B.terms.map skCost).take j).sum

lemma skSum_succ (B : DAGBuilder) {j : ℕ} (hj : j < B.terms.length) :
    skSum B (j + 1) = skSum B j + skCost B.terms[j] := by
  unfold skSum
  rw [List.sum_take_succ _ _ (by rw [List.length_map]; exact hj), List.getElem_map]

/-- The prefix sums of the skeleton costs. -/
def skSums (B : DAGBuilder) : List V :=
  (List.range (B.terms.length + 1)).map (fun j => ((skSum B j : ℕ) : V))

open Classical in
/-- The cost band: `k` on the bank, then the bank plus the skeleton prefix sums. -/
noncomputable def costFn (N : V) (sums : List V) (k : V) : V :=
  if k < N then k else N + listFn sums 0 (k - N)

lemma costFn_definable (N : V) (sums : List V) : 𝚺ᴬ₁-Function₁ (costFn N sums) := by
  have h := def_comp (listFn_definable sums 0) (def_sub N)
  unfold costFn
  exact definable_ite_lt N def_id (def_addc N h)

lemma costFn_bank {N k : V} {sums : List V} (h : k < N) : costFn N sums k = k := by
  rw [costFn, ite_eq_left h]

lemma costFn_skel (B : DAGBuilder) (N : V) {j : ℕ} (hj : j ≤ B.terms.length) :
    costFn N (skSums B) (N + ((j : ℕ) : V)) = N + ((skSum B j : ℕ) : V) := by
  rw [costFn, ite_eq_right (not_lt.mpr le_self_add), add_tsub_cancel_left]
  have := listFn_get (skSums (V := V) B) 0 j ((skSum B j : ℕ) : V)
    (by simp [skSums, Nat.lt_succ_of_le hj])
  rw [zero_add] at this
  rw [this]

lemma costFn_le (B : DAGBuilder) {N k : V} (hk : k ≤ N) : costFn N (skSums B) k = k := by
  rcases lt_or_eq_of_le hk with h | rfl
  · exact costFn_bank h
  · have := costFn_skel B k (Nat.zero_le _)
    simpa [skSum] using this

/-- The cost band satisfies the cost recurrence. -/
theorem costStep {B : DAGBuilder} {cN dN c₀ d₀ c d N nF nR₀ t0 : V} {tops : List V}
    (hp : AEPack cN dN c₀ d₀ c d N ((B.terms.length : ℕ) : V) nF nR₀ t0 tops)
    (hl : ∀ j (hj : j < B.terms.length),
      dagT c₀ d₀ ((j : ℕ) : V) 0 = ((B.terms[j].tag : ℕ) : V) ∧
      dagT c₀ d₀ ((j : ℕ) : V) 1 = ((B.terms[j].a1 : ℕ) : V))
    (pC : ∀ k ≤ N + ((B.terms.length : ℕ) : V),
      dagC c d (N + ((B.terms.length : ℕ) : V)) k = costFn N (skSums B) k)
    {i : V} (hi : i < N + ((B.terms.length : ℕ) : V)) :
    TermCostStepV c d (N + ((B.terms.length : ℕ) : V)) i := by
  simp only [TermCostStepV]
  rw [pC (i + 1) (lt_iff_succ_le.mp hi), pC i (le_of_lt hi)]
  rcases lt_or_ge i N with hlt | hge
  · have hnum := hp.numBase.2.2.2.2.2.2 i hlt
    exact Or.inr ⟨numTag_ne_two hnum, numTag_ne_three hnum, by
      rw [costFn_le B (lt_iff_succ_le.mp hlt), costFn_le B (le_of_lt hlt)]⟩
  · obtain ⟨j, rfl⟩ := le_iff_exists_add.mp hge
    have hj : j < ((B.terms.length : ℕ) : V) := lt_of_add_lt_add_left hi
    obtain ⟨j', rfl⟩ := eq_nat_of_lt_nat hj
    have hj' : j' < B.terms.length := by exact_mod_cast hj
    obtain ⟨e0, e1⟩ := hl j' hj'
    have es : N + ((j' : ℕ) : V) + 1 = N + ((j' + 1 : ℕ) : V) := by push_cast; ring
    rw [es, costFn_skel B N hj', costFn_skel B N (le_of_lt hj'), skSum_succ B hj']
    rcases hp.skel hj with ⟨l3, hk⟩ | ⟨ht, htp, hk⟩ | ⟨h45, e0', -⟩
    · rw [hk 0 (by norm_num), hk 1 (by norm_num), e0, e1]
      by_cases t2 : B.terms[j'].tag = 2
      · exact Or.inl ⟨Or.inl (by rw [t2]; norm_num), by
          simp only [skCost, t2, ↓reduceIte]; push_cast; ring⟩
      · have t3 : B.terms[j'].tag < 3 := by rw [e0] at l3; exact_mod_cast l3
        exact Or.inr ⟨fun h => t2 (by exact_mod_cast h), fun h => by
          have : B.terms[j'].tag = 3 := by exact_mod_cast h
          omega, by simp only [skCost, t2, ↓reduceIte]; push_cast; ring⟩
    · have hnum := hp.bank.2.2.2.2.2.2 _ htp
      have t3 : B.terms[j'].tag = 3 := by rw [e0] at ht; exact_mod_cast ht
      have t2 : B.terms[j'].tag ≠ 2 := by omega
      rw [hk 0 (by norm_num)]
      exact Or.inr ⟨numTag_ne_two hnum, numTag_ne_three hnum, by
        simp only [skCost, t2, ↓reduceIte]; push_cast; ring⟩
    · rw [e0']
      have t45 : B.terms[j'].tag = 4 ∨ B.terms[j'].tag = 5 := by
        rw [e0] at h45
        rcases h45 with h | h
        · exact Or.inl (by exact_mod_cast h)
        · exact Or.inr (by exact_mod_cast h)
      have t2 : B.terms[j'].tag ≠ 2 := by omega
      exact Or.inr ⟨by rcases h45 with h | h <;> rw [h] <;> norm_num,
        by rcases h45 with h | h <;> rw [h] <;> norm_num, by
        simp only [skCost, t2, ↓reduceIte]; push_cast; ring⟩

/-! ### Parse records, the step and the conclusion -/

theorem parseOk_block {tF fF : V → V → V}
    {c d nT nF nR nS cbP dbP chP dhP cD dD L code node : V}
    (hb : PBlockV tF fF nT nF cbP dbP chP dhP L code node 1)
    (pT : ∀ i < nT, ∀ k < 5, dagT c d i k = tF i k)
    (pF : ∀ i < nF, ∀ k < 7, dagF c d (dagOffF nT) i k = fF i k)
    (pP : ∀ j < L, ∀ k < 4, dagP c d (dagOffP nT nF nR nS) j k = allP cbP dbP j k)
    (pH : ∀ j ≤ L, dagH c d (dagOffH nT nF nR nS L) j = beta chP dhP j)
    (pDH : ∀ j ≤ L, dagDH c d (dagOffD nT nF nR nS L) j = beta cD dD j)
    (pP32 : ∀ k ≤ L, dagP32 c d (dagOffPow nT nF nR nS L) k = Exp.exp (5 * k))
    (hD : ∀ j < L, beta cD dD j = flipTokV (pbF cbP dbP j 0) + 32 * beta cD dD (j + 1))
    {j : V} (hj : j < L) :
    ParseRecOkV c d nT nF L (dagOffF nT) (dagOffP nT nF nR nS) j ∧
    HornerOkV c d (dagOffP nT nF nR nS) (dagOffH nT nF nR nS L) (dagOffD nT nF nR nS L)
      (dagOffPow nT nF nR nS L) j := by
  obtain ⟨-, -, -, -, -, -, hrec⟩ := hb
  have hPj : ∀ j < L, dagP c d (dagOffP nT nF nR nS) j 0 = pbF cbP dbP j 0 ∧
      dagP c d (dagOffP nT nF nR nS) j 1 = j + pbF cbP dbP j 1 ∧
      dagP c d (dagOffP nT nF nR nS) j 2 = pbF cbP dbP j 2 ∧
      dagP c d (dagOffP nT nF nR nS) j 3 = pbF cbP dbP j 3 := fun j hj => by
    obtain ⟨v0, v1, v2, v3⟩ := allP_val cbP dbP j
    exact ⟨by rw [pP j hj 0 (by norm_num), v0], by rw [pP j hj 1 (by norm_num), v1],
      by rw [pP j hj 2 (by norm_num), v2], by rw [pP j hj 3 (by norm_num), v3]⟩
  refine ⟨ParseRecOkV_of_PRecOkV (fun i hi k hk => pT i hi k (lt_trans hk (by norm_num)))
    (fun i hi k hk => pF i hi k (lt_trans hk (by norm_num))) hPj hj (hrec j hj).1, ?_⟩
  simp only [HornerOkV]
  rw [(hPj j hj).1, pH j (le_of_lt hj), pH (j + 1) (lt_iff_succ_le.mp hj), pDH j (le_of_lt hj),
    pDH (j + 1) (lt_iff_succ_le.mp hj), pP32 (j + 1) (lt_iff_succ_le.mp hj),
    pP32 j (le_of_lt hj)]
  exact ⟨(hrec j hj).2, ⟨flipTokV _, flipTokV_lt ((hrec j hj).1.tok_le).2,
    FlipTokRelV_flipTokV _, hD j hj⟩, exp_five_mul_succ' j⟩

lemma unwrapImpV_intro {c d nF offF idx p q : V} (h1 : idx < nF)
    (h2 : dagF c d offF idx 0 = 7) (h3 : dagF c d offF idx 1 < nF)
    (h4 : p = dagF c d offF (dagF c d offF idx 1) 4) (h5 : q = dagF c d offF idx 2) :
    UnwrapImpV c d nF offF idx p q := ⟨h1, h2, h3, h4, h5⟩

/-- The single step is a valid instantiation step. -/
theorem stepOk {cN dN c₀ d₀ c d N nT₀ nF nR₀ t0 : V} {tops : List V}
    (hp : AEPack cN dN c₀ d₀ c d N nT₀ nF nR₀ t0 tops)
    {iI iN iA iS rw nP offS offP offH offD offPow : V}
    (hiI : iI < nF) (i0 : dagF c₀ d₀ (dagOffF nT₀) iI 0 = 7)
    (i1 : dagF c₀ d₀ (dagOffF nT₀) iI 1 = iN) (i2 : dagF c₀ d₀ (dagOffF nT₀) iI 2 = iS)
    (i3 : dagF c₀ d₀ (dagOffF nT₀) iI 3 = 0)
    (hiN : iN < nF) (n4 : dagF c₀ d₀ (dagOffF nT₀) iN 4 = iA)
    (hiA : iA < nF) (a0 : dagF c₀ d₀ (dagOffF nT₀) iA 0 = 8)
    (hrw : rw < nR₀) (q0 : dagR c₀ d₀ (dagOffR nT₀ nF) rw 0 = 1)
    (q1 : dagR c₀ d₀ (dagOffR nT₀ nF) rw 1 = 0) (q2 : dagR c₀ d₀ (dagOffR nT₀ nF) rw 2 = t0)
    (q3 : dagR c₀ d₀ (dagOffR nT₀ nF) rw 3 = 0)
    (q4 : dagR c₀ d₀ (dagOffR nT₀ nF) rw 4 = dagF c₀ d₀ (dagOffF nT₀) iA 1)
    (q5 : dagR c₀ d₀ (dagOffR nT₀ nF) rw 5 = iS)
    (pS : ∀ k < 6, dagS c d offS 0 k = allS iI (N * (nF + 1) + rw) 0 k) :
    StepRecOkV true c d (N + nT₀) nF (N * (nF + 1) + nR₀) nP (dagOffF (N + nT₀))
      (dagOffR (N + nT₀) nF) offS offP offH offD offPow 0 := by
  have fs := hp.formShift
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := allS_val iI (N * (nF + 1) + rw) 0
  obtain ⟨w0, w1, -, w3, -, wF, -⟩ := hp.shiftAt hrw q1 q2
  have na7 : ¬IsAtomTag (dagF c₀ d₀ (dagOffF nT₀) iI 0) := by
    rw [i0]; rintro (h | h | h | h) <;> norm_num at h
  have na8 : ¬IsAtomTag (dagF c₀ d₀ (dagOffF nT₀) iA 0) := by
    rw [a0]; rintro (h | h | h | h) <;> norm_num at h
  simp only [StepRecOkV]
  rw [pS 0 (by norm_num), pS 1 (by norm_num), pS 2 (by norm_num), pS 3 (by norm_num),
    pS 4 (by norm_num), pS 5 (by norm_num), s0, s1, s2, s3, s4, s5]
  refine ⟨hiI, by rw [fs.bv _ hiI]; exact i3, Or.inr ⟨rfl, rfl⟩,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, add_lt_add_right hrw _, iA, iS,
      unwrapImpV_intro hiI (by rw [fs.tag _ hiI]; exact i0)
        (by rw [fs.other_a1 _ hiI na7, i1]; exact hiN)
        (by rw [fs.other_a1 _ hiI na7, i1, fs.neg _ hiN, n4])
        (by rw [fs.other_a2 _ hiI na7, i2]),
      hiA, by rw [fs.tag _ hiA]; exact a0, by rw [w0]; exact q0, by rw [w1]; exact q1,
      by rw [w3]; exact q3, by rw [(wF q0).1, fs.other_a1 _ hiA na8]; exact q4,
      by rw [(wF q0).2]; exact q5⟩))))⟩

/-- The conclusion is the code of the block. -/
theorem conclOk {tF fF : V → V → V}
    {c d nT nF nF' offF offS offP offH offPow L x node cbP dbP chP dhP : V}
    (hb : PBlockV tF fF nT nF' cbP dbP chP dhP L x node 1)
    (pS0 : dagS c d offS 0 0 = node)
    (pP : ∀ k < 4, dagP c d offP 0 k = allP cbP dbP 0 k)
    (pH : ∀ j ≤ L, dagH c d offH j = beta chP dhP j) :
    ConclOkV c d nF 1 L offF offS offP offH offPow 0 x := by
  obtain ⟨-, e1, e2, e3, eL, e0, -⟩ := hb
  obtain ⟨-, v1, v2, v3⟩ := allP_val cbP dbP 0
  simp only [ConclOkV]
  exact ⟨0, by norm_num, by norm_num, Or.inr ⟨by rw [pP 3 (by norm_num), v3]; exact e3,
    by rw [pP 2 (by norm_num), v2, pS0]; exact e2, L, lt_add_one L,
    by rw [pP 1 (by norm_num), v1, e1],
    by rw [pP 1 (by norm_num), v1, e1, zero_add, pH 0 (by simp), pH L le_rfl, e0, eL, mul_zero,
      add_zero]⟩⟩

/-! ### Length bounds -/

lemma single_le_sum' : ∀ {k : ℕ} (f : Fin k → V) (i : Fin k), f i ≤ ∑ j, f j
  | 0, _, i => i.elim0
  | k + 1, f, i => by
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_self_add
    · exact le_trans (single_le_sum' (fun j => f j.succ) j) le_add_self

lemma evalChunks_len_le {n : ℕ} (es : Fin n → V) (cs : List (SubstChunk n)) :
    (evalChunksPairV cs es).2 ≤ (cs.length : V) * (6 * (∑ i, ‖es i‖) + 1) := by
  induction cs with
  | nil => simp [evalChunksPairV]
  | cons c cs ih =>
    have hX : (1 : V) ≤ 6 * (∑ i, ‖es i‖) + 1 := le_add_self
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm _ (6 * (∑ i, ‖es i‖) + 1)]
    cases c with
    | const t =>
      show 1 + (evalChunksPairV cs es).2 ≤ _
      exact add_le_add hX ih
    | param i =>
      show bnumLenV (es i) + (evalChunksPairV cs es).2 ≤ _
      obtain ⟨r, hr⟩ := le_iff_exists_add.mp (single_le_sum' (fun i => ‖es i‖) i)
      have h1 : bnumLenV (es i) ≤ 6 * (∑ i, ‖es i‖) + 1 :=
        le_trans (bnumLenV_le (es i)) (le_iff_exists_add.mpr ⟨6 * r, by rw [hr]; ring⟩)
      exact add_le_add h1 ih

lemma total_le {S N L ps nT0 nF nR Lc : V} (hN : N ≤ 3 * S) (hL : L ≤ 6 * Lc * S)
    (hS : 1 ≤ S) :
    N + ps + nT0 + nF + (N * (nF + 1) + nR) + 1 + L ≤
      (3 + ps + nT0 + nF + 3 * (nF + 1) + nR + 1 + 6 * Lc) * S := by
  have e : (3 + ps + nT0 + nF + 3 * (nF + 1) + nR + 1 + 6 * Lc) * S =
      3 * S + ps * S + nT0 * S + nF * S + (3 * S * (nF + 1) + nR * S) + 1 * S + 6 * Lc * S := by
    ring
  rw [e]
  obtain ⟨s, hs⟩ := le_iff_exists_add.mp hS
  obtain ⟨k, hk⟩ := le_iff_exists_add.mp hN
  have m : ∀ x : V, x ≤ x * S := fun x => le_iff_exists_add.mpr ⟨x * s, by rw [hs]; ring⟩
  have hNF : N * (nF + 1) ≤ 3 * S * (nF + 1) :=
    le_iff_exists_add.mpr ⟨k * (nF + 1), by rw [hk]; ring⟩
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hN (m ps))
    (m nT0)) (m nF)) (add_le_add hNF (m nR))) (m 1)) hL

lemma def_beta (c d : V) : 𝚺ᴬ₁-Function₁ (fun j : V => beta c d j) := by definability

lemma def_exp5 : 𝚺ᴬ₁-Function₁ (fun k : V => Exp.exp (5 * k)) := by definability

/-! ### The theorem -/

/-- **Universal instantiation at numerals.** For `θ` of rank at most `8` there is a constant `C`
such that, in every model of `𝗜𝚺₁` and for all `v` and `e`, the sentence
`(∀ x, θ(x, bnum e)) 🡒 θ(bnum v, bnum e)` has a rank-bounded proof of length at most
`C * (‖v‖ + ∑ ‖e i‖ + 1)`. -/
theorem boxCoreV_allElim_bnum {m : ℕ} (θ : ArithmeticSemisentence (m + 1))
    (hrank : sigRank θ ≤ 8 ∧ piRank θ ≤ 8) :
    ∃ C : ℕ, ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : V) (e : Fin m → V),
      BoxCoreV true (C * (‖v‖ + (∑ i : Fin m, ‖e i‖) + 1))
        (codeImpV (substBnumVecV (∀¹ θ) e) (substBnumVecV θ (v :> e))) := by
  have hr : bpRank (∀¹ θ) ≤ ISIGMA1_RANK_BOUND := by
    have h := bpRank_all_le θ
    have h8 : bpRank θ ≤ 8 := max_le hrank.1 hrank.2
    show bpRank (∀¹ θ) ≤ 10
    omega
  obtain ⟨B, iAll, iInst, iImp, iNeg, t0, rwIdx, hWF, ⟨hI, hIbv, hItag, hIa1, hIa2, hIdec⟩,
    ⟨hNl, hNneg⟩, ⟨hA, hAtag, hRl, r1, r2, r3, r4, r5, r6⟩, ⟨hT0, hT0mb⟩, hchain⟩ :=
    skeleton_chain_exists θ hr
  obtain ⟨c₀, d₀, hlift⟩ := builder_lift B hWF.valid hWF.bv0 hWF.depth
  obtain ⟨Lc, hLc⟩ : ∃ k : ℕ,
      k = (chunksF (m + 1) (skelQ (m + 1) 0 ▹ ((Rew.bShift ▹ (∀¹ θ)) 🡒 θ))).length := ⟨_, rfl⟩
  refine ⟨3 + skSum B B.terms.length + B.terms.length + B.forms.length +
    3 * (B.forms.length + 1) + B.rws.length + 1 + 6 * Lc, ?_⟩
  intro V _ _ v e
  obtain ⟨lT, lF, lR, lTok, lFok, lRok⟩ := hlift (V := V)
  obtain ⟨cN, dN, N, hbank, hNle, hblk⟩ := numBank_vec (v :> e)
  choose cb db ch dh hnb using hblk
  have hctx := skelCtx_of_lift (B := B) (es := v :> e)
    (offF₀ := dagOffF ((B.terms.length : ℕ) : V))
    (fun j hj => ⟨(lT j hj).1, (lT j hj).2.1, (lT j hj).2.2.1⟩)
    (fun i hi => ⟨(lF i hi).1, (lF i hi).2.1, (lF i hi).2.2.1⟩) hbank hnb
  obtain ⟨cbP, dbP, chP, dhP, hblkP⟩ := hctx.form_block hWF.valid hWF.bv0 hchain iImp hI
  have hLle := evalChunks_len_le (v :> e)
    (chunksF (m + 1) (skelQ (m + 1) 0 ▹ ((Rew.bShift ▹ (∀¹ θ)) 🡒 θ)))
  rw [hIbv, hIdec, concl_code θ v e] at hblkP
  obtain ⟨L, hLdef⟩ : ∃ L : V, L = (evalChunksPairV
      (chunksF (m + 1) (skelQ (m + 1) 0 ▹ ((Rew.bShift ▹ (∀¹ θ)) 🡒 θ))) (v :> e)).2 := ⟨_, rfl⟩
  rw [← hLdef] at hblkP hLle
  rw [← hLc] at hLle
  obtain ⟨cD, dD, hD0, hDstep⟩ := dual_horner cbP dbP L
  obtain ⟨c, d, pT, pC, pF, pR, pS, pP, pH, pDH, pP32⟩ := pack_bands
    (allT_definable cN dN (c₀ : V) (d₀ : V) N (topList cb db))
    (allF_definable (c₀ : V) (d₀ : V) (dagOffF ((B.terms.length : ℕ) : V)) N)
    (allR_definable cN dN (c₀ : V) (d₀ : V) (dagOffF ((B.terms.length : ℕ) : V))
      (dagOffR ((B.terms.length : ℕ) : V) ((B.forms.length : ℕ) : V)) N
      (N * (((B.forms.length : ℕ) : V) + 1)) ((t0 : ℕ) : V) (topList cb db))
    (allS_definable ((iImp : ℕ) : V) (N * (((B.forms.length : ℕ) : V) + 1) + ((rwIdx : ℕ) : V)))
    (allP_definable cbP dbP) (costFn_definable N (skSums B))
    (def_beta chP dhP) (def_beta cD dD) def_exp5
    (N + ((B.terms.length : ℕ) : V)) ((B.forms.length : ℕ) : V)
    (N * (((B.forms.length : ℕ) : V) + 1) + ((B.rws.length : ℕ) : V)) 1 L
  have hp : AEPack cN dN (c₀ : V) (d₀ : V) c d N ((B.terms.length : ℕ) : V)
      ((B.forms.length : ℕ) : V) ((B.rws.length : ℕ) : V) ((t0 : ℕ) : V) (topList cb db) :=
    { bank := hbank
      hT := pT
      hF := pF
      hR := pR
      skT := fun j hj => by
        obtain ⟨j', rfl⟩ := eq_nat_of_lt_nat hj
        exact lTok j' (by exact_mod_cast hj)
      skF := fun i hi => by
        obtain ⟨i', rfl⟩ := eq_nat_of_lt_nat hi
        exact lFok i' (by exact_mod_cast hi)
      skR := fun x hx => by
        obtain ⟨x', rfl⟩ := eq_nat_of_lt_nat hx
        exact lRok x' (by exact_mod_cast hx)
      top := fun j hj _ => by
        obtain ⟨j', rfl⟩ := eq_nat_of_lt_nat hj
        rw [(lT j' (by exact_mod_cast hj)).2.1]
        exact topList_lt hbank hnb _
      t0_lt := by exact_mod_cast hT0
      t0_bv := by rw [(lT t0 hT0).2.2.2.1, hT0mb]; simp }
  -- the length bound
  have hsum : ∑ i, ‖(v :> e) i‖ = ‖v‖ + ∑ i, ‖e i‖ := by simp [Fin.sum_univ_succ]
  rw [hsum] at hNle hLle
  have hS1 : (1 : V) ≤ ‖v‖ + (∑ i, ‖e i‖) + 1 := le_add_self
  have hN3 : N ≤ 3 * (‖v‖ + (∑ i, ‖e i‖) + 1) :=
    le_trans hNle (le_iff_exists_add.mpr ⟨‖v‖ + ∑ i, ‖e i‖, by ring⟩)
  have hL6 : L ≤ 6 * (Lc : V) * (‖v‖ + (∑ i, ‖e i‖) + 1) :=
    le_trans hLle (le_iff_exists_add.mpr ⟨(Lc : V) * 5, by ring⟩)
  have hbig := total_le (ps := ((skSum B B.terms.length : ℕ) : V))
    (nT0 := ((B.terms.length : ℕ) : V)) (nF := ((B.forms.length : ℕ) : V))
    (nR := ((B.rws.length : ℕ) : V)) hN3 hL6 hS1
  have hC : ((3 + skSum B B.terms.length + B.terms.length + B.forms.length +
      3 * (B.forms.length + 1) + B.rws.length + 1 + 6 * Lc : ℕ) : V) =
      3 + ((skSum B B.terms.length : ℕ) : V) + ((B.terms.length : ℕ) : V) +
        ((B.forms.length : ℕ) : V) + 3 * (((B.forms.length : ℕ) : V) + 1) +
        ((B.rws.length : ℕ) : V) + 1 + 6 * (Lc : V) := by
    push_cast; ring
  rw [hC]
  have b1 : N + ((B.terms.length : ℕ) : V) ≤ _ := le_trans (le_iff_exists_add.mpr
    ⟨((skSum B B.terms.length : ℕ) : V) + ((B.forms.length : ℕ) : V) +
      (N * (((B.forms.length : ℕ) : V) + 1) + ((B.rws.length : ℕ) : V)) + 1 + L, by ring⟩) hbig
  have b2 : ((B.forms.length : ℕ) : V) ≤ _ := le_trans (le_iff_exists_add.mpr
    ⟨N + ((skSum B B.terms.length : ℕ) : V) + ((B.terms.length : ℕ) : V) +
      (N * (((B.forms.length : ℕ) : V) + 1) + ((B.rws.length : ℕ) : V)) + 1 + L, by ring⟩) hbig
  have b3 : N * (((B.forms.length : ℕ) : V) + 1) + ((B.rws.length : ℕ) : V) ≤ _ :=
    le_trans (le_iff_exists_add.mpr
    ⟨N + ((skSum B B.terms.length : ℕ) : V) + ((B.terms.length : ℕ) : V) +
      ((B.forms.length : ℕ) : V) + 1 + L, by ring⟩) hbig
  have b4 : (1 : V) ≤ _ := le_trans (le_iff_exists_add.mpr
    ⟨N + ((skSum B B.terms.length : ℕ) : V) + ((B.terms.length : ℕ) : V) +
      ((B.forms.length : ℕ) : V) +
      (N * (((B.forms.length : ℕ) : V) + 1) + ((B.rws.length : ℕ) : V)) + L, by ring⟩) hbig
  have b5 : L ≤ _ := le_trans (le_iff_exists_add.mpr
    ⟨N + ((skSum B B.terms.length : ℕ) : V) + ((B.terms.length : ℕ) : V) +
      ((B.forms.length : ℕ) : V) +
      (N * (((B.forms.length : ℕ) : V) + 1) + ((B.rws.length : ℕ) : V)) + 1, by ring⟩) hbig
  have b6 : N + ((skSum B B.terms.length : ℕ) : V) + ((B.forms.length : ℕ) : V) +
      (N * (((B.forms.length : ℕ) : V) + 1) + ((B.rws.length : ℕ) : V)) + 1 + L ≤ _ :=
    le_trans (le_iff_exists_add.mpr ⟨((B.terms.length : ℕ) : V), by ring⟩) hbig
  have pH' : ∀ j ≤ L, dagH c d (dagOffH (N + ((B.terms.length : ℕ) : V))
      ((B.forms.length : ℕ) : V)
      (N * (((B.forms.length : ℕ) : V) + 1) + ((B.rws.length : ℕ) : V)) 1 L) j =
      beta chP dhP j := pH
  have hIV : ((iImp : ℕ) : V) < ((B.forms.length : ℕ) : V) := by exact_mod_cast hI
  have hNV : ((iNeg : ℕ) : V) < ((B.forms.length : ℕ) : V) := by exact_mod_cast hNl
  have hAV : ((iAll : ℕ) : V) < ((B.forms.length : ℕ) : V) := by exact_mod_cast hA
  have hRV : ((rwIdx : ℕ) : V) < ((B.rws.length : ℕ) : V) := by exact_mod_cast hRl
  have hN0 : (0 : V) < N := lt_of_lt_of_le (by norm_num) hbank.1
  refine ⟨c, d, _, b1, _, b2, _, b3, 1, b4, L, b5, 0, hblkP.1, ?_⟩
  simp only [ValidDAGVAt]
  refine ⟨b1, b2, b3, b4, b5, by norm_num, hblkP.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pC 0 (by simp)]; exact costFn_bank hN0
  · rw [pC _ le_rfl, costFn_skel B N le_rfl]; exact b6
  · rw [pH' L le_rfl]; exact hblkP.2.2.2.2.1
  · rw [pDH L le_rfl]; exact hD0
  · rw [pP32 0 (by simp)]; simp
  · exact fun i hi => ⟨hp.termOk hi,
      costStep hp (fun j hj => ⟨(lT j hj).1, (lT j hj).2.1⟩) pC hi⟩
  · intro i hi
    refine ⟨(hp.formOk hi).1, (hp.formOk hi).2, ?_⟩
    obtain ⟨i', rfl⟩ := eq_nat_of_lt_nat hi
    have hi' : i' < B.forms.length := by exact_mod_cast hi
    have hk := hWF.valid.rankOk rfl _ (List.getElem_mem hi')
    have h10 : B.forms[i'].sr ≤ 10 := hk.1
    have h10' : B.forms[i'].pr ≤ 10 := hk.2
    rw [ite_eq_left trivial, hp.formShift.sr _ hi, hp.formShift.pr _ hi,
      (lF i' hi').2.2.2.2.2.1, (lF i' hi').2.2.2.2.2.2]
    exact ⟨by exact_mod_cast h10, by exact_mod_cast h10'⟩
  · exact fun x hx => hp.rwOk hx
  · exact fun j hj => parseOk_block hblkP pT pF pP pH' pDH pP32 hDstep hj
  · intro i hi
    obtain rfl := lt_one_cases hi
    exact stepOk hp hIV
      (by rw [(lF iImp hI).1, hItag]; norm_num) (by rw [(lF iImp hI).2.1, hIa1])
      (by rw [(lF iImp hI).2.2.1, hIa2]) (by rw [(lF iImp hI).2.2.2.1, hIbv]; simp)
      hNV (by rw [(lF iNeg hNl).2.2.2.2.1, hNneg])
      hAV (by rw [(lF iAll hA).1, hAtag]; norm_num)
      hRV (by rw [(lR rwIdx hRl).1, r1]; simp) (by rw [(lR rwIdx hRl).2.1, r2]; simp)
      (by rw [(lR rwIdx hRl).2.2.1, r3]) (by rw [(lR rwIdx hRl).2.2.2.1, r4]; simp)
      (by rw [(lR rwIdx hRl).2.2.2.2.1, r5, (lF iAll hA).2.1])
      (by rw [(lR rwIdx hRl).2.2.2.2.2.1, r6])
      (pS 0 (by norm_num))
  · exact conclOk hblkP (by rw [pS 0 (by norm_num) 0 (by norm_num)]; exact (allS_val _ _ 0).1)
      (pP 0 hblkP.1) pH'

end SOA.Logic.ArithPA
