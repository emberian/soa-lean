import SOA.Logic.ArithPA.InternalDAG

set_option autoImplicit false

/-!
# Packing `𝚺₁`-definable bands into a Gödel-`β` array

Inside any model `V` of `𝗜𝚺₁`:
* `beta_realize`: every `𝚺₁`-definable function agrees with some `β`-array on any initial segment;
* `rec_band`: every `𝚺₁`-definable one-step recurrence has a `β`-array solution;
* `pack_bands`: nine `𝚺₁`-definable bands are the record accessors `dagT … dagP32` of one array
  laid out as `ValidDAGVAt` expects.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Definable case distinction -/

open Classical in
/-- A function defined by cases on `x < L` from two `𝚺₁`-definable functions is `𝚺₁`-definable. -/
lemma definable_ite_lt {f g : V → V} (L : V)
    (hf : 𝚺ᴬ₁-Function₁ f) (hg : 𝚺ᴬ₁-Function₁ g) :
    𝚺ᴬ₁-Function₁ (fun x : V => if x < L then f x else g x) := by
  have h : 𝚺ᴬ₁-Relation (fun y x : V => (x < L ∧ y = f x) ∨ (L ≤ x ∧ y = g x)) := by
    definability
  refine .of_iff h (fun v => ?_)
  by_cases hx : v 1 < L
  · simp [hx, not_le.mpr hx]
  · simp [hx, not_lt.mp hx]

/-! ### Realizing definable functions by `β`-arrays -/

/-- Every `𝚺₁`-definable function is the `β`-decoding of some pair on any initial segment. -/
theorem beta_realize {f : V → V} (hf : 𝚺ᴬ₁-Function₁ f) (L : V) :
    ∃ c d : V, ∀ i < L, beta c d i = f i := by
  have hR : 𝚺ᴬ₁-Relation (fun i y : V => y = f i) := by definability
  obtain ⟨s, hs, hlh, hmem⟩ := sigmaOne_skolem_seq hR (l := L) (fun i _ => ⟨f i, rfl⟩)
  have hzn : ∀ i < L, znth s i = f i := fun i hi =>
    hmem i (znth s i) (hs.znth (by rw [hlh]; exact hi))
  obtain ⟨c, d, hbeta, _, _⟩ := crt_beta_exists hs hlh (M := s)
    (fun i hi => le_of_lt (lt_of_mem_rng (hs.znth (by rw [hlh]; exact hi))))
  exact ⟨c, d, fun i hi => (hbeta i hi).trans (hzn i hi)⟩

/-- Every `𝚺₁`-definable one-step recurrence `a (i + 1) = G i (a i)` with `a 0 = a₀` has a
`β`-array solution of any length. -/
theorem rec_band {G : V → V → V} (hG : 𝚺ᴬ₁-Function₂ G) (a₀ n : V) :
    ∃ c d : V, beta c d 0 = a₀ ∧ ∀ i < n, beta c d (i + 1) = G i (beta c d i) := by
  induction n using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero =>
    obtain ⟨c, d, h⟩ := beta_realize (f := fun _ : V => a₀) (by definability) 1
    exact ⟨c, d, h 0 (by simp), fun i hi => absurd hi (by simp)⟩
  | succ n ih =>
    obtain ⟨c, d, h0, hstep⟩ := ih
    have hf := definable_ite_lt (n + 1)
      (f := fun i : V => beta c d i) (g := fun _ : V => G n (beta c d n))
      (by definability) (by definability)
    obtain ⟨c', d', h'⟩ := beta_realize hf (n + 1 + 1)
    have hlow : ∀ i < n + 1, beta c' d' i = beta c d i := fun i hi => by
      rw [h' i (lt_trans hi (by simp))]; simp [hi]
    have htop : beta c' d' (n + 1) = G n (beta c d n) := by
      rw [h' (n + 1) (by simp)]; simp
    refine ⟨c', d', by rw [hlow 0 (by simp), h0], fun i hi => ?_⟩
    rcases lt_or_eq_of_le (le_iff_lt_succ.mpr hi) with hlt | rfl
    · rw [hlow (i + 1) (by simpa using hlt), hlow i hi, hstep i hlt]
    · rw [htop, hlow i hi]

/-! ### The flat layout -/

lemma dagOffF_eq (nT : V) : dagOffF nT = 5 * nT + (nT + 1) := by
  simp only [dagOffF]; ring

lemma mul_add_lt_mul' {K i n f : V} (hi : i < n) (hf : f < K) : K * i + f < K * n := calc
  K * i + f < K * i + K := by simpa using hf
  _ = K * (i + 1) := by rw [mul_add, mul_one]
  _ ≤ K * n := mul_le_mul_left (lt_iff_succ_le.mp hi)

open Classical in
/-- The flat array whose nine bands are the given accessor functions. -/
noncomputable def bandFn (T F R S P : V → V → V) (C H DH P32 : V → V) (nT nF nR nS nP : V)
    (idx : V) : V :=
  if idx < 5 * nT then T (idx / 5) (idx % 5)
  else if idx < dagOffF nT then C (idx - 5 * nT)
  else if idx < dagOffR nT nF then F ((idx - dagOffF nT) / 7) ((idx - dagOffF nT) % 7)
  else if idx < dagOffS nT nF nR then R ((idx - dagOffR nT nF) / 8) ((idx - dagOffR nT nF) % 8)
  else if idx < dagOffP nT nF nR nS then
    S ((idx - dagOffS nT nF nR) / 6) ((idx - dagOffS nT nF nR) % 6)
  else if idx < dagOffH nT nF nR nS nP then
    P ((idx - dagOffP nT nF nR nS) / 4) ((idx - dagOffP nT nF nR nS) % 4)
  else if idx < dagOffD nT nF nR nS nP then H (idx - dagOffH nT nF nR nS nP)
  else if idx < dagOffPow nT nF nR nS nP then DH (idx - dagOffD nT nF nR nS nP)
  else P32 (idx - dagOffPow nT nF nR nS nP)

lemma bandFn_definable {T F R S P : V → V → V} {C H DH P32 : V → V}
    (hT : 𝚺ᴬ₁-Function₂ T) (hF : 𝚺ᴬ₁-Function₂ F) (hR : 𝚺ᴬ₁-Function₂ R)
    (hS : 𝚺ᴬ₁-Function₂ S) (hP : 𝚺ᴬ₁-Function₂ P)
    (hC : 𝚺ᴬ₁-Function₁ C) (hH : 𝚺ᴬ₁-Function₁ H) (hDH : 𝚺ᴬ₁-Function₁ DH)
    (hP32 : 𝚺ᴬ₁-Function₁ P32) (nT nF nR nS nP : V) :
    𝚺ᴬ₁-Function₁ (bandFn T F R S P C H DH P32 nT nF nR nS nP) := by
  unfold bandFn
  refine definable_ite_lt _ (by definability) ?_
  refine definable_ite_lt _ (by definability) ?_
  refine definable_ite_lt _ (by definability) ?_
  refine definable_ite_lt _ (by definability) ?_
  refine definable_ite_lt _ (by definability) ?_
  refine definable_ite_lt _ (by definability) ?_
  refine definable_ite_lt _ (by definability) ?_
  exact definable_ite_lt _ (by definability) (by definability)

/-- **Packing.** Nine `𝚺₁`-definable bands are the record accessors of one `β`-array in the flat
layout of `ValidDAGVAt`. -/
theorem pack_bands {T F R S P : V → V → V} {C H DH P32 : V → V}
    (hT : 𝚺ᴬ₁-Function₂ T) (hF : 𝚺ᴬ₁-Function₂ F) (hR : 𝚺ᴬ₁-Function₂ R)
    (hS : 𝚺ᴬ₁-Function₂ S) (hP : 𝚺ᴬ₁-Function₂ P)
    (hC : 𝚺ᴬ₁-Function₁ C) (hH : 𝚺ᴬ₁-Function₁ H) (hDH : 𝚺ᴬ₁-Function₁ DH)
    (hP32 : 𝚺ᴬ₁-Function₁ P32) (nT nF nR nS nP : V) :
    ∃ c d : V,
      (∀ i < nT, ∀ k < 5, dagT c d i k = T i k) ∧
      (∀ k ≤ nT, dagC c d nT k = C k) ∧
      (∀ i < nF, ∀ k < 7, dagF c d (dagOffF nT) i k = F i k) ∧
      (∀ e < nR, ∀ k < 8, dagR c d (dagOffR nT nF) e k = R e k) ∧
      (∀ i < nS, ∀ k < 6, dagS c d (dagOffS nT nF nR) i k = S i k) ∧
      (∀ j < nP, ∀ k < 4, dagP c d (dagOffP nT nF nR nS) j k = P j k) ∧
      (∀ j ≤ nP, dagH c d (dagOffH nT nF nR nS nP) j = H j) ∧
      (∀ j ≤ nP, dagDH c d (dagOffD nT nF nR nS nP) j = DH j) ∧
      (∀ k ≤ nP, dagP32 c d (dagOffPow nT nF nR nS nP) k = P32 k) := by
  obtain ⟨c, d, hcd⟩ := beta_realize
    (bandFn_definable hT hF hR hS hP hC hH hDH hP32 nT nF nR nS nP)
    (totalLenV nT nF nR nS nP)
  -- the chain of band boundaries
  have e1 : dagOffF nT = 5 * nT + (nT + 1) := dagOffF_eq nT
  have e2 : dagOffR nT nF = dagOffF nT + 7 * nF := rfl
  have e3 : dagOffS nT nF nR = dagOffR nT nF + 8 * nR := rfl
  have e4 : dagOffP nT nF nR nS = dagOffS nT nF nR + 6 * nS := rfl
  have e5 : dagOffH nT nF nR nS nP = dagOffP nT nF nR nS + 4 * nP := rfl
  have e6 : dagOffD nT nF nR nS nP = dagOffH nT nF nR nS nP + (nP + 1) := by
    simp only [dagOffD]; ring
  have e7 : dagOffPow nT nF nR nS nP = dagOffD nT nF nR nS nP + (nP + 1) := by
    simp only [dagOffPow]; ring
  have e8 : totalLenV nT nF nR nS nP = dagOffPow nT nF nR nS nP + (nP + 1) := by
    simp only [totalLenV]; ring
  have l1 : 5 * nT ≤ dagOffF nT := by rw [e1]; exact le_self_add
  have l2 : dagOffF nT ≤ dagOffR nT nF := by rw [e2]; exact le_self_add
  have l3 : dagOffR nT nF ≤ dagOffS nT nF nR := by rw [e3]; exact le_self_add
  have l4 : dagOffS nT nF nR ≤ dagOffP nT nF nR nS := by rw [e4]; exact le_self_add
  have l5 : dagOffP nT nF nR nS ≤ dagOffH nT nF nR nS nP := by rw [e5]; exact le_self_add
  have l6 : dagOffH nT nF nR nS nP ≤ dagOffD nT nF nR nS nP := by rw [e6]; exact le_self_add
  have l7 : dagOffD nT nF nR nS nP ≤ dagOffPow nT nF nR nS nP := by rw [e7]; exact le_self_add
  have l8 : dagOffPow nT nF nR nS nP ≤ totalLenV nT nF nR nS nP := by rw [e8]; exact le_self_add
  refine ⟨c, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi k hk
    have hlt : 5 * i + k < 5 * nT := mul_add_lt_mul' hi hk
    rw [dagT, hcd _ (lt_of_lt_of_le hlt (l1.trans (l2.trans (l3.trans (l4.trans (l5.trans
      (l6.trans (l7.trans l8)))))))), bandFn, ite_eq_left hlt, div_mul_add' i 5 hk,
      mul_comm 5 i, mod_mul_add_of_lt i 5 hk]
  · intro k hk
    have hlt : 5 * nT + k < dagOffF nT := by
      rw [e1]; simpa using le_iff_lt_succ.mp hk
    rw [dagC, hcd _ (lt_of_lt_of_le hlt (l2.trans (l3.trans (l4.trans (l5.trans
      (l6.trans (l7.trans l8))))))), bandFn, ite_eq_right (not_lt.mpr le_self_add), ite_eq_left hlt,
      add_tsub_cancel_left]
  · intro i hi k hk
    have hlt : dagOffF nT + 7 * i + k < dagOffR nT nF := by
      rw [e2, add_assoc]; simpa using mul_add_lt_mul' hi hk
    have hge : dagOffF nT ≤ dagOffF nT + 7 * i + k := by rw [add_assoc]; exact le_self_add
    rw [dagF, hcd _ (lt_of_lt_of_le hlt (l3.trans (l4.trans (l5.trans
      (l6.trans (l7.trans l8)))))), bandFn, ite_eq_right (not_lt.mpr (l1.trans hge)),
      ite_eq_right (not_lt.mpr hge), ite_eq_left hlt, add_assoc, add_tsub_cancel_left,
      div_mul_add' i 7 hk, mul_comm 7 i, mod_mul_add_of_lt i 7 hk]
  · intro i hi k hk
    have hlt : dagOffR nT nF + 8 * i + k < dagOffS nT nF nR := by
      rw [e3, add_assoc]; simpa using mul_add_lt_mul' hi hk
    have hge : dagOffR nT nF ≤ dagOffR nT nF + 8 * i + k := by rw [add_assoc]; exact le_self_add
    rw [dagR, hcd _ (lt_of_lt_of_le hlt (l4.trans (l5.trans
      (l6.trans (l7.trans l8))))), bandFn, ite_eq_right (not_lt.mpr ((l1.trans l2).trans hge)),
      ite_eq_right (not_lt.mpr (l2.trans hge)), ite_eq_right (not_lt.mpr hge), ite_eq_left hlt,
      add_assoc, add_tsub_cancel_left,
      div_mul_add' i 8 hk, mul_comm 8 i, mod_mul_add_of_lt i 8 hk]
  · intro i hi k hk
    have hlt : dagOffS nT nF nR + 6 * i + k < dagOffP nT nF nR nS := by
      rw [e4, add_assoc]; simpa using mul_add_lt_mul' hi hk
    have hge : dagOffS nT nF nR ≤ dagOffS nT nF nR + 6 * i + k := by
      rw [add_assoc]; exact le_self_add
    rw [dagS, hcd _ (lt_of_lt_of_le hlt (l5.trans (l6.trans (l7.trans l8)))), bandFn,
      ite_eq_right (not_lt.mpr ((l1.trans (l2.trans l3)).trans hge)),
      ite_eq_right (not_lt.mpr ((l2.trans l3).trans hge)), ite_eq_right (not_lt.mpr (l3.trans hge)),
      ite_eq_right (not_lt.mpr hge), ite_eq_left hlt, add_assoc, add_tsub_cancel_left,
      div_mul_add' i 6 hk, mul_comm 6 i, mod_mul_add_of_lt i 6 hk]
  · intro i hi k hk
    have hlt : dagOffP nT nF nR nS + 4 * i + k < dagOffH nT nF nR nS nP := by
      rw [e5, add_assoc]; simpa using mul_add_lt_mul' hi hk
    have hge : dagOffP nT nF nR nS ≤ dagOffP nT nF nR nS + 4 * i + k := by
      rw [add_assoc]; exact le_self_add
    rw [dagP, hcd _ (lt_of_lt_of_le hlt (l6.trans (l7.trans l8))), bandFn,
      ite_eq_right (not_lt.mpr ((l1.trans (l2.trans (l3.trans l4))).trans hge)),
      ite_eq_right (not_lt.mpr ((l2.trans (l3.trans l4)).trans hge)),
      ite_eq_right (not_lt.mpr ((l3.trans l4).trans hge)), ite_eq_right (not_lt.mpr (l4.trans hge)),
      ite_eq_right (not_lt.mpr hge), ite_eq_left hlt, add_assoc, add_tsub_cancel_left,
      div_mul_add' i 4 hk, mul_comm 4 i, mod_mul_add_of_lt i 4 hk]
  · intro j hj
    have hlt : dagOffH nT nF nR nS nP + j < dagOffD nT nF nR nS nP := by
      rw [e6]; simpa using le_iff_lt_succ.mp hj
    have hge : dagOffH nT nF nR nS nP ≤ dagOffH nT nF nR nS nP + j := le_self_add
    rw [dagH, hcd _ (lt_of_lt_of_le hlt (l7.trans l8)), bandFn,
      ite_eq_right (not_lt.mpr ((l1.trans (l2.trans (l3.trans (l4.trans l5)))).trans hge)),
      ite_eq_right (not_lt.mpr ((l2.trans (l3.trans (l4.trans l5))).trans hge)),
      ite_eq_right (not_lt.mpr ((l3.trans (l4.trans l5)).trans hge)),
      ite_eq_right (not_lt.mpr ((l4.trans l5).trans hge)), ite_eq_right (not_lt.mpr (l5.trans hge)),
      ite_eq_right (not_lt.mpr hge), ite_eq_left hlt, add_tsub_cancel_left]
  · intro j hj
    have hlt : dagOffD nT nF nR nS nP + j < dagOffPow nT nF nR nS nP := by
      rw [e7]; simpa using le_iff_lt_succ.mp hj
    have hge : dagOffD nT nF nR nS nP ≤ dagOffD nT nF nR nS nP + j := le_self_add
    rw [dagDH, hcd _ (lt_of_lt_of_le hlt l8), bandFn,
      ite_eq_right (not_lt.mpr ((l1.trans (l2.trans (l3.trans (l4.trans (l5.trans l6))))).trans hge)),
      ite_eq_right (not_lt.mpr ((l2.trans (l3.trans (l4.trans (l5.trans l6)))).trans hge)),
      ite_eq_right (not_lt.mpr ((l3.trans (l4.trans (l5.trans l6))).trans hge)),
      ite_eq_right (not_lt.mpr ((l4.trans (l5.trans l6)).trans hge)),
      ite_eq_right (not_lt.mpr ((l5.trans l6).trans hge)), ite_eq_right (not_lt.mpr (l6.trans hge)),
      ite_eq_right (not_lt.mpr hge), ite_eq_left hlt, add_tsub_cancel_left]
  · intro j hj
    have hlt : dagOffPow nT nF nR nS nP + j < totalLenV nT nF nR nS nP := by
      rw [e8]; simpa using le_iff_lt_succ.mp hj
    have hge : dagOffPow nT nF nR nS nP ≤ dagOffPow nT nF nR nS nP + j := le_self_add
    rw [dagP32, hcd _ hlt, bandFn,
      ite_eq_right (not_lt.mpr ((l1.trans (l2.trans (l3.trans (l4.trans (l5.trans
        (l6.trans l7)))))).trans hge)),
      ite_eq_right (not_lt.mpr ((l2.trans (l3.trans (l4.trans (l5.trans (l6.trans l7))))).trans hge)),
      ite_eq_right (not_lt.mpr ((l3.trans (l4.trans (l5.trans (l6.trans l7)))).trans hge)),
      ite_eq_right (not_lt.mpr ((l4.trans (l5.trans (l6.trans l7))).trans hge)),
      ite_eq_right (not_lt.mpr ((l5.trans (l6.trans l7)).trans hge)),
      ite_eq_right (not_lt.mpr ((l6.trans l7).trans hge)), ite_eq_right (not_lt.mpr (l7.trans hge)),
      ite_eq_right (not_lt.mpr hge), add_tsub_cancel_left]

end SOA.Logic.ArithPA
