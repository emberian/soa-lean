import SOA.Solomonoff.KraftChaitin
import SOA.Solomonoff.Semicomputable

/-!
# The coding theorem

For a lower semicomputable discrete semimeasure `μ : α → ℝ≥0∞` (`LowerSemicomputable μ`,
`∑' x, μ x ≤ 1`) there is a prefix machine on which every `x` has a program of length at most
`-log₂ μ x + 2`. The machine is built with the Kraft–Chaitin theorem
(`SOA.Solomonoff.KraftChaitin`): watch the rational lower approximations of `μ`, and the first
time the approximation of `μ x` exceeds `2^{-k}` request a program of length `k + 1` for `x`.
For each `x` the requests weigh less than `μ x` in total, so all of them are honoured.

Applied to `μ x = M U [x]`, the probability that a monotone machine `U` starts its output with
the letter `x`, this is the bound that `SOA.Solomonoff.Complexity` leaves open: prefix
complexity is at most the monotone letter complexity `KU U` plus a constant. With
`Universal.KU_le_KP` the two agree up to an additive constant, and both agree with
`-log₂ M U [x]`.

## Main definitions

* `PrefixMachine.ofSemimeasure hμ`: the prefix machine of a lower semicomputable `μ`.
* `PrefixMachine.Optimal V`: `V` is additively optimal among prefix machines.

## Main results

* `PrefixMachine.KP_ofSemimeasure_le`: if `2^{-k} < μ x` then `KP x ≤ k + 1` on
  `ofSemimeasure hμ`; `PrefixMachine.le_twoPowNeg_KP_ofSemimeasure`: `μ x ≤ 4 * 2^{-KP x}`.
* `PrefixMachine.KP_ofSemimeasure_M_le_KU`: for every monotone machine `U`, the machine of
  `x ↦ M U [x]` has `KP x ≤ KU U x + 2`.
* `PrefixMachine.exists_optimal`: an optimal prefix machine exists.
* `PrefixMachine.Optimal.KP_le_KU`: for optimal `V` and every monotone `U`,
  `V.KP x ≤ KU U x + c`. `Universal.KP_le_KU_and_KU_le_KP`: for universal `U` the two
  complexities agree up to an additive constant.
* `PrefixMachine.Optimal.le_twoPowNeg_KP`: **coding theorem**. For optimal `V`, every lower
  semicomputable discrete semimeasure `μ` satisfies `μ x ≤ 2 ^ c * 2^{-V.KP x}`.
* `Universal.twoPowNeg_KP_le_M_and_M_le`: for universal `U` and optimal `V`,
  `2^{-(V.KP x + c)} ≤ M U [x] ≤ 2 ^ c * 2^{-V.KP x}`.
* `PrefixMachine.tsum_twoPowNeg_KP_le_one`: Kraft's inequality for prefix complexity.

Attribution: the coding theorem is usually credited to Levin (1974) and Chaitin (1975). These
attributions are from memory: the proof here is the standard Kraft–Chaitin argument and has not
been checked against the sources.
-/

namespace SOA.Solomonoff

open scoped ENNReal
open Encodable KraftChaitin

variable {α : Type} [Primcodable α]

/-! ### Auxiliary sums -/

theorem tsum_unpair (f : ℕ → ℕ → ℝ≥0∞) :
    ∑' n : ℕ, f n.unpair.1 n.unpair.2 = ∑' (a) (b), f a b := by
  rw [← tsum_prod (f := f)]
  exact Nat.pairEquiv.symm.tsum_eq fun p : ℕ × ℕ => f p.1 p.2

/-- The dyadic weights `2^{-(k+1)}` over those `k` with `2^{-k} < m` sum to at most `m`. -/
theorem tsum_ite_inv_two_pow_lt_le (m : ℝ≥0∞) :
    ∑' k : ℕ, (if (2⁻¹ : ℝ≥0∞) ^ k < m then (2⁻¹ : ℝ≥0∞) ^ (k + 1) else 0) ≤ m := by
  by_cases h : ∃ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k < m
  · classical
    set k₀ := Nat.find h with hk₀
    have hle : ∀ k : ℕ, (if (2⁻¹ : ℝ≥0∞) ^ k < m then (2⁻¹ : ℝ≥0∞) ^ (k + 1) else 0) ≤
        if k₀ ≤ k then (2⁻¹ : ℝ≥0∞) ^ (k + 1) else 0 := by
      intro k
      by_cases hk : (2⁻¹ : ℝ≥0∞) ^ k < m
      · rw [ite_eq_left hk, ite_eq_left (Nat.find_min' h hk)]
      · rw [ite_eq_right hk]; exact zero_le
    have hshift : ∑' k : ℕ, (if k₀ ≤ k then (2⁻¹ : ℝ≥0∞) ^ (k + 1) else 0) =
        ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ k₀ * 2⁻¹ ^ (j + 1) := by
      rw [← (add_left_injective k₀).tsum_eq (f := fun k : ℕ =>
        if k₀ ≤ k then (2⁻¹ : ℝ≥0∞) ^ (k + 1) else 0)]
      · refine tsum_congr fun j => ?_
        rw [ite_eq_left (Nat.le_add_left _ _), ← pow_add]
        congr 1
        omega
      · intro k hk
        have hk' : k₀ ≤ k := by
          by_contra hcon
          exact hk (ite_eq_right hcon)
        exact ⟨k - k₀, by simp only; omega⟩
    calc _ ≤ ∑' k : ℕ, (if k₀ ≤ k then (2⁻¹ : ℝ≥0∞) ^ (k + 1) else 0) :=
          tsum_le_tsum hle
      _ = (2⁻¹ : ℝ≥0∞) ^ k₀ := by
          rw [hshift, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one,
            ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel (by simp) (by simp),
            mul_one]
      _ ≤ m := (Nat.find_spec h).le
  · have : ∀ k : ℕ, (if (2⁻¹ : ℝ≥0∞) ^ k < m then (2⁻¹ : ℝ≥0∞) ^ (k + 1) else 0) = 0 :=
      fun k => ite_eq_right fun hk => h ⟨k, hk⟩
    simp only [this, tsum_zero, zero_le]

theorem twoPowNeg_add_natCast (k : ℕ∞) (c : ℕ) :
    twoPowNeg (k + c) = twoPowNeg k * 2⁻¹ ^ c := by
  induction k using ENat.recTopCoe with
  | top => simp
  | coe n => rw [← Nat.cast_add, twoPowNeg_coe, twoPowNeg_coe, pow_add]

/-- Precomposing a lower semicomputable function with a computable map. -/
theorem LowerSemicomputable.comp {β γ : Type} [Primcodable β] [Primcodable γ] {f : γ → ℝ≥0∞}
    (hf : LowerSemicomputable f) {g : β → γ} (hg : Computable g) :
    LowerSemicomputable fun b => f (g b) := by
  obtain ⟨q, hq, hmono, hsup⟩ := hf
  exact ⟨fun b n => q (g b) n, hq.comp (hg.comp Computable.fst) Computable.snd,
    fun b => hmono (g b), fun b => hsup (g b)⟩

/-! ### Requests from a rational approximation -/

namespace Coding

/-- Stage `s` of the approximation `q` of `x` exceeds `2^{-k}`. -/
def exceeds (q : α → ℕ → ℕ × ℕ) (x : α) (k s : ℕ) : Bool :=
  decide ((q x s).2 < (q x s).1 * 2 ^ k)

/-- Stage `s` is the first at which the approximation `q` of `x` exceeds `2^{-k}` (for an
increasing approximation). -/
def issued (q : α → ℕ → ℕ × ℕ) (x : α) (k s : ℕ) : Bool :=
  exceeds q x k s && (s == 0 || !exceeds q x k (s - 1))

/-- The request stream of an approximation `q`: stage `⟨encode x, k, s⟩` requests a program of
length `k + 1` for `x` if `s` is the first stage at which `q x` exceeds `2^{-k}`. -/
def requests (q : α → ℕ → ℕ × ℕ) (n : ℕ) : Option (ℕ × α) :=
  (decode₂ α n.unpair.1).bind fun x =>
    bif issued q x n.unpair.2.unpair.1 n.unpair.2.unpair.2 then
      some (n.unpair.2.unpair.1 + 1, x)
    else none

omit [Primcodable α] in
theorem exceeds_iff {q : α → ℕ → ℕ × ℕ} {x : α} {k s : ℕ} :
    exceeds q x k s = true ↔ (2⁻¹ : ℝ≥0∞) ^ k < ((q x s).1 : ℝ≥0∞) / (q x s).2 := by
  rw [exceeds, decide_eq_true_iff,
    ENNReal.lt_div_iff_mul_lt (.inr (by simp)) (.inl (by simp)), ← ENNReal.inv_pow,
    mul_comm ((2 : ℝ≥0∞) ^ k)⁻¹, ← div_eq_mul_inv,
    ENNReal.div_lt_iff (.inl (by simp)) (.inl (by simp))]
  exact_mod_cast Iff.rfl

theorem computable_requests {q : α → ℕ → ℕ × ℕ} (hq : Computable₂ q) :
    Computable (requests q) := by
  have hpow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hex : Computable fun t : α × ℕ × ℕ => exceeds q t.1 t.2.1 t.2.2 := by
    have hQ : Computable fun t : α × ℕ × ℕ => q t.1 t.2.2 :=
      hq.comp Computable.fst (Computable.snd.comp Computable.snd)
    exact Primrec.nat_lt.decide.to_comp.comp (Computable.snd.comp hQ)
      (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hQ)
        (hpow.to_comp.comp (Computable.const 2) (Computable.fst.comp Computable.snd)))
  have hiss : Computable fun t : α × ℕ × ℕ => issued q t.1 t.2.1 t.2.2 :=
    Primrec.and.to_comp.comp hex (Primrec.or.to_comp.comp
      (Primrec.beq.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 0))
      (Primrec.not.to_comp.comp (hex.comp (Computable.pair Computable.fst
        (Computable.pair (Computable.fst.comp Computable.snd)
          (Primrec.nat_sub.to_comp.comp (Computable.snd.comp Computable.snd)
            (Computable.const 1)))))))
  have hk : Computable fun p : ℕ × α => p.1.unpair.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp
      (Computable.snd.comp (Computable.unpair.comp Computable.fst)))
  have hs : Computable fun p : ℕ × α => p.1.unpair.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp
      (Computable.snd.comp (Computable.unpair.comp Computable.fst)))
  exact Computable.option_bind
    (Primrec.decode₂.to_comp.comp (Computable.fst.comp Computable.unpair))
    (Computable.cond (hiss.comp (Computable.pair Computable.snd (Computable.pair hk hs)))
      (Computable.option_some.comp (Computable.pair (Computable.succ.comp hk) Computable.snd))
      (Computable.const none)).to₂

theorem requests_pair {q : α → ℕ → ℕ × ℕ} {x : α} {k s : ℕ} (h : issued q x k s = true) :
    requests q (Nat.pair (encode x) (Nat.pair k s)) = some (k + 1, x) := by
  simp [requests, h]

/-- The weight requested at stage `⟨a, k, s⟩`. -/
theorem reqWeight_lengths_requests (q : α → ℕ → ℕ × ℕ) (n : ℕ) :
    reqWeight (lengths (requests q) n) = (decode₂ α n.unpair.1).elim 0 fun x =>
      if issued q x n.unpair.2.unpair.1 n.unpair.2.unpair.2 = true then
        (2⁻¹ : ℝ≥0∞) ^ (n.unpair.2.unpair.1 + 1) else 0 := by
  rw [lengths, requests]
  rcases decode₂ α n.unpair.1 with - | x
  · rfl
  · rcases h : issued q x n.unpair.2.unpair.1 n.unpair.2.unpair.2 <;> simp [h]

section Approximation

variable {μ : α → ℝ≥0∞} {q : α → ℕ → ℕ × ℕ}
  (hmono : ∀ x, Monotone fun n => ((q x n).1 : ℝ≥0∞) / (q x n).2)
  (hsup : ∀ x, μ x = ⨆ n, ((q x n).1 : ℝ≥0∞) / (q x n).2)

include hmono in
omit [Primcodable α] in
theorem exceeds_mono {x : α} {k s s' : ℕ} (hss : s ≤ s') (h : exceeds q x k s = true) :
    exceeds q x k s' = true :=
  exceeds_iff.2 ((exceeds_iff.1 h).trans_le (hmono x hss))

include hmono in
omit [Primcodable α] in
/-- At most one stage issues the request `(k + 1, x)`. -/
theorem issued_unique {x : α} {k s s' : ℕ} (h : issued q x k s = true)
    (h' : issued q x k s' = true) : s = s' := by
  have key : ∀ {s s' : ℕ}, s < s' → issued q x k s = true → issued q x k s' = true → False := by
    intro s s' hlt h h'
    simp only [issued, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
      ← Bool.not_eq_true] at h h'
    rcases h'.2 with h0 | hn
    · omega
    · exact hn (exceeds_mono hmono (by omega) h.1)
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · exact (key hlt h h').elim
  · exact heq
  · exact (key hgt h' h).elim

include hsup in
omit [Primcodable α] in
theorem lt_of_exceeds {x : α} {k s : ℕ} (h : exceeds q x k s = true) : (2⁻¹ : ℝ≥0∞) ^ k < μ x :=
  (exceeds_iff.1 h).trans_le (by rw [hsup x]; exact le_iSup_iff.2 fun b hb => hb s)

include hsup in
omit [Primcodable α] in
/-- If `2^{-k} < μ x`, some stage issues the request `(k + 1, x)`. -/
theorem exists_issued {x : α} {k : ℕ} (h : (2⁻¹ : ℝ≥0∞) ^ k < μ x) :
    ∃ s, issued q x k s = true := by
  rw [hsup x, lt_iSup_iff] at h
  have h' : ∃ s, exceeds q x k s = true := h.imp fun s hs => exceeds_iff.2 hs
  classical
  refine ⟨Nat.find h', ?_⟩
  simp only [issued, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    ← Bool.not_eq_true]
  refine ⟨Nat.find_spec h', ?_⟩
  by_cases h0 : Nat.find h' = 0
  · exact .inl h0
  · exact .inr (Nat.find_min h' (by omega))

include hmono hsup in
/-- The requests for one `x` weigh at most `μ x`, so a semimeasure requests weight at most
`1`. -/
theorem tsum_reqWeight_requests_le :
    ∑' n, reqWeight (lengths (requests q) n) ≤ ∑' x, μ x := by
  have hx : ∀ (x : α) (k : ℕ), ∑' s : ℕ,
      (if issued q x k s = true then (2⁻¹ : ℝ≥0∞) ^ (k + 1) else 0) ≤
      if (2⁻¹ : ℝ≥0∞) ^ k < μ x then (2⁻¹ : ℝ≥0∞) ^ (k + 1) else 0 := by
    intro x k
    by_cases h : ∃ s, issued q x k s = true
    · obtain ⟨s₀, hs₀⟩ := h
      rw [tsum_eq_single s₀ fun s hs => ite_eq_right fun hi => hs (issued_unique hmono hi hs₀),
        ite_eq_left hs₀, ite_eq_left]
      refine lt_of_exceeds hsup (s := s₀) ?_
      simp only [issued, Bool.and_eq_true] at hs₀
      exact hs₀.1
    · have : ∀ s : ℕ, (if issued q x k s = true then (2⁻¹ : ℝ≥0∞) ^ (k + 1) else 0) = 0 :=
        fun s => ite_eq_right fun hs => h ⟨s, hs⟩
      simp only [this, tsum_zero, zero_le]
  calc ∑' n, reqWeight (lengths (requests q) n)
      = ∑' (a : ℕ) (k : ℕ) (s : ℕ), (decode₂ α a).elim 0 fun x =>
          if issued q x k s = true then (2⁻¹ : ℝ≥0∞) ^ (k + 1) else 0 := by
        simp only [reqWeight_lengths_requests]
        rw [tsum_unpair fun a m => (decode₂ α a).elim 0 fun x =>
          if issued q x m.unpair.1 m.unpair.2 = true then
            (2⁻¹ : ℝ≥0∞) ^ (m.unpair.1 + 1) else 0]
        exact tsum_congr fun a => tsum_unpair fun k s => (decode₂ α a).elim 0 fun x =>
          if issued q x k s = true then (2⁻¹ : ℝ≥0∞) ^ (k + 1) else 0
    _ ≤ ∑' a : ℕ, (decode₂ α a).elim 0 μ := by
        refine tsum_le_tsum fun a => ?_
        rcases decode₂ α a with - | x
        · simp
        · exact (tsum_le_tsum (hx x)).trans (tsum_ite_inv_two_pow_lt_le (μ x))
    _ = ∑' x, μ x := by
        rw [← (encode_injective (α := α)).tsum_eq (f := fun a : ℕ => (decode₂ α a).elim 0 μ)]
        · simp
        · intro a ha
          rcases h : decode₂ α a with - | x
          · simp [h] at ha
          · exact ⟨x, mem_decode₂.1 h⟩

end Approximation

end Coding

/-! ### The prefix machine of a semimeasure -/

namespace PrefixMachine

open Coding

/-- The prefix machine of a lower semicomputable `μ : α → ℝ≥0∞`: the Kraft–Chaitin machine of the
requests "a program of length `k + 1` for `x`", one for each `k` such that a rational lower
approximation of `μ x` is seen to exceed `2^{-k}`. -/
noncomputable def ofSemimeasure {μ : α → ℝ≥0∞} (hμ : LowerSemicomputable μ) : PrefixMachine α :=
  ofRequests (requests hμ.choose) (computable_requests hμ.choose_spec.1)

variable {μ : α → ℝ≥0∞} (hμ : LowerSemicomputable μ)

/-- **Coding theorem, program form.** On the machine of a lower semicomputable discrete
semimeasure `μ`, if `2^{-k} < μ x` then `x` has a program of length `k + 1`. -/
theorem KP_ofSemimeasure_le (hsum : ∑' x, μ x ≤ 1) {x : α} {k : ℕ}
    (h : (2⁻¹ : ℝ≥0∞) ^ k < μ x) : (ofSemimeasure hμ).KP x ≤ (k + 1 : ℕ) := by
  obtain ⟨-, hmono, hsup⟩ := hμ.choose_spec
  obtain ⟨s, hs⟩ := exists_issued hsup h
  exact KP_ofRequests_le _ ((tsum_reqWeight_requests_le hmono hsup).trans hsum)
    (requests_pair hs)

/-- **Coding theorem, weight form.** `μ x ≤ 4 * 2^{-KP x}` on the machine of a lower
semicomputable discrete semimeasure `μ`. -/
theorem le_twoPowNeg_KP_ofSemimeasure (hsum : ∑' x, μ x ≤ 1) (x : α) :
    μ x ≤ 4 * twoPowNeg ((ofSemimeasure hμ).KP x) := by
  by_contra hcon
  rw [not_le] at hcon
  have hμ1 : μ x ≤ 1 := (le_tsum μ x).trans hsum
  have h4 : (4 : ℝ≥0∞) * 2⁻¹ ^ 2 = 1 := by
    rw [← ENNReal.inv_pow]
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  induction hK : (ofSemimeasure hμ).KP x using ENat.recTopCoe with
  | top =>
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_two_pow_lt (pos_of_gt hcon).ne'
    have := KP_ofSemimeasure_le hμ hsum hk
    rw [hK] at this
    exact absurd this (by simp)
  | coe K =>
    rw [hK, twoPowNeg_coe] at hcon
    obtain hlt | ⟨j, rfl⟩ : K < 2 ∨ ∃ j, K = j + 2 := by
      rcases Nat.lt_or_ge K 2 with h | h
      · exact .inl h
      · exact .inr ⟨K - 2, by omega⟩
    · have : (1 : ℝ≥0∞) ≤ 4 * 2⁻¹ ^ K :=
        calc (1 : ℝ≥0∞) = 4 * 2⁻¹ ^ 2 := h4.symm
          _ ≤ 4 * 2⁻¹ ^ K :=
            mul_le_mul_right (pow_le_pow_right_of_le_one' (by norm_num) hlt.le) _
      exact absurd (hcon.trans_le hμ1) (not_lt.2 this)
    · rw [pow_add, mul_comm, mul_assoc, mul_comm _ (4 : ℝ≥0∞), h4, mul_one] at hcon
      have := KP_ofSemimeasure_le hμ hsum hcon
      rw [hK] at this
      have : j + 2 ≤ j + 1 := by exact_mod_cast this
      omega

/-! ### Letter probabilities of a monotone machine -/

theorem lowerSemicomputable_M_singleton (U : MonoMachine α) :
    LowerSemicomputable fun x : α => M U [x] :=
  (lowerSemicomputable_M U).comp (Computable.list_cons.comp Computable.id (Computable.const []))

theorem tsum_M_singleton_le_one (U : MonoMachine α) : ∑' x, M U [x] ≤ 1 := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have := sum_M_append_singleton_le U [] s
  simp only [List.nil_append] at this
  exact this.trans (M_le_one U [])

/-- **Prefix complexity is at most monotone letter complexity.** For every monotone machine `U`,
the prefix machine of `x ↦ M U [x]` has `KP x ≤ KU U x + 2`. -/
theorem KP_ofSemimeasure_M_le_KU (U : MonoMachine α) (x : α) :
    (ofSemimeasure (lowerSemicomputable_M_singleton U)).KP x ≤ KU U x + 2 := by
  induction hK : KU U x using ENat.recTopCoe with
  | top => simp
  | coe K =>
    have hle : twoPowNeg (KU U x) ≤ M U [x] := twoPowNeg_Km_le_M U [x]
    rw [hK, twoPowNeg_coe] at hle
    have hlt : (2⁻¹ : ℝ≥0∞) ^ (K + 1) < 2⁻¹ ^ K := by
      rw [← inv_two_pow_succ_add_self K]
      exact ENNReal.lt_add_right (by simp) (by simp)
    exact_mod_cast KP_ofSemimeasure_le (lowerSemicomputable_M_singleton U)
      (tsum_M_singleton_le_one U) (hlt.trans_le hle)

/-! ### Optimal prefix machines -/

/-- A prefix machine is *optimal* when its complexity is, up to an additive constant, at most
that of every prefix machine. -/
def Optimal (V : PrefixMachine α) : Prop :=
  ∀ W : PrefixMachine α, ∃ c : ℕ, ∀ x, V.KP x ≤ W.KP x + c

/-- **An optimal prefix machine exists**: the machine of the letter probabilities of a universal
monotone machine. -/
theorem optimal_ofSemimeasure_M {U : MonoMachine α} (hU : Universal U) :
    (ofSemimeasure (lowerSemicomputable_M_singleton U)).Optimal := by
  intro W
  obtain ⟨c, hc⟩ := hU.KU_le_KP W
  refine ⟨c + 2, fun x => (KP_ofSemimeasure_M_le_KU U x).trans ?_⟩
  rw [Nat.cast_add, ← add_assoc]
  exact add_le_add_left (hc x) _

theorem exists_optimal (α : Type) [Primcodable α] : ∃ V : PrefixMachine α, V.Optimal :=
  ⟨_, optimal_ofSemimeasure_M (universalMachine_universal α)⟩

namespace Optimal

variable {V : PrefixMachine α}

/-- **Prefix complexity is at most monotone letter complexity**, for an optimal prefix machine
and every monotone machine, up to an additive constant. -/
theorem KP_le_KU (hV : V.Optimal) (U : MonoMachine α) : ∃ c : ℕ, ∀ x, V.KP x ≤ KU U x + c := by
  obtain ⟨c, hc⟩ := hV (ofSemimeasure (lowerSemicomputable_M_singleton U))
  refine ⟨2 + c, fun x => (hc x).trans ?_⟩
  rw [Nat.cast_add, ← add_assoc]
  exact add_le_add_left (KP_ofSemimeasure_M_le_KU U x) _

/-- **Coding theorem.** An optimal prefix machine `V` assigns every lower semicomputable discrete
semimeasure `μ` short programs: `μ x ≤ 2 ^ c * 2^{-V.KP x}`. -/
theorem le_twoPowNeg_KP (hV : V.Optimal) (hμ : LowerSemicomputable μ) (hsum : ∑' x, μ x ≤ 1) :
    ∃ c : ℕ, ∀ x, μ x ≤ 2 ^ c * twoPowNeg (V.KP x) := by
  obtain ⟨c, hc⟩ := hV (ofSemimeasure hμ)
  refine ⟨c + 2, fun x => (le_twoPowNeg_KP_ofSemimeasure hμ hsum x).trans ?_⟩
  have h1 : twoPowNeg ((ofSemimeasure hμ).KP x) * 2⁻¹ ^ c ≤ twoPowNeg (V.KP x) := by
    rw [← twoPowNeg_add_natCast]
    exact twoPowNeg_antitone (hc x)
  have h2 : twoPowNeg ((ofSemimeasure hμ).KP x) =
      2 ^ c * (twoPowNeg ((ofSemimeasure hμ).KP x) * 2⁻¹ ^ c) := by
    rw [mul_comm, mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by simp) (by simp), one_pow,
      mul_one]
  calc 4 * twoPowNeg ((ofSemimeasure hμ).KP x)
      = 2 ^ (c + 2) * (twoPowNeg ((ofSemimeasure hμ).KP x) * 2⁻¹ ^ c) := by
        rw [pow_add, mul_comm ((2 : ℝ≥0∞) ^ c), mul_assoc, ← h2]
        norm_num
    _ ≤ 2 ^ (c + 2) * twoPowNeg (V.KP x) := mul_le_mul_right h1 _

/-- An optimal prefix machine has a program for every output. -/
theorem KP_lt_top (hV : V.Optimal) (x : α) : V.KP x < ⊤ := by
  obtain ⟨c, hc⟩ := hV (pure x)
  refine (hc x).trans_lt ?_
  rw [KP_pure, zero_add]
  exact ENat.natCast_lt_top c

end Optimal

/-- **Kraft's inequality** for prefix complexity. -/
theorem tsum_twoPowNeg_KP_le_one (V : PrefixMachine α) : ∑' x, twoPowNeg (V.KP x) ≤ 1 :=
  (tsum_le_tsum fun x => twoPowNeg_antitone (V.KU_toMono_le x)).trans
    (tsum_twoPowNeg_KU_le_one V.toMono)

end PrefixMachine

/-! ### Monotone complexity and prefix complexity agree -/

/-- **`KU` and prefix complexity agree up to an additive constant**, for a universal monotone
machine `U` and an optimal prefix machine `V`. -/
theorem Universal.KP_le_KU_and_KU_le_KP {U : MonoMachine α} (hU : Universal U)
    {V : PrefixMachine α} (hV : V.Optimal) :
    ∃ c : ℕ, ∀ x, V.KP x ≤ KU U x + c ∧ KU U x ≤ V.KP x + c := by
  obtain ⟨c₁, h₁⟩ := hV.KP_le_KU U
  obtain ⟨c₂, h₂⟩ := hU.KU_le_KP V
  refine ⟨max c₁ c₂, fun x => ⟨(h₁ x).trans ?_, (h₂ x).trans ?_⟩⟩
  · exact add_le_add_right (by exact_mod_cast le_max_left c₁ c₂) _
  · exact add_le_add_right (by exact_mod_cast le_max_right c₁ c₂) _

/-- **Coding theorem for letter probabilities.** For a universal monotone machine `U` and an
optimal prefix machine `V`, the probability that `U` starts its output with `x` is `2^{-V.KP x}`
up to a constant factor. -/
theorem Universal.twoPowNeg_KP_le_M_and_M_le {U : MonoMachine α} (hU : Universal U)
    {V : PrefixMachine α} (hV : V.Optimal) :
    ∃ c : ℕ, ∀ x, twoPowNeg (V.KP x + c) ≤ M U [x] ∧ M U [x] ≤ 2 ^ c * twoPowNeg (V.KP x) := by
  obtain ⟨c₁, h₁⟩ := hU.KU_le_KP V
  obtain ⟨c₂, h₂⟩ := hV.le_twoPowNeg_KP (PrefixMachine.lowerSemicomputable_M_singleton U)
    (PrefixMachine.tsum_M_singleton_le_one U)
  refine ⟨max c₁ c₂, fun x => ⟨?_, (h₂ x).trans ?_⟩⟩
  · refine (twoPowNeg_antitone ((h₁ x).trans ?_)).trans (twoPowNeg_Km_le_M U [x])
    exact add_le_add_right (by exact_mod_cast le_max_left c₁ c₂) _
  · exact mul_le_mul_left (pow_le_pow_right₀ (by norm_num) (le_max_right c₁ c₂)) _

/-! ### Instances -/

/-- The hypotheses of the coding theorem hold for the letter probabilities of the reference
universal machine, and an optimal prefix machine exists, so the two-sided bound is not vacuous. -/
example (α : Type) [Primcodable α] : ∃ (V : PrefixMachine α) (c : ℕ), ∀ x,
    twoPowNeg (V.KP x + c) ≤ M (universalMachine α) [x] ∧
      M (universalMachine α) [x] ≤ 2 ^ c * twoPowNeg (V.KP x) := by
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal α
  exact ⟨V, (universalMachine_universal α).twoPowNeg_KP_le_M_and_M_le hV⟩

/-- The hypothesis `∑' x, μ x ≤ 1` of the coding theorem cannot be dropped: by Kraft's inequality
no prefix machine gives the constant function `1` on `ℕ` programs of bounded length. -/
example : ¬∃ (V : PrefixMachine ℕ) (c : ℕ), ∀ x, (1 : ℝ≥0∞) ≤ 2 ^ c * twoPowNeg (V.KP x) := by
  rintro ⟨V, c, h⟩
  have hle : ∑' _ : ℕ, ((2 : ℝ≥0∞) ^ c)⁻¹ ≤ ∑' x, twoPowNeg (V.KP x) :=
    tsum_le_tsum fun x => by
      rw [ENNReal.inv_le_iff_le_mul (by simp) (by simp)]
      exact h x
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (by simp)] at hle
  exact absurd (hle.trans V.tsum_twoPowNeg_KP_le_one) (by simp)

/-- Optimality is a real restriction: the one-program machine `pure false` has no program for
`true`, so it is not optimal. -/
example : ¬(PrefixMachine.pure false).Optimal := by
  intro h
  have hlt := h.KP_lt_top true
  have htop : (PrefixMachine.pure false).KP true = ⊤ := by
    rw [PrefixMachine.KP]
    convert sInf_empty
    rw [Set.image_eq_empty]
    ext q
    simp [PrefixMachine.pure]
  exact absurd hlt (by rw [htop]; simp)

end SOA.Solomonoff

#print axioms SOA.Solomonoff.PrefixMachine.KP_ofSemimeasure_le
#print axioms SOA.Solomonoff.PrefixMachine.le_twoPowNeg_KP_ofSemimeasure
#print axioms SOA.Solomonoff.PrefixMachine.exists_optimal
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.le_twoPowNeg_KP
#print axioms SOA.Solomonoff.Universal.KP_le_KU_and_KU_le_KP
#print axioms SOA.Solomonoff.Universal.twoPowNeg_KP_le_M_and_M_le
