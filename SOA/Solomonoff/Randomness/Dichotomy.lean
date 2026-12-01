import SOA.Solomonoff.Randomness.LevinSchnorr

/-!
# The dichotomy for monotone complexity

For the fair coin, the Levin–Schnorr theorem in its monotone form has no middle ground: along a
Martin-Löf random sequence `Km (ω₁…ₙ) = n + O(1)`, and along a sequence that is not random
`n - Km (ω₁…ₙ) → ∞` (not merely `sup = ∞`).

## Main results

* `PrefixMachine.thenCopy`: the monotone machine that reads a prefix program, writes its output
  and then copies its input; `PrefixMachine.Km_thenCopy_le`.
* `MLTest.exists_forall_Km_take_add_le`: the coding half for monotone complexity, valid from some
  position on.
* `eventually_Km_take_add_le`: if `ω` is not random then, for every `n`, eventually
  `Km (ω₁…ₖ) + n ≤ k`.
* `eventually_two_pow_mul_le_M_take`: the same for the a priori probability,
  `2ⁿ * 2⁻ᵏ ≤ M (ω₁…ₖ)` eventually.
* `isMLRandom_and_or_eventually`: the dichotomy.

## References

* A. Shen, V. A. Uspensky, N. Vereshchagin, *Kolmogorov Complexity and Algorithmic Randomness*,
  Mathematical Surveys and Monographs 220, AMS (2017), §5.6, Theorem 93.

## Fidelity

* **Source.** Theorem 93: "If a sequence `ω` is not random with respect to measure `μ`, then
  the difference `-log p(x) - KM(x)` for prefixes `x` (of `ω`) is not only unbounded but also
  tends to infinity", for a computable measure `μ`, introduced by "the use of the monotone
  complexity allows us to strengthen the Levin–Schnorr theorem".
* **Proved.** The theorem for the fair coin, where `-log p(x) = |x|`, and for `Km U` with `U`
  universal; the consequence for `M U` follows from `2^{-Km} ≤ M`. The proof is the source's:
  a word in the cover has a short prefix-free description, and every extension of it is described
  by that description followed by the extension itself.
* **Not proved.** The general computable `μ`, which needs the extension to be coded
  arithmetically against `μ` instead of literally.
* **Negative test.** No such strengthening holds for prefix complexity (the source: "if we use
  prefix complexity, the difference in the Levin–Schnorr theorem can become negative"), and
  none is claimed. Both branches of the dichotomy occur: `exists_isMLRandom_tapeMeasure`,
  `not_isMLRandom_const`.
-/

open MeasureTheory Set Filter InformationTheory Encodable
open scoped ENNReal

namespace SOA.Solomonoff

/-! ### A prefix program followed by a literal copy -/

namespace PrefixMachine

variable (V : PrefixMachine (List Bool))

/-- Read a program of `V`, write its output, then copy the rest of the input. -/
noncomputable def thenCopyRun (p : List Bool) : List Bool :=
  (V.cand p (V.idx p)).elim [] fun y => y ++ p.drop (V.idx p)

theorem thenCopyRun_of_cand {p : List Bool} {j : ℕ} {y : List Bool} (hj : j ≤ p.length)
    (h : V.cand p j = some y) : V.thenCopyRun p = y ++ p.drop j := by
  have hs : (V.cand p (V.idx p)).isSome := Nat.findGreatest_spec (P := fun j =>
    (V.cand p j).isSome) hj (by simp [h])
  obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 hs
  have hidx : V.idx p = j := V.cand_unique (Nat.findGreatest_le _) hj hy' h
  rw [thenCopyRun, hidx, h]
  rfl

theorem thenCopyRun_mono (p p' : List Bool) (hpp : p <+: p') :
    V.thenCopyRun p <+: V.thenCopyRun p' := by
  rcases h : V.cand p (V.idx p) with - | y
  · rw [thenCopyRun, h]; exact List.nil_prefix
  · have hj : V.idx p ≤ p.length := Nat.findGreatest_le _
    rw [V.thenCopyRun_of_cand hj h,
      V.thenCopyRun_of_cand (hj.trans hpp.length_le) (V.cand_mono hj hpp h)]
    obtain ⟨t, rfl⟩ := hpp
    rw [List.drop_append_of_le_length hj, ← List.append_assoc]
    exact List.prefix_append _ _

theorem thenCopyRun_primrec : Primrec V.thenCopyRun := by
  have hidx : Primrec V.idx :=
    Primrec.nat_findGreatest Primrec.list_length
      (Primrec.primrecPred ((Primrec.option_isSome.comp V.cand_primrec).of_eq fun _ => by simp))
  refine (Primrec.option_casesOn (V.cand_primrec.comp (Primrec.id.pair hidx)) (Primrec.const [])
    (Primrec.list_append.comp Primrec.snd
      (Primrec.list_drop.comp (hidx.comp Primrec.fst) Primrec.fst)).to₂).of_eq fun p => ?_
  rw [thenCopyRun]
  dsimp only [id]
  rcases V.cand p (V.idx p) <;> rfl

/-- The monotone machine that reads a program of `V`, writes its output and then copies its
input. -/
noncomputable def thenCopy : MonoMachine Bool where
  run := V.thenCopyRun
  mono := V.thenCopyRun_mono
  comp := V.thenCopyRun_primrec.to_comp

/-- A program for `x` followed by `z` is a cylinder program for `x ++ z`. -/
theorem describes_thenCopy {q x : List Bool} (h : x ∈ V.run q) (z : List Bool) :
    Describes V.thenCopy (q ++ z) (x ++ z) := by
  intro ω hω
  have hmem : encode x ∈ Nat.Partrec.Code.eval V.code (encode q) := by
    rw [eval_code]; exact Part.mem_map _ h
  obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.1 hmem
  rw [List.length_append] at hω
  set N := max s (q.length + z.length) with hN
  refine ⟨N, ?_⟩
  have hpl : (ω.take N).length = N := Tape.length_take _ _
  have hqz : (ω.take N).take (q.length + z.length) = q ++ z := by
    rw [Tape.take_take _ (le_max_right _ _), hω]
  have htake : (ω.take N).take q.length = q := by
    have := congrArg (List.take q.length) hqz
    rwa [List.take_take, min_eq_left (Nat.le_add_right _ _), List.take_left' rfl] at this
  have hc : V.cand (ω.take N) q.length = some x := by
    rw [cand, hpl, htake, Option.bind_eq_some_iff]
    exact ⟨_, Nat.Partrec.Code.evaln_mono (le_max_left _ _) hs, encodek _⟩
  have hqN : q.length ≤ N := (Nat.le_add_right _ _).trans (le_max_right _ _)
  change x ++ z <+: V.thenCopyRun _
  rw [V.thenCopyRun_of_cand (by rw [hpl]; exact hqN) hc]
  refine (List.prefix_append_right_inj x).2 ?_
  have hz : ((ω.take N).drop q.length).take z.length = z := by
    rw [List.take_drop, hqz, List.drop_left' rfl]
  rw [← hz]
  exact List.take_prefix _ _

theorem Km_thenCopy_le {q x : List Bool} (h : x ∈ V.run q) (z : List Bool) :
    Km V.thenCopy (x ++ z) ≤ ((q.length + z.length : ℕ) : ℕ∞) := by
  have := Km_le_of_describes (V.describes_thenCopy h z)
  rwa [List.length_append] at this

end PrefixMachine

/-! ### Non-random sequences have unbounded deficiency, eventually -/

theorem add_le_of_two_pow_mul_le {n L c : ℕ} {k : ℕ∞}
    (h : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ L ≤ 2 ^ c * twoPowNeg k) : k + n ≤ L + c := by
  induction k using ENat.recTopCoe with
  | top => simp [twoPowNeg_top] at h
  | coe j =>
    rw [twoPowNeg_coe] at h
    have hcancel : ∀ x : ℝ≥0∞, 2⁻¹ ^ n * (2 ^ n * x) = x := fun x => by
      rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by simp) (by simp), one_pow, one_mul]
    have h' := mul_le_mul_right h ((2⁻¹ : ℝ≥0∞) ^ n)
    rw [hcancel, mul_left_comm, ← pow_add, add_comm n j] at h'
    have := (twoPowNeg_le_two_pow_mul_iff (k := (L : ℕ∞)) (c := c) (n := j + n)).1
      (by rwa [twoPowNeg_coe])
    exact_mod_cast this

variable {U : MonoMachine Bool} {ω : Tape}

/-- **The coding half for monotone complexity, with a tail.** For every Martin-Löf test for the
fair coin there is a constant `d` such that every sequence `ω` failing the test has, for each `n`,
a position from which on `Km (ω₁…ₖ) ≤ k - n + d`. -/
theorem MLTest.exists_forall_Km_take_add_le (T : MLTest tapeMeasure) (hU : Universal U) :
    ∃ d : ℕ, ∀ ω ∈ T.failSet, ∀ n : ℕ, ∃ k₀, ∀ k, k₀ ≤ k →
      Km U (ω.take k) + n ≤ ((k + d : ℕ) : ℕ∞) := by
  have hlsc := T.lowerSemicomputable_weight isComputableMeasure_tapeMeasure.lower
  set W := (PrefixMachine.ofSemimeasure hlsc).bind
    ((Prod.snd : ℕ × List Bool → List Bool) : ℕ × List Bool →. List Bool) Computable.snd with hW
  obtain ⟨c, hc⟩ := hU.Km_le W.thenCopy
  refine ⟨c + 2, fun ω hω n => ?_⟩
  have hmem : ω ∈ cover {τ | T.minHit (2 * n + 1) τ = true} := by
    rw [T.cover_minHit]; exact T.mem_failSet.1 hω _
  obtain ⟨τ, hτ, hωτ⟩ := mem_cover.1 hmem
  have hw : T.weight (n, τ) = 2 ^ n * 2⁻¹ ^ τ.length := by
    have : T.minHit (2 * n + 1) τ = true := hτ
    simp [MLTest.weight, this, tapeMeasure_cyl]
  have h1 := PrefixMachine.le_twoPowNeg_KP_ofSemimeasure hlsc T.tsum_weight_le_one (n, τ)
  rw [hw, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num] at h1
  have h2 : W.KP τ + n ≤ τ.length + (2 : ℕ) :=
    (add_le_add_left ((PrefixMachine.ofSemimeasure hlsc).KP_bind_le Computable.snd
      (Part.mem_some _)) _).trans (add_le_of_two_pow_mul_le h1)
  have hfin : W.KP τ ≠ ⊤ := by
    intro htop
    rw [htop] at h2
    simp at h2
  obtain ⟨q, hq, hql⟩ := W.exists_eq_KP hfin
  rw [← hql] at h2
  have h2' : q.length + n ≤ τ.length + 2 := by exact_mod_cast h2
  refine ⟨τ.length, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Tape.take_add, hωτ]
  have h3 := (hc (τ ++ (Tape.shift τ.length ω).take m)).trans
    (add_le_add_left (W.Km_thenCopy_le hq _) _)
  rw [Tape.length_take] at h3
  calc Km U (τ ++ (Tape.shift τ.length ω).take m) + n
      ≤ ((q.length + m : ℕ) : ℕ∞) + c + n := add_le_add_left h3 _
    _ ≤ ((τ.length + m + (c + 2) : ℕ) : ℕ∞) := by
        have : q.length + m + c + n ≤ τ.length + m + (c + 2) := by omega
        exact_mod_cast this

/-- **Non-random sequences are eventually compressible by any amount** (monotone complexity;
Shen–Uspensky–Vereshchagin, Theorem 93, for the fair coin). If `ω` is not Martin-Löf random then
`k - Km (ω₁…ₖ) → ∞`. -/
theorem eventually_Km_take_add_le (hU : Universal U) (h : ¬IsMLRandom tapeMeasure ω) (n : ℕ) :
    ∀ᶠ k in atTop, Km U (ω.take k) + n ≤ k := by
  rw [IsMLRandom] at h
  push Not at h
  obtain ⟨T, hT⟩ := h
  obtain ⟨d, hd⟩ := T.exists_forall_Km_take_add_le hU
  obtain ⟨k₀, hk₀⟩ := hd ω hT (n + d)
  refine eventually_atTop.2 ⟨k₀, fun k hk => ?_⟩
  have := hk₀ k hk
  rw [Nat.cast_add, Nat.cast_add, ← add_assoc] at this
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top d)).1 this

/-- The same for the a priori probability: if `ω` is not random then
`M (ω₁…ₖ) / 2⁻ᵏ → ∞`. -/
theorem eventually_two_pow_mul_le_M_take (hU : Universal U) (h : ¬IsMLRandom tapeMeasure ω)
    (n : ℕ) : ∀ᶠ k in atTop, 2 ^ n * 2⁻¹ ^ k ≤ M U (ω.take k) := by
  filter_upwards [eventually_Km_take_add_le hU h n] with k hk
  calc (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ k = 2 ^ n * twoPowNeg (k : ℕ∞) := by rw [twoPowNeg_coe]
    _ ≤ 2 ^ n * twoPowNeg (Km U (ω.take k) + n) := mul_le_mul_right (twoPowNeg_antitone hk) _
    _ = twoPowNeg (Km U (ω.take k)) := two_pow_mul_twoPowNeg_add _ _
    _ ≤ M U (ω.take k) := twoPowNeg_Km_le_M U _

/-- **Dichotomy for monotone complexity** (fair coin). Either `ω` is Martin-Löf random and
`Km (ω₁…ₙ) = n + O(1)`, or `ω` is not random and `n - Km (ω₁…ₙ) → ∞`. There is nothing in
between. -/
theorem isMLRandom_and_or_eventually (hU : Universal U) (ω : Tape) :
    (IsMLRandom tapeMeasure ω ∧
        ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ Km U (ω.take n) + c ∧ Km U (ω.take n) ≤ n + c) ∨
      (¬IsMLRandom tapeMeasure ω ∧ ∀ n : ℕ, ∀ᶠ k in atTop, Km U (ω.take k) + n ≤ k) := by
  by_cases h : IsMLRandom tapeMeasure ω
  · exact .inl ⟨h, (isMLRandom_iff_Km_two_sided hU).1 h⟩
  · exact .inr ⟨h, eventually_Km_take_add_le hU h⟩

end SOA.Solomonoff

#print axioms SOA.Solomonoff.eventually_Km_take_add_le
#print axioms SOA.Solomonoff.isMLRandom_and_or_eventually
