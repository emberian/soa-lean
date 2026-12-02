import SOA.Solomonoff.Search.CodeSpace
import SOA.Bounded.Dist
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

/-!
# Time-Bounded MDL, Epiplexity, PRGs, and One-Way Permutations

This module formalizes computationally bounded information theory on real step-counted partial
recursive programs (`Nat.Partrec.Code.evaln`), following Finzi, Qiu, Jiang, Izmailov, Kolter, and
Wilson (*From Entropy to Epiplexity: Rethinking Information for Computationally Bounded
Intelligence*, arXiv:2601.03220, 2026). The models use the Polish code program space
(`SOA.Solomonoff.Search.CodeSpace`) and finite distributions with information measured in bits
(`SOA.Bounded.Dist`).

## Main definitions

* `TimeBudget`, `runTape`, `IsTimeModel`: step- and `evaln`-fuel-bounded probabilistic models over
  `BitVec n` supporting both normalized dyadic probability evaluation and exact coin-tape sampling
  (`2601.03220`, Definition 7).
* `mdlScore`, `mdlT`, `epiplexity`, `timeEntropy`: two-part time-bounded MDL, epiplexity `S_T(X)`,
  and time-bounded entropy `H_T(X)` (`2601.03220`, Definition 8), with proven existence of the
  lexicographic MDL minimizer (`exists_mdlMinimizer`).
* `heavySet`, `IsTapePRG`: heavy-set distinguishers (`2601.03220`, Definition 21) and
  step-bounded pseudorandom generators.
* `IsCondTimeModel`, `condEpiplexity`, `condTimeEntropy`, `IsOWP`: conditional time-bounded
  information (`2601.03220`, Definition 11) and one-way permutations.

## Main results

* `epiplexity_add_timeEntropy_le`, `le_timeEntropy_uniform`, `timeEntropy_uniform_le`,
  `epiplexity_uniform_le` (and `timeEntropy_uniform_bounds`):
  **Lemmas 15 & 16** of `2601.03220` (`S_T(X) + H_T(X) ≤ n + c`, `n ≤ H_T(U_n) ≤ n + c`,
  `S_T(U_n) ≤ c`), proved via an explicit constant-size `Code` implementing `U_n`.
* `prob_heavySet_ge_half`, `uniform_heavySet_le`: **Lemmas 22 & 23** of `2601.03220`.
* `timeEntropy_prg_gt`, `timeEntropy_prg_sub_uniform_gt`, `epiplexity_prg_lt`:
  **Theorems 9, 12, 17, 18, and 19** of `2601.03220` — deterministic PRGs strictly create
  time-bounded entropy (`H_T(G(U_k)) - H_T(U_k) > n - k - n ε - c`) while keeping epiplexity
  `O(1)` (`S_T(G(U_k)) < c + n ε`).
* `isTapePRG_parityPRG`, `not_isTapePRG_parityPRG_four`: **unconditional non-vacuity and
  sharpness** — the 3-bit parity generator `BitVec 2 → BitVec 3` is an exact `(evalSteps = 3,
  ε = 0)`-PRG against all `Code.evaln` distinguishers (at most 2 adaptive bit queries), while 1
  additional step (`evalSteps = 4`) breaks it with advantage `1 / 2`.
* The Hadamard generator stretches `k` bits to `2^k - 1` bits. Its exact two-bit marginals
  yield arbitrarily large entropy increases at a common budget for seed and output
  (`exists_sameBudget_timeEntropy_creation`). The first three coordinates give a four-step
  distinguisher with advantage `1/2` (`not_isTapePRG_hadamardPRG_four`).
* `owp_breaks_symmetry_of_information`, `owp_violates_bayes`: **Theorem 25 & Corollary 26** of
  `2601.03220` — one-way permutations break time-bounded symmetry of information and force every
  forward-accurate bidirectional model to violate Bayes' rule.

## References

* M. Finzi, S. Qiu, Y. Jiang, P. Izmailov, J. Z. Kolter, A. G. Wilson, *From Entropy to
  Epiplexity: Rethinking Information for Computationally Bounded Intelligence*, arXiv:2601.03220v2
  (2026), §§2–5, Appendices A.1–A.6.
-/

namespace SOA.Bounded

open Finset Real Encodable Denumerable InformationTheory
open Nat.Partrec (Code)
open SOA.Solomonoff SOA.Solomonoff.Search

/-! ### 1. Step-counted query-and-emit execution on `Nat.Partrec.Code.evaln` -/

/-- Resource budget `(evalSteps, sampleSteps, fuel)` for time-bounded probabilistic models on
`Nat.Partrec.Code.evaln`. -/
structure TimeBudget where
  evalSteps : ℕ
  sampleSteps : ℕ
  fuel : ℕ
  deriving DecidableEq

namespace TimeBudget

/-- Single-parameter time budget `(T, T, T)`. -/
def uniform (T : ℕ) : TimeBudget := ⟨T, T, T⟩

instance : LE TimeBudget where
  le b₁ b₂ := b₁.evalSteps ≤ b₂.evalSteps ∧ b₁.sampleSteps ≤ b₂.sampleSteps ∧ b₁.fuel ≤ b₂.fuel

theorem le_refl (b : TimeBudget) : b ≤ b := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem le_trans {b₁ b₂ b₃ : TimeBudget} (h₁₂ : b₁ ≤ b₂) (h₂₃ : b₂ ≤ b₃) : b₁ ≤ b₃ :=
  ⟨Nat.le_trans h₁₂.1 h₂₃.1, Nat.le_trans h₁₂.2.1 h₂₃.2.1, Nat.le_trans h₁₂.2.2 h₂₃.2.2⟩

end TimeBudget

/-- Read-only bit-tape representation of `x : BitVec n` (`false` out of bounds). -/
def wordTape {n : ℕ} (x : BitVec n) (i : ℕ) : Bool :=
  if i < n then x.getLsbD i else false

/-- Tape-machine output command: halt returning `res` (`tag = 0`). -/
def tapeHalt (res : ℕ) : ℕ := Nat.pair 0 res

/-- Tape-machine output command: query bit `idx` and pass continuation `next` (`tag = 4 * idx + 1`). -/
def tapeQuery (idx next : ℕ) : ℕ := Nat.pair (4 * idx + 1) next

/-- Emit one bit and continue at the given register. -/
def tapeEmit (bit : Bool) (next : ℕ) : ℕ := Nat.pair (2 + bit.toNat) next

/-- Initial register tag for probability evaluation. -/
abbrev evalMode : ℕ := 2
/-- Register tag for sampling from the coin tape. -/
abbrev sampleMode : ℕ := 3

/-- Execute `c : Code` for up to `steps` rounds, each bounded by `Code.evaln fuel`, interacting
with bit-tape `tape : ℕ → Bool` and output bit accumulator `acc : List Bool`:
* `out.unpair.1 % 4 = 0`: halt and return `(acc, out.unpair.2)`;
* `out.unpair.1 % 4 = 1`: query `tape (out.unpair.1 / 4)` and pass `Nat.pair bit out.unpair.2`;
* `out.unpair.1 % 4 = 2`: append `false` to `acc` and continue at `out.unpair.2`;
* `out.unpair.1 % 4 = 3`: append `true` to `acc` and continue at `out.unpair.2`. -/
def runTape : ℕ → ℕ → Code → (ℕ → Bool) → ℕ → List Bool → Option (List Bool × ℕ)
  | 0, _, _, _, _, _ => none
  | s + 1, fuel, c, tape, reg, acc =>
    match Code.evaln fuel c reg with
    | none => none
    | some out =>
      let tag := out.unpair.1
      let next := out.unpair.2
      if tag % 4 = 0 then
        some (acc, next)
      else if tag % 4 = 1 then
        runTape s fuel c tape (Nat.pair (tape (tag / 4)).toNat next) acc
      else if tag % 4 = 2 then
        runTape s fuel c tape next (acc ++ [false])
      else
        runTape s fuel c tape next (acc ++ [true])

/-- `runTape` is monotone in both round count `steps` and `Code.evaln` fuel. -/
theorem runTape_mono {s₁ s₂ f₁ f₂ : ℕ} {c : Code} {tape : ℕ → Bool} {reg : ℕ} {acc : List Bool}
    {res : List Bool × ℕ} (hs : s₁ ≤ s₂) (hf : f₁ ≤ f₂)
    (h : runTape s₁ f₁ c tape reg acc = some res) :
    runTape s₂ f₂ c tape reg acc = some res := by
  induction s₁ generalizing s₂ reg acc with
  | zero => simp [runTape] at h
  | succ s₁ ih =>
    obtain ⟨s₂', rfl⟩ : ∃ s₂', s₂ = s₂' + 1 := ⟨s₂ - 1, by omega⟩
    have hs' : s₁ ≤ s₂' := by omega
    simp only [runTape] at h ⊢
    rcases hev : Code.evaln f₁ c reg with _ | out
    · rw [hev] at h; simp at h
    · rw [hev] at h
      have hev₂ : Code.evaln f₂ c reg = some out := Code.evaln_mono hf hev
      rw [hev₂]
      dsimp only at h ⊢
      split_ifs at h ⊢
      · exact h
      · exact ih hs' h
      · exact ih hs' h
      · exact ih hs' h

/-- Convert a `List Bool` of length `n` into a `BitVec n` (`i`-th LSB is `l.getD i false`). -/
def listToBitVec (n : ℕ) (l : List Bool) : BitVec n :=
  (BitVec.ofBoolListLE ((List.range n).map fun i => l.getD i false)).cast (by simp)

theorem getLsbD_listToBitVec {n : ℕ} (l : List Bool) {i : ℕ} (hi : i < n) :
    (listToBitVec n l).getLsbD i = l.getD i false := by
  have hlen : i < ((List.range n).map fun j => l.getD j false).length := by simp [hi]
  rw [listToBitVec, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp

theorem listToBitVec_wordTape {n : ℕ} (x : BitVec n) :
    listToBitVec n ((List.range n).map (wordTape x)) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_listToBitVec _ hi]
  simp [List.getD_eq_getElem?_getD, hi, wordTape]

/-- Dyadic probability output of `c` on `x : BitVec n` under budget `b` (`0` if non-halting). -/
noncomputable def modelProb (b : TimeBudget) (n : ℕ) (c : Code) (x : BitVec n) : ℝ :=
  match runTape b.evalSteps b.fuel c (wordTape x) (Nat.pair evalMode n) [] with
  | none => 0
  | some (_, out) => (out.unpair.1 : ℝ) / (2 : ℝ) ^ out.unpair.2

/-- Sampled `n`-bit output of `c` on coin string `u : BitVec m` under budget `b`. -/
def modelSample (b : TimeBudget) (n : ℕ) {m : ℕ} (c : Code) (u : BitVec m) : Option (BitVec n) :=
  match runTape b.sampleSteps b.fuel c (wordTape u) (Nat.pair sampleMode (Nat.pair 0 n)) [] with
  | none => none
  | some (bits, _) => if bits.length = n then some (listToBitVec n bits) else none

/-- **`T`-time probabilistic model (`2601.03220`, Definition 7)** on `BitVec n`:
1. On every `x : BitVec n`, `c` halts within `(b.evalSteps, b.fuel)` outputting a dyadic
   probability `modelProb b n c x ≥ 0` with `∑ x, modelProb b n c x = 1`;
2. For some coin count `m ≤ b.sampleSteps`, `c` halts within `(b.sampleSteps, b.fuel)` on every
   `u : BitVec m` producing `y : BitVec n` whose exact pushforward under uniform `u ~ U_m` equals
   `modelProb b n c`. -/
structure IsTimeModel (b : TimeBudget) (n : ℕ) (c : Code) : Prop where
  eval_halts : ∀ x : BitVec n, (runTape b.evalSteps b.fuel c (wordTape x) (Nat.pair evalMode n) []).isSome
  sum_eq_one : ∑ x : BitVec n, modelProb b n c x = 1
  sampler : ∃ m ≤ b.sampleSteps,
    (∀ u : BitVec m, (modelSample b n c u).isSome) ∧
    ∀ x : BitVec n,
      (((univ.filter fun u : BitVec m => modelSample b n c u = some x).card : ℝ) /
        (2 : ℝ) ^ m) = modelProb b n c x

theorem modelProb_nonneg (b : TimeBudget) (n : ℕ) (c : Code) (x : BitVec n) :
    0 ≤ modelProb b n c x := by
  unfold modelProb
  rcases runTape b.evalSteps b.fuel c (wordTape x) (Nat.pair evalMode n) [] with _ | ⟨_, out⟩
  · exact le_rfl
  · dsimp only; positivity

theorem modelProb_le_one {b : TimeBudget} {n : ℕ} {c : Code} (h : IsTimeModel b n c)
    (x : BitVec n) : modelProb b n c x ≤ 1 := by
  rw [← h.sum_eq_one]
  exact Finset.single_le_sum (fun y _ => modelProb_nonneg b n c y) (Finset.mem_univ x)

theorem IsTimeModel.modelProb_eq_of_le {b₁ b₂ : TimeBudget} {n : ℕ} {c : Code}
    (h : IsTimeModel b₁ n c) (hb : b₁ ≤ b₂) (x : BitVec n) :
    modelProb b₂ n c x = modelProb b₁ n c x := by
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.1 (h.eval_halts x)
  have hres₂ := runTape_mono hb.1 hb.2.2 hres
  simp [modelProb, hres, hres₂]

theorem IsTimeModel.mono {b₁ b₂ : TimeBudget} {n : ℕ} {c : Code}
    (h : IsTimeModel b₁ n c) (hb : b₁ ≤ b₂) :
    IsTimeModel b₂ n c := by
  have hprob_eq := h.modelProb_eq_of_le hb
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨res, hres⟩ := Option.isSome_iff_exists.1 (h.eval_halts x)
    exact Option.isSome_iff_exists.2 ⟨res, runTape_mono hb.1 hb.2.2 hres⟩
  · simp_rw [hprob_eq]; exact h.sum_eq_one
  · obtain ⟨m, hm, hsamp_dom, hsamp_eq⟩ := h.sampler
    have hsamp_congr : ∀ u : BitVec m, modelSample b₂ n c u = modelSample b₁ n c u := by
      intro u
      have hdom := hsamp_dom u
      unfold modelSample at hdom ⊢
      rcases hr : runTape b₁.sampleSteps b₁.fuel c (wordTape u) (Nat.pair sampleMode (Nat.pair 0 n)) []
        with _ | ⟨bits, out⟩
      · rw [hr] at hdom; simp at hdom
      · rw [runTape_mono hb.2.1 hb.2.2 hr]
    refine ⟨m, hm.trans hb.2.1, fun u => by rw [hsamp_congr]; exact hsamp_dom u, fun x => ?_⟩
    simp_rw [hsamp_congr, hprob_eq]
    exact hsamp_eq x

/-! ### 2. Explicit constant-size uniform distribution model (`unifCode`) -/

/-- The public dimension parameter is `n` for an ordinary model and `pair m n` for a
conditional one. The sampler reads the `n` coins beginning at offset `m`. -/
private def dimensions (conditional : Bool) (param : ℕ) : ℕ × ℕ :=
  bif conditional then param.unpair else (0, param)

private def uniformStep (conditional : Bool) (reg : ℕ) : ℕ :=
  let mode := reg.unpair.1
  let pay := reg.unpair.2
  if mode = evalMode then tapeHalt (Nat.pair 1 (dimensions conditional pay).2)
  else
    let i := pay.unpair.1
    let dim := pay.unpair.2
    let dims := dimensions conditional dim
    if mode = sampleMode then
      if dims.2 ≤ i then tapeHalt 0 else tapeQuery (dims.1 + i) pay
    else tapeEmit (decide (mode ≠ 0)) (Nat.pair sampleMode (Nat.pair (i + 1) dim))

private theorem primrec_uniformStep (conditional : Bool) : Primrec (uniformStep conditional) := by
  primrec_tac

private noncomputable def uniformCode (conditional : Bool) : Code :=
  Classical.choose (Code.exists_code.1 (Partrec.nat_iff.1 (primrec_uniformStep conditional).to_comp.partrec))

private theorem eval_uniformCode (conditional : Bool) (r : ℕ) :
    Code.eval (uniformCode conditional) r = Part.some (uniformStep conditional r) :=
  congrFun (Classical.choose_spec (Code.exists_code.1
    (Partrec.nat_iff.1 (primrec_uniformStep conditional).to_comp.partrec))) r

/-- Fixed evaluator and sampler of the uniform source. -/
noncomputable def unifCode : Code := uniformCode false

/-- Fixed conditional uniform model. Its description is independent of both lengths. -/
noncomputable def condUnifCode : Code := uniformCode true

noncomputable def unifModelConst : ℕ := codeLen unifCode

private def uniformRegs (param n : ℕ) : Finset ℕ :=
  {Nat.pair evalMode param} ∪ (range (n + 1)).biUnion fun i =>
    {Nat.pair sampleMode (Nat.pair i param), Nat.pair 0 (Nat.pair i param), Nat.pair 1 (Nat.pair i param)}

private noncomputable def uniformFuel (c : Bool) (param n : ℕ) : ℕ :=
  Classical.choose (Code.exists_evaln_finset (eval_uniformCode c) (uniformRegs param n))

noncomputable def unifFuelBound (n : ℕ) : ℕ := uniformFuel false n n

noncomputable def unifBudget (n : ℕ) : TimeBudget := ⟨1, 2 * n + 1, unifFuelBound n⟩

noncomputable def condUnifBudget (m n : ℕ) : TimeBudget :=
  ⟨1, 2 * n + 1, uniformFuel true (Nat.pair m n) n⟩

private theorem uniform_step {c : Bool} {param n reg fuel : ℕ} (hr : reg ∈ uniformRegs param n)
    (hf : uniformFuel c param n ≤ fuel) :
    Code.evaln fuel (uniformCode c) reg = some (uniformStep c reg) :=
  Code.evaln_mono hf (Classical.choose_spec
    (Code.exists_evaln_finset (eval_uniformCode c) (uniformRegs param n)) reg hr)

private theorem uniform_loop_reg {param n i tag : ℕ} (hi : i ≤ n)
    (ht : tag = sampleMode ∨ tag = 0 ∨ tag = 1) :
    Nat.pair tag (Nat.pair i param) ∈ uniformRegs param n := by
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
  rcases ht with rfl | rfl | rfl <;> simp

private theorem runTape_uniform_loop {c : Bool} {param m n fuel : ℕ}
    (hd : dimensions c param = (m, n)) (hf : uniformFuel c param n ≤ fuel) (tape : ℕ → Bool) :
    ∀ k ≤ n, ∀ acc : List Bool,
      runTape (2 * k + 1) fuel (uniformCode c) tape (Nat.pair sampleMode (Nat.pair (n - k) param)) acc =
        some (acc ++ ((List.range k).map fun j => tape (m + (n - k + j))), 0) := by
  intro k hk
  induction k with
  | zero =>
    intro acc
    have he := uniform_step (uniform_loop_reg (param := param) (i := n) le_rfl (.inl rfl)) hf
    simp [runTape, he, uniformStep, hd, tapeHalt, sampleMode, evalMode]
  | succ k ih =>
    intro acc
    let i := n - (k + 1)
    have hi : i < n := by dsimp [i]; omega
    have hnext : i + 1 = n - k := by dsimp [i]; omega
    have hquery := uniform_step (uniform_loop_reg (param := param) hi.le (.inl rfl)) hf
    have hbit (b : Bool) : Code.evaln fuel (uniformCode c) (Nat.pair b.toNat (Nat.pair i param)) =
        some (tapeEmit b (Nat.pair sampleMode (Nat.pair (i + 1) param))) := by
      rw [uniform_step (uniform_loop_reg hi.le (by cases b <;> simp)) hf]
      cases b <;> simp [uniformStep, evalMode, sampleMode]
    change runTape (2 * (k + 1) + 1) _ _ _ (Nat.pair sampleMode (Nat.pair i param)) _ = _
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, runTape, hquery]
    simp only [uniformStep, hd, Nat.unpair_pair, sampleMode, evalMode,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Nat.not_le.mpr hi, tapeQuery,
      show (4 * (m + i) + 1) % 4 = 1 by omega, show (4 * (m + i) + 1) / 4 = m + i by omega,
      one_ne_zero]
    rw [runTape, hbit]
    have hrest := ih (by omega) (acc ++ [tape (m + i)])
    have hmap : (List.range k).map (fun j => tape (m + (n - k + j))) =
        (List.range k).map ((fun j => tape (m + (i + j))) ∘ Nat.succ) :=
      List.map_congr_left fun j _ => congrArg tape (by omega)
    change _ = some (acc ++ (List.range (k+1)).map (fun j => tape (m + (i + j))), 0)
    rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map, ← hmap]
    cases hb : tape (m + i) <;> simpa [tapeEmit, hnext, hb] using hrest

/-- Both uniform models return the dyadic weight and copy the designated coin block. -/
private theorem uniform_runs {c : Bool} {param m n : ℕ} {b : TimeBudget}
    (hd : dimensions c param = (m, n)) (hb : (⟨1, 2 * n + 1, uniformFuel c param n⟩ : TimeBudget) ≤ b)
    (tape : ℕ → Bool) :
    runTape b.evalSteps b.fuel (uniformCode c) tape (Nat.pair evalMode param) [] =
      some ([], Nat.pair 1 n) ∧
    runTape b.sampleSteps b.fuel (uniformCode c) tape (Nat.pair sampleMode (Nat.pair 0 param)) [] =
      some ((List.range n).map (fun j => tape (m + j)), 0) := by
  refine ⟨runTape_mono hb.1 le_rfl ?_, runTape_mono hb.2.1 le_rfl ?_⟩
  · have he := uniform_step (by simp [uniformRegs] : Nat.pair evalMode param ∈ uniformRegs param n) hb.2.2
    simp [runTape, he, uniformStep, hd, tapeHalt]
  · simpa using runTape_uniform_loop hd hb.2.2 tape n le_rfl []

private theorem uniform_fiber {n : ℕ} {sample : BitVec n → Option (BitVec n)}
    (hs : ∀ u, sample u = some u) (x : BitVec n) :
    (((univ.filter fun u => sample u = some x).card : ℝ) / 2 ^ n) = (2 : ℝ)⁻¹ ^ n := by
  simp [hs, Finset.filter_eq', one_div, inv_pow]

theorem isTimeModel_unifCode {n : ℕ} {b : TimeBudget} (hb : unifBudget n ≤ b) :
    IsTimeModel b n unifCode ∧ ∀ x : BitVec n, modelProb b n unifCode x = (2 : ℝ)⁻¹ ^ n := by
  have hr (x : BitVec n) := uniform_runs (c := false) (param := n) rfl hb (wordTape x)
  have hp (x : BitVec n) : modelProb b n unifCode x = (2 : ℝ)⁻¹ ^ n := by
    simp [modelProb, unifCode, (hr x).1, one_div, inv_pow]
  have hs (x : BitVec n) : modelSample b n unifCode x = some x := by
    simp [modelSample, unifCode, (hr x).2, listToBitVec_wordTape]
  refine ⟨⟨fun x => by rw [unifCode, (hr x).1]; rfl, ?_, n, ?_, fun x => by simp [hs], ?_⟩, hp⟩
  · simpa only [hp, Dist.uniform_pmf] using (Dist.uniform n).sum_eq_one
  · have := hb.2.1; change 2 * n + 1 ≤ _ at this; omega
  · intro x; rw [hp]; exact uniform_fiber hs x

/-! ### 3. Two-Part Time-Bounded MDL, Epiplexity, and Time-Bounded Entropy -/

/-- Admissible `b`-time models for `X`: `b`-time probabilistic models assigning positive
probability to the support of `X` (preventing `Real.log 0 = 0` artifacts). -/
def AdmissibleModel (b : TimeBudget) {n : ℕ} (X : Dist (BitVec n)) (c : Code) : Prop :=
  IsTimeModel b n c ∧ ∀ x : BitVec n, 0 < X.pmf x → 0 < modelProb b n c x

theorem admissibleModel_unifCode {n : ℕ} {b : TimeBudget} (hb : unifBudget n ≤ b)
    (X : Dist (BitVec n)) : AdmissibleModel b X unifCode := by
  obtain ⟨hm, hp⟩ := isTimeModel_unifCode hb
  exact ⟨hm, fun x _ => by rw [hp x]; positivity⟩

theorem AdmissibleModel.modelProb_eq_of_le {b₁ b₂ : TimeBudget} {n : ℕ} {X : Dist (BitVec n)}
    {c : Code} (h : AdmissibleModel b₁ X c) (hb : b₁ ≤ b₂) (x : BitVec n) :
    modelProb b₂ n c x = modelProb b₁ n c x :=
  h.1.modelProb_eq_of_le hb x

theorem AdmissibleModel.mono {b₁ b₂ : TimeBudget} {n : ℕ} {X : Dist (BitVec n)} {c : Code}
    (h : AdmissibleModel b₁ X c) (hb : b₁ ≤ b₂) :
    AdmissibleModel b₂ X c :=
  ⟨h.1.mono hb, fun x hx => by rw [h.modelProb_eq_of_le hb x]; exact h.2 x hx⟩

/-- Two-part MDL objective `|P| + E_{x ~ X}[-log₂ P(x)]` (`2601.03220`, Definitions 6 & 8). -/
noncomputable def mdlScore (b : TimeBudget) {n : ℕ} (X : Dist (BitVec n)) (c : Code) : ℝ :=
  (codeLen c : ℝ) + crossEntropy X (modelProb b n c)

theorem codeLen_le_mdlScore {b : TimeBudget} {n : ℕ} {X : Dist (BitVec n)} {c : Code}
    (hc : AdmissibleModel b X c) : (codeLen c : ℝ) ≤ mdlScore b X c := by
  unfold mdlScore
  linarith [crossEntropy_nonneg X hc.2 (fun x => modelProb_le_one hc.1 x)]

open Classical in
/-- Generic lexicographic MDL minimizer over `Code`: any nonempty admissible class `P : Code → Prop`
with a nonnegative loss `loss : Code → ℝ` achieves a global minimum of `codeLen c + loss c`,
breaking ties by smallest `codeLen c`. -/
theorem exists_code_mdlMinimizer {P : Code → Prop} {loss : Code → ℝ}
    (hloss : ∀ c, P c → 0 ≤ loss c) (hne : ∃ c₀, P c₀) :
    ∃ cStar : Code, P cStar ∧
      (∀ c, P c → (codeLen cStar : ℝ) + loss cStar ≤ (codeLen c : ℝ) + loss c) ∧
      (∀ c, P c → (codeLen c : ℝ) + loss c ≤ (codeLen cStar : ℝ) + loss cStar →
        codeLen cStar ≤ codeLen c) := by
  obtain ⟨c₀, hc₀⟩ := hne
  let score : Code → ℝ := fun c => (codeLen c : ℝ) + loss c
  have hlen_le_score : ∀ c, P c → (codeLen c : ℝ) ≤ score c := fun c hc => by
    dsimp [score]; linarith [hloss c hc]
  set J : ℕ := Nat.floor (score c₀) + codeLen c₀
  have hJ : score c₀ ≤ J := by
    have h0 : 0 ≤ score c₀ := le_trans (by positivity) (hlen_le_score c₀ hc₀)
    have hfl := (Nat.lt_floor_add_one (score c₀)).le
    have h3 := three_le_codeLen c₀
    have hc3 : (1 : ℝ) ≤ codeLen c₀ := by exact_mod_cast (by omega : 1 ≤ codeLen c₀)
    push_cast [J]
    linarith
  let cand : Finset Code := (codesUpto J).filter P
  have hc₀_mem : c₀ ∈ cand := by
    refine Finset.mem_filter.2 ⟨mem_codesUpto.2 ?_, hc₀⟩
    have : (codeLen c₀ : ℝ) ≤ J := (hlen_le_score c₀ hc₀).trans hJ
    exact_mod_cast this
  have hcand_ne : cand.Nonempty := ⟨c₀, hc₀_mem⟩
  obtain ⟨m₁, hm₁_mem, hm₁_min⟩ := cand.exists_min_image score hcand_ne
  let best := cand.filter fun c => score c ≤ score m₁
  have hbest_ne : best.Nonempty := ⟨m₁, Finset.mem_filter.2 ⟨hm₁_mem, le_rfl⟩⟩
  obtain ⟨cStar, hcStar_best, hcStar_len⟩ := best.exists_min_image codeLen hbest_ne
  have hcStar_cand : cStar ∈ cand := (Finset.mem_filter.1 hcStar_best).1
  have hcStar_adm : P cStar := (Finset.mem_filter.1 hcStar_cand).2
  have hcStar_score_le_m₁ : score cStar ≤ score m₁ := (Finset.mem_filter.1 hcStar_best).2
  have hcStar_score_eq : score cStar = score m₁ :=
    le_antisymm hcStar_score_le_m₁ (hm₁_min cStar hcStar_cand)
  have hStar_le_c₀ : score cStar ≤ score c₀ :=
    hcStar_score_eq.trans_le (hm₁_min c₀ hc₀_mem)
  refine ⟨cStar, hcStar_adm, ?_, ?_⟩
  · intro c hc
    by_cases hle : codeLen c ≤ J
    · exact hcStar_score_eq.trans_le (hm₁_min c (Finset.mem_filter.2 ⟨mem_codesUpto.2 hle, hc⟩))
    · have hgt : (J : ℝ) < codeLen c := by exact_mod_cast not_le.1 hle
      exact (hStar_le_c₀.trans hJ).trans (hgt.le.trans (hlen_le_score c hc))
  · intro c hc hsc
    have hclen : codeLen c ≤ J := by
      have : (codeLen c : ℝ) ≤ J :=
        (hlen_le_score c hc).trans (hsc.trans (hStar_le_c₀.trans hJ))
      exact_mod_cast this
    have hc_best : c ∈ best := Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨mem_codesUpto.2 hclen, hc⟩, hsc.trans hcStar_score_le_m₁⟩
    exact hcStar_len c hc_best

/-- **Existence of the MDL-optimal `b`-time probabilistic model** (`2601.03220`, Definition 8,
Eq. (3)), breaking ties by smallest `codeLen`. -/
theorem exists_mdlMinimizer {n : ℕ} {b : TimeBudget} (X : Dist (BitVec n))
    (hne : ∃ c₀, AdmissibleModel b X c₀) :
    ∃ cStar : Code, AdmissibleModel b X cStar ∧
      (∀ c, AdmissibleModel b X c → mdlScore b X cStar ≤ mdlScore b X c) ∧
      (∀ c, AdmissibleModel b X c → mdlScore b X c ≤ mdlScore b X cStar →
        codeLen cStar ≤ codeLen c) :=
  exists_code_mdlMinimizer
    (P := AdmissibleModel b X)
    (loss := fun c => crossEntropy X (modelProb b n c))
    (fun _ hc => crossEntropy_nonneg X hc.2 (fun x => modelProb_le_one hc.1 x))
    hne

open Classical in
/-- Canonical MDL-minimizing `b`-time model for `X` (`unifCode` fallback if vacuous). -/
noncomputable def mdlOptModel (b : TimeBudget) {n : ℕ} (X : Dist (BitVec n)) : Code :=
  if h : ∃ c₀, AdmissibleModel b X c₀ then Classical.choose (exists_mdlMinimizer X h)
  else unifCode

/-- **Epiplexity `S_b(X)` (`2601.03220`, Definition 8)**: bit length of the MDL-optimal `b`-time
probabilistic model for `X`. -/
noncomputable def epiplexity (b : TimeBudget) {n : ℕ} (X : Dist (BitVec n)) : ℕ :=
  codeLen (mdlOptModel b X)

/-- **Time-bounded entropy `H_b(X)` (`2601.03220`, Definition 8)**: expected code length of `X`
under the MDL-optimal `b`-time probabilistic model. -/
noncomputable def timeEntropy (b : TimeBudget) {n : ℕ} (X : Dist (BitVec n)) : ℝ :=
  crossEntropy X (modelProb b n (mdlOptModel b X))

/-- Total time-bounded MDL `MDL_b(X) = S_b(X) + H_b(X)`. -/
noncomputable def mdlT (b : TimeBudget) {n : ℕ} (X : Dist (BitVec n)) : ℝ :=
  mdlScore b X (mdlOptModel b X)

theorem epiplexity_add_timeEntropy (b : TimeBudget) {n : ℕ} (X : Dist (BitVec n)) :
    (epiplexity b X : ℝ) + timeEntropy b X = mdlT b X := rfl

theorem mdlOptModel_spec {n : ℕ} {b : TimeBudget} (X : Dist (BitVec n))
    (hne : ∃ c₀, AdmissibleModel b X c₀) :
    AdmissibleModel b X (mdlOptModel b X) ∧
      (∀ c, AdmissibleModel b X c → mdlT b X ≤ mdlScore b X c) ∧
      (∀ c, AdmissibleModel b X c → mdlScore b X c ≤ mdlT b X → epiplexity b X ≤ codeLen c) := by
  classical
  have h := Classical.choose_spec (exists_mdlMinimizer X hne)
  have heq : mdlOptModel b X = Classical.choose (exists_mdlMinimizer X hne) := by
    unfold mdlOptModel; exact dite_eq_left hne
  simpa only [mdlT, epiplexity, heq] using h

/-- **Compute monotonicity (`2601.03220`, Basic Property 3)**: increasing the compute budget can
only decrease total time-bounded MDL `MDL_b(X)`. -/
theorem mdlT_anti {n : ℕ} {b₁ b₂ : TimeBudget} (hb : b₁ ≤ b₂) (X : Dist (BitVec n))
    (hne : ∃ c₀, AdmissibleModel b₁ X c₀) :
    mdlT b₂ X ≤ mdlT b₁ X := by
  obtain ⟨hadm₁, -, -⟩ := mdlOptModel_spec X hne
  have hadm₂ := hadm₁.mono hb
  have hpeq := hadm₁.modelProb_eq_of_le hb
  obtain ⟨-, hmin₂, -⟩ := mdlOptModel_spec X ⟨_, hadm₂⟩
  refine (hmin₂ (mdlOptModel b₁ X) hadm₂).trans_eq ?_
  unfold mdlT mdlScore crossEntropy
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hpeq x]

/-- **Gibbs lower bound (`2601.03220`, Basic Property 2, left)**: `H(X) ≤ H_b(X)`. -/
theorem shannonEntropy_le_timeEntropy {n : ℕ} {b : TimeBudget} (hb : unifBudget n ≤ b)
    (X : Dist (BitVec n)) : shannonEntropy X ≤ timeEntropy b X := by
  obtain ⟨hadm, -, -⟩ := mdlOptModel_spec X ⟨unifCode, admissibleModel_unifCode hb X⟩
  exact shannonEntropy_le_crossEntropy X (modelProb_nonneg b n _) (le_of_eq hadm.1.sum_eq_one) hadm.2

/-- **`2601.03220`, Lemma 15 (Maximum expected description length)**: for every random variable `X`
on `BitVec n` and budget `unifBudget n ≤ b`, `S_b(X) + H_b(X) ≤ n + unifModelConst`. -/
theorem epiplexity_add_timeEntropy_le {n : ℕ} {b : TimeBudget} (hb : unifBudget n ≤ b)
    (X : Dist (BitVec n)) :
    (epiplexity b X : ℝ) + timeEntropy b X ≤ n + unifModelConst := by
  rw [epiplexity_add_timeEntropy]
  obtain ⟨-, hmin, -⟩ := mdlOptModel_spec X ⟨unifCode, admissibleModel_unifCode hb X⟩
  refine (hmin unifCode (admissibleModel_unifCode hb X)).trans ?_
  obtain ⟨-, hp⟩ := isTimeModel_unifCode hb
  unfold mdlScore unifModelConst crossEntropy
  have hlog : ∀ x : BitVec n, -Real.logb 2 (modelProb b n unifCode x) = n := by
    intro x
    rw [hp x, inv_pow, Real.logb_inv, neg_neg, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
  simp_rw [hlog, ← Finset.sum_mul, X.sum_eq_one, one_mul]
  linarith

/-- **`2601.03220`, Lemma 16 (lower bound)**: `n ≤ H_b(U_n)`. -/
theorem le_timeEntropy_uniform {n : ℕ} {b : TimeBudget} (hb : unifBudget n ≤ b) :
    (n : ℝ) ≤ timeEntropy b (Dist.uniform n) := by
  have := shannonEntropy_le_timeEntropy hb (Dist.uniform n)
  rwa [shannonEntropy_uniform] at this

/-- **`2601.03220`, Lemma 16 (upper bound)**: `H_b(U_n) ≤ n + unifModelConst`. -/
theorem timeEntropy_uniform_le {n : ℕ} {b : TimeBudget} (hb : unifBudget n ≤ b) :
    timeEntropy b (Dist.uniform n) ≤ n + unifModelConst := by
  have htot := epiplexity_add_timeEntropy_le hb (Dist.uniform n)
  have hep_nonneg : (0 : ℝ) ≤ epiplexity b (Dist.uniform n) := Nat.cast_nonneg _
  linarith

/-- **`2601.03220`, Lemma 16 (epiplexity bound)**: `S_b(U_n) ≤ unifModelConst`. -/
theorem epiplexity_uniform_le {n : ℕ} {b : TimeBudget} (hb : unifBudget n ≤ b) :
    epiplexity b (Dist.uniform n) ≤ unifModelConst := by
  have hlow := le_timeEntropy_uniform hb
  have htot := epiplexity_add_timeEntropy_le hb (Dist.uniform n)
  have hep_le : (epiplexity b (Dist.uniform n) : ℝ) ≤ unifModelConst := by linarith
  exact_mod_cast hep_le

/-- **`2601.03220`, Lemma 16 (combined summary)**: `n ≤ H_b(U_n) ≤ n + c` and `S_b(U_n) ≤ c`. -/
theorem timeEntropy_uniform_bounds {n : ℕ} {b : TimeBudget} (hb : unifBudget n ≤ b) :
    (n : ℝ) ≤ timeEntropy b (Dist.uniform n) ∧
      timeEntropy b (Dist.uniform n) ≤ n + unifModelConst ∧
      epiplexity b (Dist.uniform n) ≤ unifModelConst :=
  ⟨le_timeEntropy_uniform hb, timeEntropy_uniform_le hb, epiplexity_uniform_le hb⟩

/-! ### 4. Heavy-Set Bounds (Lemmas 22 & 23) and PRG Epiplexity (Theorems 9, 12, 17–19) -/

open Classical in
/-- **`2601.03220`, Definition 21 (Heavy set)**: `A_{Q, t} = {z : Q(z) ≥ 2^{-2(m + t)}}`. -/
noncomputable def heavySet {n : ℕ} (Q : BitVec n → ℝ) (m t : ℝ) : Finset (BitVec n) :=
  univ.filter fun z => (2 : ℝ) ^ (-(2 * (m + t))) ≤ Q z

/-- **`2601.03220`, Lemma 22**: if `H(P) = m` and `KL(P ‖ Q) ≤ t` (`0 < m + t`, `0 < Q ≤ 1` on
`supp(P)`), then `P(A_{Q, t}) ≥ 1 / 2`. -/
theorem prob_heavySet_ge_half {n : ℕ} (P : Dist (BitVec n)) {Q : BitVec n → ℝ} {m t : ℝ}
    (hm : shannonEntropy P = m) (hkl : klDiv2 P Q ≤ t) (hmt : 0 < m + t)
    (hQpos : ∀ z, 0 < P.pmf z → 0 < Q z) (hQ1 : ∀ z, Q z ≤ 1) :
    (1 / 2 : ℝ) ≤ P.probSet (heavySet Q m t) := by
  classical
  have hce : crossEntropy P Q ≤ m + t := by
    rw [crossEntropy_eq_shannon_add_kl P hQpos, hm]; linarith
  set A := heavySet Q m t
  set Ac := univ.filter fun z : BitVec n => ¬ ((2 : ℝ) ^ (-(2 * (m + t))) ≤ Q z)
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (BitVec n)))
    (p := fun z => (2 : ℝ) ^ (-(2 * (m + t))) ≤ Q z) P.pmf
  have hAc_bound : (∑ z ∈ Ac, P.pmf z) * (2 * (m + t)) ≤ crossEntropy P Q := by
    calc (∑ z ∈ Ac, P.pmf z) * (2 * (m + t))
        = ∑ z ∈ Ac, P.pmf z * (2 * (m + t)) := Finset.sum_mul _ _ _
      _ ≤ ∑ z ∈ Ac, P.pmf z * (-Real.logb 2 (Q z)) := by
          refine Finset.sum_le_sum fun z hz => ?_
          rcases (P.nonneg z).eq_or_lt with h0 | hpos
          · simp [← h0]
          · have hlt : Q z < (2 : ℝ) ^ (-(2 * (m + t))) := not_le.1 (Finset.mem_filter.1 hz).2
            have hlog : Real.logb 2 (Q z) ≤ -(2 * (m + t)) := by
              calc Real.logb 2 (Q z)
                  ≤ Real.logb 2 ((2 : ℝ) ^ (-(2 * (m + t)))) :=
                    Real.logb_le_logb_of_le (by norm_num) (hQpos z hpos) hlt.le
                _ = -(2 * (m + t)) := Real.logb_rpow (by norm_num) (by norm_num)
            exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
      _ ≤ crossEntropy P Q := by
          unfold crossEntropy
          refine Finset.sum_le_univ_sum_of_nonneg fun z => ?_
          rcases (P.nonneg z).eq_or_lt with h0 | hpos
          · simp [← h0]
          · exact mul_nonneg hpos.le
              (neg_nonneg.2 (Real.logb_nonpos (by norm_num) (hQpos z hpos).le (hQ1 z)))
  have hAc_le_half : ∑ z ∈ Ac, P.pmf z ≤ 1 / 2 := by
    have : (∑ z ∈ Ac, P.pmf z) * (2 * (m + t)) ≤ (1 / 2 : ℝ) * (2 * (m + t)) := by linarith
    exact le_of_mul_le_mul_right this (by linarith)
  unfold Dist.probSet
  rw [P.sum_eq_one] at hsplit
  change (∑ z ∈ A, P.pmf z) + (∑ z ∈ Ac, P.pmf z) = 1 at hsplit
  change 1 / 2 ≤ ∑ z ∈ A, P.pmf z
  linarith

/-- **`2601.03220`, Lemma 23**: under `U_n`, `U_n(A_{Q, t}) ≤ 2^{-(n - 2(m + t))}`. -/
theorem uniform_heavySet_le {n : ℕ} {Q : BitVec n → ℝ} (hQ0 : ∀ z, 0 ≤ Q z)
    (hQ1 : ∑ z, Q z ≤ 1) (m t : ℝ) :
    (Dist.uniform n).probSet (heavySet Q m t) ≤ (2 : ℝ) ^ (-((n : ℝ) - 2 * (m + t))) := by
  classical
  set A := heavySet Q m t
  have hcard : (A.card : ℝ) * (2 : ℝ) ^ (-(2 * (m + t))) ≤ 1 := by
    calc (A.card : ℝ) * (2 : ℝ) ^ (-(2 * (m + t)))
        = ∑ _z ∈ A, (2 : ℝ) ^ (-(2 * (m + t))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ A, Q z := Finset.sum_le_sum fun z hz => (Finset.mem_filter.1 hz).2
      _ ≤ ∑ z : BitVec n, Q z := Finset.sum_le_univ_sum_of_nonneg hQ0
      _ ≤ 1 := hQ1
  rw [Dist.probSet_uniform]
  have hpow_n : ((2 : ℝ)⁻¹ ^ n : ℝ) = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, Real.rpow_neg (by norm_num)]
  rw [hpow_n]
  have hrhs : (2 : ℝ) ^ (-((n : ℝ) - 2 * (m + t))) =
      (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (2 * (m + t)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; ring
  rw [hrhs]
  have hA : (A.card : ℝ) ≤ (2 : ℝ) ^ (2 * (m + t)) := by
    have hmul := mul_le_mul_of_nonneg_right hcard
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * (m + t)))
    rw [mul_assoc, ← Real.rpow_add (by norm_num)] at hmul
    simpa using hmul
  calc (A.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ))
      ≤ (2 : ℝ) ^ (2 * (m + t)) * (2 : ℝ) ^ (-(n : ℝ)) :=
        mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (2 * (m + t)) := mul_comm _ _

/-- A `steps`-round `Code.evaln` pseudorandom generator `G : BitVec k → BitVec n` (`k < n`) with
distinguishing advantage at most `ε` against all `steps`-round `runTape` tests. -/
def IsTapePRG {k n : ℕ} (steps : ℕ) (ε : ℝ) (G : BitVec k → BitVec n) : Prop :=
  k < n ∧ 0 ≤ ε ∧
  ∀ (fuel : ℕ) (c : Code) (reg : ℕ) (pred : Option (List Bool × ℕ) → Bool),
    |((Dist.uniform k).map G).expect
        (fun x => if pred (runTape steps fuel c (wordTape x) reg []) then 1 else 0) -
      (Dist.uniform n).expect
        (fun x => if pred (runTape steps fuel c (wordTape x) reg []) then 1 else 0)| ≤ ε

private theorem sum_Icc_gt_le_of_nonneg {z : ℝ} (hz : 0 ≤ z) (m : ℕ) :
    (∑ u ∈ Finset.Icc 1 m, if (u : ℝ) < z then (1 : ℝ) else 0) ≤ z := by
  induction m with
  | zero => simp [hz]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    by_cases hlt : ((m + 1 : ℕ) : ℝ) < z
    · rw [ite_eq_left hlt]
      have hle1 : ∑ u ∈ Finset.Icc 1 m, (if (u : ℝ) < z then (1 : ℝ) else 0) ≤ m := by
        calc ∑ u ∈ Finset.Icc 1 m, (if (u : ℝ) < z then (1 : ℝ) else 0)
            ≤ ∑ _u ∈ Finset.Icc 1 m, (1 : ℝ) :=
              Finset.sum_le_sum fun u _ => by split_ifs <;> norm_num
          _ = m := by simp
      push_cast at hlt
      linarith
    · rw [ite_eq_right hlt, add_zero]
      exact ih

private theorem sum_inv_two_pow_Icc_lt_one (m : ℕ) :
    ∑ t ∈ Finset.Icc 1 m, (2 : ℝ)⁻¹ ^ t < 1 := by
  have heq : ∀ k : ℕ, ∑ t ∈ Finset.Icc 1 k, (2 : ℝ)⁻¹ ^ t = 1 - (2 : ℝ)⁻¹ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
      ring
  rw [heq m]
  have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  linarith

/-- **`2601.03220`, Theorem 17 (PRGs have nearly maximal time-bounded entropy)**:
for any `(b.evalSteps, ε)`-PRG `G : BitVec k → BitVec n` (`1 ≤ n`, `unifBudget n ≤ b`),
`n - 2 - n * ε < H_b(G(U_k))`. -/
theorem timeEntropy_prg_gt {k n : ℕ} {b : TimeBudget} {ε : ℝ} {G : BitVec k → BitVec n}
    (hn : 1 ≤ n) (hb : unifBudget n ≤ b) (hprg : IsTapePRG b.evalSteps ε G) :
    (n : ℝ) - 2 - n * ε < timeEntropy b ((Dist.uniform k).map G) := by
  classical
  set Y := (Dist.uniform k).map G
  obtain ⟨hadm, -, -⟩ := mdlOptModel_spec Y ⟨unifCode, admissibleModel_unifCode hb Y⟩
  set cStar := mdlOptModel b Y
  set P := modelProb b n cStar
  have hpt : ∀ x : BitVec n, 0 < Y.pmf x →
      ((n - 1 : ℕ) : ℝ) -
        (∑ t ∈ Finset.Icc 1 (n - 1), if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0) ≤
          -Real.logb 2 (P x) := by
    intro x hx
    have hPx_pos : 0 < P x := hadm.2 x hx
    have hPx_le1 : P x ≤ 1 := modelProb_le_one hadm.1 x
    set z := -Real.logb 2 (P x)
    have hz0 : 0 ≤ z := neg_nonneg.2 (Real.logb_nonpos (by norm_num) hPx_pos.le hPx_le1)
    have hlayer := sum_Icc_gt_le_of_nonneg hz0 (n - 1)
    have hrewrite :
        (∑ u ∈ Finset.Icc 1 (n - 1), if (u : ℝ) < z then (1 : ℝ) else 0) =
          ((n - 1 : ℕ) : ℝ) -
            ∑ t ∈ Finset.Icc 1 (n - 1), if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0 := by
      have hcomp : ∀ u ∈ Finset.Icc 1 (n - 1),
          (if (u : ℝ) < z then (1 : ℝ) else 0) =
            1 - (if (2 : ℝ)⁻¹ ^ u ≤ P x then (1 : ℝ) else 0) := by
        intro u _
        have hiff : ¬ ((u : ℝ) < z) ↔ (2 : ℝ)⁻¹ ^ u ≤ P x := by
          rw [not_lt]
          dsimp [z]
          constructor
          · intro hle
            have h1 : -(u : ℝ) ≤ Real.logb 2 (P x) := by linarith
            have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
            rw [Real.rpow_logb (by norm_num) (by norm_num) hPx_pos,
              Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow] at h2
            exact h2
          · intro hpow
            have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ u := by positivity
            have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpow_pos hpow
            rw [inv_pow, Real.logb_inv, Real.logb_pow,
              Real.logb_self_eq_one (by norm_num), mul_one] at hlog
            linarith
        by_cases hu : (u : ℝ) < z
        · have hnot : ¬ (2 : ℝ)⁻¹ ^ u ≤ P x := fun h => absurd hu (hiff.2 h)
          rw [ite_eq_left hu, ite_eq_right hnot, sub_zero]
        · rw [ite_eq_right hu, ite_eq_left (hiff.1 hu), sub_self]
      rw [Finset.sum_congr rfl hcomp, Finset.sum_sub_distrib, Finset.sum_const,
        Nat.card_Icc, show n - 1 + 1 - 1 = n - 1 by omega, nsmul_eq_mul, mul_one]
      congr 1
      refine Finset.sum_bij (fun u _ => n - u) ?_ ?_ ?_ ?_
      · intro u hu; have := Finset.mem_Icc.1 hu; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      · intro u₁ hu₁ u₂ hu₂ h
        have := Finset.mem_Icc.1 hu₁; have := Finset.mem_Icc.1 hu₂; omega
      · intro t ht
        have := Finset.mem_Icc.1 ht
        exact ⟨n - t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro u hu
        have := Finset.mem_Icc.1 hu
        rw [show n - (n - u) = u by omega]
    linarith
  have hthresh : ∀ t ∈ Finset.Icc 1 (n - 1),
      Y.expect (fun x => if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0) ≤
        (2 : ℝ)⁻¹ ^ t + ε := by
    intro t ht
    let pred : Option (List Bool × ℕ) → Bool := fun o =>
      match o with
      | none => false
      | some (_, out) =>
          @decide ((2 : ℝ)⁻¹ ^ (n - t) ≤ (out.unpair.1 : ℝ) / (2 : ℝ) ^ out.unpair.2)
            (Classical.propDecidable _)
    have hind : ∀ x : BitVec n,
        (if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0) =
          (if pred (runTape b.evalSteps b.fuel cStar (wordTape x) (Nat.pair evalMode n) [])
           then 1 else 0) := by
      intro x
      obtain ⟨⟨bits, out⟩, hr⟩ := Option.isSome_iff_exists.1 (hadm.1.eval_halts x)
      simp [P, modelProb, pred, hr, @decide_eq_true_eq _ (Classical.propDecidable _)]
    set At := univ.filter fun x : BitVec n => (2 : ℝ)⁻¹ ^ (n - t) ≤ P x
    have hcard_At : (At.card : ℝ) * (2 : ℝ)⁻¹ ^ (n - t) ≤ 1 := by
      calc (At.card : ℝ) * (2 : ℝ)⁻¹ ^ (n - t)
          = ∑ _x ∈ At, (2 : ℝ)⁻¹ ^ (n - t) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ At, P x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 hx).2
        _ ≤ ∑ x : BitVec n, P x := Finset.sum_le_univ_sum_of_nonneg (modelProb_nonneg b n cStar)
        _ = 1 := hadm.1.sum_eq_one
    have hunif_le : (Dist.uniform n).expect
        (fun x => if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0) ≤ (2 : ℝ)⁻¹ ^ t := by
      rw [Dist.expect_boole, Dist.probSet_uniform]
      have ht_le : t ≤ n := by have := (Finset.mem_Icc.1 ht).2; omega
      have hsplit_pow : (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ (n - t) * (2 : ℝ)⁻¹ ^ t := by
        rw [← pow_add, show n - t + t = n by omega]
      rw [hsplit_pow, ← mul_assoc]
      calc ((At.card : ℝ) * (2 : ℝ)⁻¹ ^ (n - t)) * (2 : ℝ)⁻¹ ^ t
          ≤ 1 * (2 : ℝ)⁻¹ ^ t := mul_le_mul_of_nonneg_right hcard_At (by positivity)
        _ = (2 : ℝ)⁻¹ ^ t := one_mul _
    have hadv := hprg.2.2 b.fuel cStar (Nat.pair evalMode n) pred
    simp_rw [← hind] at hadv
    linarith [(abs_le.1 hadv).2]
  have hexp_ge :
      ((n - 1 : ℕ) : ℝ) -
        ∑ t ∈ Finset.Icc 1 (n - 1),
          Y.expect (fun x => if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0) ≤
        timeEntropy b Y := by
    unfold timeEntropy crossEntropy
    have hsum_pt :
        ∑ x : BitVec n, Y.pmf x *
            (((n - 1 : ℕ) : ℝ) -
              ∑ t ∈ Finset.Icc 1 (n - 1), if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0) ≤
          ∑ x : BitVec n, Y.pmf x * (-Real.logb 2 (P x)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rcases (Y.nonneg x).eq_or_lt with h0 | hpos
      · simp [← h0]
      · exact mul_le_mul_of_nonneg_left (hpt x hpos) hpos.le
    refine le_trans ?_ hsum_pt
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Y.sum_eq_one, one_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl
  have hsum_thresh :
      ∑ t ∈ Finset.Icc 1 (n - 1),
          Y.expect (fun x => if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0) <
        1 + (n : ℝ) * ε := by
    calc ∑ t ∈ Finset.Icc 1 (n - 1),
            Y.expect (fun x => if (2 : ℝ)⁻¹ ^ (n - t) ≤ P x then (1 : ℝ) else 0)
        ≤ ∑ t ∈ Finset.Icc 1 (n - 1), ((2 : ℝ)⁻¹ ^ t + ε) := Finset.sum_le_sum hthresh
      _ = (∑ t ∈ Finset.Icc 1 (n - 1), (2 : ℝ)⁻¹ ^ t) + ((n - 1 : ℕ) : ℝ) * ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            show n - 1 + 1 - 1 = n - 1 by omega, nsmul_eq_mul]
      _ < 1 + (n : ℝ) * ε := by
          have hgeom := sum_inv_two_pow_Icc_lt_one (n - 1)
          have hε0 := hprg.2.1
          have hn1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
          have hmulε : ((n - 1 : ℕ) : ℝ) * ε ≤ (n : ℝ) * ε :=
            mul_le_mul_of_nonneg_right hn1 hε0
          linarith
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  linarith

/-- **`2601.03220`, Theorems 12 & 18 (Deterministic creation of time-bounded entropy)**:
applying a deterministic PRG `G : BitVec k → BitVec n` to `U_k` strictly increases time-bounded
entropy by at least `n - k - n * ε - (unifModelConst + 2)`. -/
theorem timeEntropy_prg_sub_uniform_gt {k n : ℕ} {b bSeed : TimeBudget} {ε : ℝ}
    {G : BitVec k → BitVec n} (hn : 1 ≤ n) (hb : unifBudget n ≤ b)
    (hbSeed : unifBudget k ≤ bSeed) (hprg : IsTapePRG b.evalSteps ε G) :
    (n : ℝ) - k - n * ε - (unifModelConst + 2) <
      timeEntropy b ((Dist.uniform k).map G) - timeEntropy bSeed (Dist.uniform k) := by
  have hG := timeEntropy_prg_gt hn hb hprg
  have hUk := timeEntropy_uniform_le hbSeed
  linarith

/-- **`2601.03220`, Theorems 9 & 19 (CSPRNGs have `O(1)` epiplexity)**:
pseudorandom streams carry essentially zero learnable structural information (`S_b(G(U_k)) <
unifModelConst + 2 + n * ε`), despite being generated from compact deterministic seeds. -/
theorem epiplexity_prg_lt {k n : ℕ} {b : TimeBudget} {ε : ℝ} {G : BitVec k → BitVec n}
    (hn : 1 ≤ n) (hb : unifBudget n ≤ b) (hprg : IsTapePRG b.evalSteps ε G) :
    (epiplexity b ((Dist.uniform k).map G) : ℝ) < (unifModelConst + 2) + n * ε := by
  have htot := epiplexity_add_timeEntropy_le hb ((Dist.uniform k).map G)
  have hH := timeEntropy_prg_gt hn hb hprg
  linarith

/-! ### 5. Unconditional Concrete Non-Vacuity & Sharpness: The 3-Bit Parity PRG -/

/-- Concrete generator `parityPRG : BitVec 2 → BitVec 3`, `(b₀, b₁) ↦ (b₀, b₁, b₀ ^^ b₁)`. -/
def parityPRG (s : BitVec 2) : BitVec 3 :=
  BitVec.ofBoolListLE [s.getLsbD 0, s.getLsbD 1, bne (s.getLsbD 0) (s.getLsbD 1)]

/-- Pairwise independence of `parityPRG`: for ANY indices `i₁, i₂ : ℕ` and bits `v₁, v₂ : Bool`,
`parityPRG(U_2)` and `U_3` have identical joint marginal probability on `(tape i₁, tape i₂)`. -/
theorem parityPRG_two_query_marginal (i₁ i₂ : ℕ) (v₁ v₂ : Bool) :
    ((Dist.uniform 2).map parityPRG).expect
        (fun x => if wordTape x i₁ = v₁ ∧ wordTape x i₂ = v₂ then 1 else 0) =
      (Dist.uniform 3).expect
        (fun x => if wordTape x i₁ = v₁ ∧ wordTape x i₂ = v₂ then 1 else 0) := by
  rw [Dist.expect_map]
  change (Dist.uniform 2).expect
      (fun s => if wordTape (parityPRG s) i₁ = v₁ ∧ wordTape (parityPRG s) i₂ = v₂ then (1 : ℝ) else 0) = _
  rw [Dist.expect_boole, Dist.expect_boole, Dist.probSet_uniform, Dist.probSet_uniform]
  have hclamp : ∀ (x : BitVec 3) (j : ℕ), wordTape x j = wordTape x (min j 3) := by
    intro x j
    rcases lt_or_ge j 3 with hj | hj
    · rw [min_eq_left hj.le]
    · rw [min_eq_right hj]; simp [wordTape, not_lt.2 hj]
  simp_rw [hclamp _ i₁, hclamp _ i₂]
  set j₁ := min i₁ 3
  set j₂ := min i₂ 3
  have hj₁ : j₁ < 4 := by omega
  have hj₂ : j₂ < 4 := by omega
  let f₁ : Fin 4 := ⟨j₁, hj₁⟩
  let f₂ : Fin 4 := ⟨j₂, hj₂⟩
  change ((univ.filter fun s : BitVec 2 =>
        wordTape (parityPRG s) f₁.val = v₁ ∧ wordTape (parityPRG s) f₂.val = v₂).card : ℝ) *
      (2 : ℝ)⁻¹ ^ 2 =
    ((univ.filter fun x : BitVec 3 =>
        wordTape x f₁.val = v₁ ∧ wordTape x f₂.val = v₂).card : ℝ) *
      (2 : ℝ)⁻¹ ^ 3
  have hcard_fin : ∀ (a₁ a₂ : Fin 4) (b₁ b₂ : Bool),
      2 * (univ.filter fun s : BitVec 2 =>
          wordTape (parityPRG s) a₁.val = b₁ ∧ wordTape (parityPRG s) a₂.val = b₂).card =
        (univ.filter fun x : BitVec 3 =>
          wordTape x a₁.val = b₁ ∧ wordTape x a₂.val = b₂).card := by
    decide
  have hreal : (2 : ℝ) * ((univ.filter fun s : BitVec 2 =>
        wordTape (parityPRG s) f₁.val = v₁ ∧ wordTape (parityPRG s) f₂.val = v₂).card : ℝ) =
      ((univ.filter fun x : BitVec 3 =>
        wordTape x f₁.val = v₁ ∧ wordTape x f₂.val = v₂).card : ℝ) := by
    exact_mod_cast hcard_fin f₁ f₂ v₁ v₂
  linarith

private theorem runTape_one_congr (fuel : ℕ) (c : Code) (t₁ t₂ : ℕ → Bool) (reg : ℕ)
    (acc : List Bool) :
    runTape 1 fuel c t₁ reg acc = runTape 1 fuel c t₂ reg acc := by
  simp only [runTape]

private theorem exists_one_query_runTape_two (fuel : ℕ) (c : Code) (reg : ℕ) (acc : List Bool) :
    ∃ idx : ℕ, ∀ t₁ t₂ : ℕ → Bool, t₁ idx = t₂ idx →
      runTape 2 fuel c t₁ reg acc = runTape 2 fuel c t₂ reg acc := by
  rcases hev : Code.evaln fuel c reg with _ | out
  · exact ⟨0, fun _ _ _ => by simp [runTape, hev]⟩
  · refine ⟨out.unpair.1 / 4, fun t₁ t₂ h => ?_⟩
    rw [runTape, runTape, hev]
    dsimp only
    split_ifs
    · rfl
    · rw [h]; exact runTape_one_congr fuel c t₁ t₂ _ _
    · exact runTape_one_congr fuel c t₁ t₂ _ _
    · exact runTape_one_congr fuel c t₁ t₂ _ _

private theorem exists_two_queries_runTape_three (fuel : ℕ) (c : Code) (reg : ℕ) (acc : List Bool) :
    ∃ (i₁ : ℕ) (i₂ : Bool → ℕ), ∀ t₁ t₂ : ℕ → Bool,
      t₁ i₁ = t₂ i₁ → t₁ (i₂ (t₁ i₁)) = t₂ (i₂ (t₁ i₁)) →
        runTape 3 fuel c t₁ reg acc = runTape 3 fuel c t₂ reg acc := by
  rcases hev : Code.evaln fuel c reg with _ | out
  · exact ⟨0, fun _ => 0, fun _ _ _ _ => by simp [runTape, hev]⟩
  · obtain ⟨idx_f, hf⟩ := exists_one_query_runTape_two fuel c
      (Nat.pair false.toNat out.unpair.2) acc
    obtain ⟨idx_t, ht⟩ := exists_one_query_runTape_two fuel c
      (Nat.pair true.toNat out.unpair.2) acc
    obtain ⟨idx_2, h2_eq⟩ := exists_one_query_runTape_two fuel c out.unpair.2 (acc ++ [false])
    obtain ⟨idx_3, h3_eq⟩ := exists_one_query_runTape_two fuel c out.unpair.2 (acc ++ [true])
    by_cases h0 : out.unpair.1 % 4 = 0
    · exact ⟨0, fun _ => 0, fun _ _ _ _ => by rw [runTape, runTape, hev]; simp [h0]⟩
    by_cases h1 : out.unpair.1 % 4 = 1
    · refine ⟨out.unpair.1 / 4, fun b => if b then idx_t else idx_f, fun t₁ t₂ hb₁ hb₂ => ?_⟩
      rw [runTape, runTape, hev]
      simp only [h1, one_ne_zero, ↓reduceIte]
      rw [← hb₁]
      cases hval : t₁ (out.unpair.1 / 4)
      · rw [hval] at hb₂; exact hf t₁ t₂ hb₂
      · rw [hval] at hb₂; exact ht t₁ t₂ hb₂
    by_cases h2 : out.unpair.1 % 4 = 2
    · refine ⟨idx_2, fun _ => idx_2, fun t₁ t₂ hb₁ _ => ?_⟩
      rw [runTape, runTape, hev]
      simp only [h2, OfNat.ofNat_ne_zero, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      exact h2_eq t₁ t₂ hb₁
    · refine ⟨idx_3, fun _ => idx_3, fun t₁ t₂ hb₁ _ => ?_⟩
      rw [runTape, runTape, hev]
      simp only [h0, h1, h2, ↓reduceIte]
      exact h3_eq t₁ t₂ hb₁

private theorem isTapePRG_of_two_query_marginal {k n : ℕ} {G : BitVec k → BitVec n}
    (hk : k < n) (hm : ∀ i j (u v : Bool),
      ((Dist.uniform k).map G).expect (fun x => if wordTape x i = u ∧ wordTape x j = v then 1 else 0) =
      (Dist.uniform n).expect (fun x => if wordTape x i = u ∧ wordTape x j = v then 1 else 0)) :
    IsTapePRG 3 0 G := by
  refine ⟨hk, le_rfl, fun fuel c reg pred => ?_⟩
  obtain ⟨i₁, i₂, hdet⟩ := exists_two_queries_runTape_three fuel c reg []
  let key (x : BitVec n) : Bool × Bool := (wordTape x i₁, wordTape x (i₂ (wordTape x i₁)))
  let canonicalTape (p : Bool × Bool) : ℕ → Bool := fun j =>
    if j = i₁ then p.1 else if j = i₂ p.1 then p.2 else false
  let g (p : Bool × Bool) : ℝ :=
    if pred (runTape 3 fuel c (canonicalTape p) reg []) then 1 else 0
  have hfactor : ∀ x : BitVec n,
      (if pred (runTape 3 fuel c (wordTape x) reg []) then (1 : ℝ) else 0) = g (key x) := by
    intro x
    have hc1 : wordTape x i₁ = canonicalTape (key x) i₁ := by simp [canonicalTape, key]
    have hc2 : wordTape x (i₂ (wordTape x i₁)) = canonicalTape (key x) (i₂ (wordTape x i₁)) := by
      by_cases heq : i₂ (wordTape x i₁) = i₁ <;> simp [canonicalTape, key, heq]
    simp [g, hdet (wordTape x) (canonicalTape (key x)) hc1 hc2]
  simp_rw [hfactor, Dist.expect_eq_sum_fiber _ key g]
  have hfiber : ∀ p : Bool × Bool,
      ((Dist.uniform k).map G).probSet (univ.filter fun x => key x = p) =
        (Dist.uniform n).probSet (univ.filter fun x => key x = p) := by
    intro ⟨v₁, v₂⟩
    have hfilt : (univ.filter fun x : BitVec n => key x = (v₁, v₂)) =
        univ.filter (fun x : BitVec n => wordTape x i₁ = v₁ ∧ wordTape x (i₂ v₁) = v₂) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, key, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h1.symm ▸ h2⟩⟩
    rw [hfilt, ← Dist.expect_boole, ← Dist.expect_boole]
    exact hm i₁ (i₂ v₁) v₁ v₂
  simp_rw [hfiber]
  rw [sub_self, abs_zero]

/-- **Unconditional Non-Vacuity**: `parityPRG : BitVec 2 → BitVec 3` is a `(steps = 3, ε = 0)`-PRG
against *every* `Code.evaln` distinguisher (of any fuel and any code length), with zero axioms. -/
theorem isTapePRG_parityPRG : IsTapePRG 3 0 parityPRG :=
  isTapePRG_of_two_query_marginal (by decide) parityPRG_two_query_marginal

/-- Non-vacuity corollary: at budget `b = ⟨3, 7, unifFuelBound 3⟩`, `parityPRG(U_2)` has
`H_b(parityPRG(U_2)) > 1` and `S_b(parityPRG(U_2)) < unifModelConst + 2` unconditionally. -/
theorem parityPRG_epiplexity_and_entropy :
    let b : TimeBudget := ⟨3, 7, unifFuelBound 3⟩
    (1 : ℝ) < timeEntropy b ((Dist.uniform 2).map parityPRG) ∧
      (epiplexity b ((Dist.uniform 2).map parityPRG) : ℝ) < unifModelConst + 2 := by
  intro b
  have hb : unifBudget 3 ≤ b := ⟨by decide, by decide, le_rfl⟩
  have h1 := timeEntropy_prg_gt (by decide : 1 ≤ 3) hb isTapePRG_parityPRG
  have h2 := epiplexity_prg_lt (by decide : 1 ≤ 3) hb isTapePRG_parityPRG
  norm_num at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Explicit finite-state control for the 4-step 3-bit parity distinguisher. -/
inductive ParityState : Type
  | init
  | read0
  | read1 (b0 : Bool)
  | read2 (xor01 : Bool)
  deriving DecidableEq

namespace ParityState

/-- Canonical enumeration of all control states of the parity distinguisher. -/
def all : List ParityState :=
  [.init, .read0, .read1 false, .read1 true, .read2 false, .read2 true]

/-- Encode a `ParityState` into `ℕ` (`0..5`). -/
def encode : ParityState → ℕ
  | .init => 0
  | .read0 => 1
  | .read1 false => 2
  | .read1 true => 3
  | .read2 false => 4
  | .read2 true => 5

/-- Total decoder inverting `ParityState.encode`. -/
def decode : ℕ → ParityState
  | 0 => .init
  | 1 => .read0
  | 2 => .read1 false
  | 3 => .read1 true
  | 4 => .read2 false
  | _ => .read2 true

@[simp] theorem decode_encode (st : ParityState) : decode st.encode = st := by
  cases st with
  | init | read0 => rfl
  | read1 b | read2 b => cases b <;> rfl

end ParityState

/-- Encoded register `(lastBit, state)` matching `runTape`'s query continuation
`Nat.pair bit.toNat next`. -/
def parityReg (b : Bool) (st : ParityState) : ℕ := Nat.pair b.toNat st.encode

/-- All encoded `(bit, state)` registers reachable by the 4-step parity distinguisher. -/
def parityRegs : Finset ℕ :=
  (ParityState.all.flatMap fun st => [parityReg false st, parityReg true st]).toFinset

theorem mem_parityRegs (b : Bool) (st : ParityState) : parityReg b st ∈ parityRegs := by
  cases b <;> cases st with
  | init | read0 => simp [parityRegs, ParityState.all]
  | read1 b' | read2 b' => cases b' <;> simp [parityRegs, ParityState.all]

/-- Typed 1-step transition of the 3-bit parity distinguisher on `(lastBit, state)`. -/
def parityStep (b : Bool) : ParityState → ℕ
  | .init => tapeQuery 0 ParityState.read0.encode
  | .read0 => tapeQuery 1 (ParityState.read1 b).encode
  | .read1 b0 => tapeQuery 2 (ParityState.read2 (bne b0 b)).encode
  | .read2 xor01 => tapeHalt (bne xor01 b).toNat

/-- 4-step transition function reading `x[0], x[1], x[2]` and outputting `x[0] ^^ x[1] ^^ x[2]`. -/
def parityDistStep (reg : ℕ) : ℕ :=
  parityStep (reg.unpair.1 != 0) (ParityState.decode reg.unpair.2)

@[simp] theorem parityDistStep_parityReg (b : Bool) (st : ParityState) :
    parityDistStep (parityReg b st) = parityStep b st := by
  cases b <;> simp [parityDistStep, parityReg]

theorem primrec_parityDistStep : Primrec parityDistStep := by
  let tblF : List ℕ := ParityState.all.map (parityStep false)
  let tblT : List ℕ := ParityState.all.map (parityStep true)
  have h : Primrec fun reg : ℕ =>
      if reg.unpair.1 = 0 then
        (tblF[reg.unpair.2]?).getD (parityStep false (.read2 true))
      else
        (tblT[reg.unpair.2]?).getD (parityStep true (.read2 true)) := by
    primrec_tac
  refine h.of_eq fun reg => ?_
  by_cases h0 : reg.unpair.1 = 0
  · simp only [h0, ↓reduceIte, parityDistStep, bne_self_eq_false]
    match reg.unpair.2 with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | k + 6 =>
      have hnone : tblF[k + 6]? = none :=
        List.getElem?_eq_none (by simp [tblF, ParityState.all])
      rw [hnone]; rfl
  · have hne : (reg.unpair.1 != 0) = true := bne_iff_ne.2 h0
    simp only [h0, ↓reduceIte, parityDistStep, hne]
    match reg.unpair.2 with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | k + 6 =>
      have hnone : tblT[k + 6]? = none :=
        List.getElem?_eq_none (by simp [tblT, ParityState.all])
      rw [hnone]; rfl

/-- Single query transition of `runTape` driven by `parityDistStep` on `parityRegs`. -/
theorem runTape_parityDistStep_query {s fuel : ℕ} {c : Code} {tape : ℕ → Bool}
    (hstep : ∀ r ∈ parityRegs, Code.evaln fuel c r = some (parityDistStep r))
    {b : Bool} {st next : ParityState} {idx : ℕ} {acc : List Bool}
    (hnext : parityStep b st = tapeQuery idx next.encode) :
    runTape (s + 1) fuel c tape (parityReg b st) acc =
      runTape s fuel c tape (parityReg (tape idx) next) acc := by
  have hev : Code.evaln fuel c (parityReg b st) = some (tapeQuery idx next.encode) := by
    rw [hstep _ (mem_parityRegs b st), parityDistStep_parityReg, hnext]
  rw [runTape, hev]
  have hmod : (4 * idx + 1) % 4 = 1 := by omega
  have hdiv : (4 * idx + 1) / 4 = idx := by omega
  simp [tapeQuery, parityReg, hmod, hdiv]

/-- Halting transition of `runTape` driven by `parityDistStep` on `parityRegs`. -/
theorem runTape_parityDistStep_halt {s fuel : ℕ} {c : Code} {tape : ℕ → Bool}
    (hstep : ∀ r ∈ parityRegs, Code.evaln fuel c r = some (parityDistStep r))
    {b : Bool} {st : ParityState} {res : ℕ} {acc : List Bool}
    (hres : parityStep b st = tapeHalt res) :
    runTape (s + 1) fuel c tape (parityReg b st) acc = some (acc, res) := by
  have hev : Code.evaln fuel c (parityReg b st) = some (tapeHalt res) := by
    rw [hstep _ (mem_parityRegs b st), parityDistStep_parityReg, hres]
  rw [runTape, hev]
  simp [tapeHalt]

/-- 4-step evaluation of `parityDistStep` reads `tape 0, tape 1, tape 2` and outputs their parity. -/
theorem runTape_parityDistStep {fuel : ℕ} {c : Code}
    (hstep : ∀ r ∈ parityRegs, Code.evaln fuel c r = some (parityDistStep r))
    (tape : ℕ → Bool) (acc : List Bool) :
    runTape 4 fuel c tape (parityReg false .init) acc =
      some (acc, (bne (bne (tape 0) (tape 1)) (tape 2)).toNat) := by
  rw [runTape_parityDistStep_query hstep (next := .read0) (idx := 0) rfl]
  rw [runTape_parityDistStep_query hstep (next := .read1 (tape 0)) (idx := 1) rfl]
  rw [runTape_parityDistStep_query hstep (next := .read2 (bne (tape 0) (tape 1))) (idx := 2) rfl]
  exact runTape_parityDistStep_halt hstep rfl

/-- **Sharpness Test**: 1 additional step (`evalSteps = 4`, allowing 3 bit queries) breaks
`parityPRG` with distinguishing advantage `1 / 2` (so `IsTapePRG 4 ε parityPRG` is false for all
`ε < 1 / 2`). -/
theorem not_isTapePRG_parityPRG_four {ε : ℝ} (hε : ε < 1 / 2) :
    ¬ IsTapePRG 4 ε parityPRG := by
  intro hprg
  obtain ⟨cD, -, fuel, hstep⟩ := Code.exists_evaln_finset_of_partrec
    (Partrec.nat_iff.1 primrec_parityDistStep.to_comp.partrec) parityRegs
  have hrun : ∀ x : BitVec 3,
      runTape 4 fuel cD (wordTape x) (parityReg false .init) [] =
        some ([], (bne (bne (x.getLsbD 0) (x.getLsbD 1)) (x.getLsbD 2)).toNat) := fun x => by
    simpa [wordTape] using runTape_parityDistStep hstep (wordTape x) []
  let pred : Option (List Bool × ℕ) → Bool := fun o =>
    match o with
    | some (_, 0) => true
    | _ => false
  have hadv := hprg.2.2 fuel cD (parityReg false .init) pred
  have hG_one : ((Dist.uniform 2).map parityPRG).expect
      (fun x => if pred (runTape 4 fuel cD (wordTape x) (parityReg false .init) []) then (1 : ℝ)
        else 0) = 1 := by
    rw [Dist.expect_map]
    dsimp only [Function.comp_def]
    have hp0 : ∀ s : BitVec 2,
        bne (bne ((parityPRG s).getLsbD 0) ((parityPRG s).getLsbD 1))
          ((parityPRG s).getLsbD 2) = false := by
      intro s; revert s; decide
    simp only [hrun, hp0, Bool.toNat_false, pred, ↓reduceIte, Dist.expect_const]
  have hU_half : (Dist.uniform 3).expect
      (fun x => if pred (runTape 4 fuel cD (wordTape x) (parityReg false .init) []) then (1 : ℝ)
        else 0) = 1 / 2 := by
    simp_rw [hrun]
    rw [Dist.expect_boole, Dist.probSet_uniform]
    have hcard4 : (univ.filter fun x : BitVec 3 =>
        pred (some ([], (bne (bne (x.getLsbD 0) (x.getLsbD 1))
          (x.getLsbD 2)).toNat)) = true).card = 4 := by
      decide
    rw [hcard4]
    norm_num
  rw [hG_one, hU_half] at hadv
  norm_num at hadv
  linarith

/-! #### Hadamard PRG and Same-Budget Entropy Creation -/

private abbrev BinarySpace (k : ℕ) := Fin k → ZMod 2

private def binaryBit : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv := by decide
  right_inv := by decide

private def binaryWord (k : ℕ) : BitVec k ≃ BinarySpace k where
  toFun s j := binaryBit (s.getLsbD j)
  invFun v := (BitVec.ofBoolListLE (List.ofFn fun j => binaryBit.symm (v j))).cast (by simp)
  left_inv s := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
    simp [List.getD_eq_getElem?_getD, hi]
  right_inv v := by
    funext i
    dsimp only
    rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
    simp [List.getD_eq_getElem?_getD]

private def mask {k : ℕ} (i : Fin (2 ^ k - 1)) : BitVec k :=
  BitVec.ofNatLT (i.val + 1) (by omega)

/-- The coordinates are all the nonzero binary linear functionals on the seed. -/
def hadamardPRG (k : ℕ) (s : BitVec k) : BitVec (2 ^ k - 1) :=
  (binaryWord _).symm fun i => dotProduct (binaryWord k (mask i)) (binaryWord k s)

private def dotHom {k : ℕ} (a : BinarySpace k) : BinarySpace k →+ ZMod 2 where
  toFun := dotProduct a
  map_zero' := by simp [dotProduct]
  map_add' _ _ := by simp [dotProduct, mul_add, Finset.sum_add_distrib]

private theorem dot_pair_surjective {k : ℕ} {a b : BinarySpace k} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) : Function.Surjective ((dotHom a).prod (dotHom b)) := by
  have binary : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have solve (r t : BinarySpace k) (ht : t ≠ 0) (i : Fin k) (hr : r i = 1) (hz : t i = 0)
      (u v : ZMod 2) : ∃ x, dotProduct r x = u ∧ dotProduct t x = v := by
    obtain ⟨j, hj⟩ : ∃ j, t j ≠ 0 := by simpa [funext_iff] using ht
    have htj := (binary (t j)).resolve_left hj
    refine ⟨Pi.single i (u - r j * v) + Pi.single j v, ?_⟩
    simp [dotProduct_add, dotProduct_single, hr, hz, htj]
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by simpa [funext_iff] using hab
  rintro ⟨u, v⟩
  rcases binary (a i) with h | h
  · obtain ⟨x, hv, hu⟩ := solve b a ha i ((binary _).resolve_left (by grind)) h v u
    exact ⟨x, Prod.ext hu hv⟩
  · obtain ⟨x, hu, hv⟩ := solve a b hb i h ((binary _).resolve_right (by grind)) u v
    exact ⟨x, Prod.ext hu hv⟩

private theorem mask_pair_surjective {k : ℕ} {i j : Fin (2 ^ k - 1)} (h : i ≠ j) :
    Function.Surjective ((dotHom (binaryWord k (mask i))).prod (dotHom (binaryWord k (mask j)))) := by
  have hz : binaryWord k 0 = 0 := by ext t; simp [binaryWord, binaryBit]
  have hn (v : Fin (2 ^ k - 1)) : binaryWord k (mask v) ≠ 0 := by
    rw [← hz]
    intro he
    have := congrArg BitVec.toNat ((binaryWord k).injective he)
    simp [mask] at this
  apply dot_pair_surjective (hn i) (hn j)
  intro he
  have he' := congrArg BitVec.toNat ((binaryWord k).injective he)
  exact h (Fin.ext (by simpa [mask] using he'))

/-- Two distinct output bits realize all four possible values. -/
theorem hadamardPRG_pair_surjective {k : ℕ} (i j : Fin (2 ^ k - 1)) (h : i ≠ j) :
    Function.Surjective fun s : BitVec k =>
      ((hadamardPRG k s).getLsbD i, (hadamardPRG k s).getLsbD j) := by
  rintro ⟨u, v⟩
  obtain ⟨z, hz⟩ := mask_pair_surjective h (binaryBit u, binaryBit v)
  refine ⟨(binaryWord k).symm z, Prod.ext (binaryBit.injective ?_) (binaryBit.injective ?_)⟩
  all_goals change binaryWord _ (hadamardPRG k _) _ = _
  all_goals simp only [hadamardPRG, Equiv.apply_symm_apply]
  exacts [congrArg Prod.fst hz, congrArg Prod.snd hz]

/-- Uniform expectation through a surjective homomorphism. Translation identifies
each fiber with the kernel, so its cardinal cancels in the mean. -/
private theorem expect_binary_hom {k : ℕ} {B : Type} [AddCommGroup B] [Fintype B]
    (f : BinarySpace k →+ B) (hf : Function.Surjective f) (g : B → ℝ) :
    (Dist.uniform k).expect (fun x => g (f (binaryWord k x))) =
      (∑ y, g y) / Fintype.card B := by
  classical
  let e : BitVec k ≃ B × f.ker := (binaryWord k).trans <| (Equiv.sigmaFiberEquiv f).symm.trans <|
    Equiv.sigmaEquivProdOfEquiv fun y => AddMonoidHom.fiberEquivKerOfSurjective hf y
  have hsum := Fintype.sum_equiv e (fun x => g (f (binaryWord k x))) (fun y => g y.1) (fun _ => rfl)
  have hc : (2 : ℝ) ^ k = (Fintype.card B : ℝ) * Fintype.card f.ker := by
    exact_mod_cast (by simpa using Fintype.card_congr e : 2 ^ k = Fintype.card B * Fintype.card f.ker)
  rw [Dist.expect_uniform, hsum, Fintype.sum_prod_type, inv_pow]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hc]
  have hB : (Fintype.card B : ℝ) ≠ 0 := by positivity
  have hK : (Fintype.card f.ker : ℝ) ≠ 0 := by positivity
  field_simp

/-- Every assignment to two distinct output coordinates has exactly `2^(k-2)` seeds. -/
theorem card_hadamardPRG_pair {k : ℕ} (hk : 2 ≤ k) {i j : Fin (2 ^ k - 1)} (hij : i ≠ j)
    (u v : Bool) :
    (univ.filter fun s : BitVec k => (hadamardPRG k s).getLsbD i = u ∧
      (hadamardPRG k s).getLsbD j = v).card = 2 ^ (k - 2) := by
  let F := (dotHom (binaryWord k (mask i))).prod (dotHom (binaryWord k (mask j)))
  let t := (binaryBit u, binaryBit v)
  let g (z : ZMod 2 × ZMod 2) : ℝ := if z = t then 1 else 0
  have h := expect_binary_hom F (mask_pair_surjective hij) g
  have he (s : BitVec k) : g (F (binaryWord k s)) =
      (if (hadamardPRG k s).getLsbD i = u ∧ (hadamardPRG k s).getLsbD j = v then 1 else 0) := by
    have bit (l : Fin (2 ^ k - 1)) : dotHom (binaryWord k (mask l)) (binaryWord k s) =
        binaryBit ((hadamardPRG k s).getLsbD l) := by
      change _ = binaryWord _ (hadamardPRG k s) l
      simp only [hadamardPRG, Equiv.apply_symm_apply]
      rfl
    simp [g, F, t, Prod.ext_iff, bit]
  simp_rw [he] at h
  rw [Dist.expect_boole, Dist.probSet_uniform, inv_pow, ← div_eq_mul_inv] at h
  simp [g] at h
  have hpow : (2 : ℝ) ^ k = 2 ^ (k - 2) * 4 := by
    calc (2 : ℝ) ^ k = 2 ^ ((k - 2) + 2) := by congr 1; omega
         _ = _ := by rw [pow_add]; norm_num
  rw [hpow] at h
  field_simp at h
  apply Nat.cast_injective (R := ℝ)
  push_cast
  simpa only [BitVec.getLsbD_eq_getElem i.isLt, BitVec.getLsbD_eq_getElem j.isLt] using h

private def coordHom {n : ℕ} (i : Fin n) : BinarySpace n →+ ZMod 2 :=
  { toFun := fun x => x i, map_zero' := rfl, map_add' := fun _ _ => rfl }

private theorem marginals {k : ℕ} {i j : Fin (2 ^ k - 1)} (h : i ≠ j) (g : Bool × Bool → ℝ) :
    ((Dist.uniform k).map (hadamardPRG k)).expect
      (fun x => g (x.getLsbD i, x.getLsbD j)) =
    (Dist.uniform (2 ^ k - 1)).expect (fun x => g (x.getLsbD i, x.getLsbD j)) := by
  let F := (dotHom (binaryWord k (mask i))).prod (dotHom (binaryWord k (mask j)))
  let P := (coordHom i).prod (coordHom j)
  have hP : Function.Surjective P := by
    rintro ⟨a, b⟩
    exact ⟨fun t => if t = i then a else b, Prod.ext (ite_eq_left rfl) (ite_eq_right (Ne.symm h))⟩
  let G := fun y : ZMod 2 × ZMod 2 => g (binaryBit.symm y.1, binaryBit.symm y.2)
  have he := (expect_binary_hom F (mask_pair_surjective h) G).trans (expect_binary_hom P hP G).symm
  rw [Dist.expect_map]
  convert he using 2 <;> funext x
  · change g (_, _) = g (_, _)
    congr 1
    apply Prod.ext <;> apply binaryBit.injective
    all_goals change binaryWord _ (hadamardPRG k x) _ = binaryBit (binaryBit.symm _)
    all_goals simp only [hadamardPRG, Equiv.apply_symm_apply]; rfl
  · change g (_, _) = g (binaryBit.symm (binaryBit _), binaryBit.symm (binaryBit _))
    simp

private theorem hadamard_stretch (k : ℕ) (hk : 2 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ]; omega

/-- For `k ≥ 2`, every three-step tape test has the same acceptance probability on Hadamard
output from a uniform seed as on uniform output. -/
theorem isTapePRG_hadamardPRG {k : ℕ} (hk : 2 ≤ k) : IsTapePRG 3 0 (hadamardPRG k) := by
  let n := 2 ^ k - 1
  have hn : 2 ≤ n := by have := hadamard_stretch k hk; dsimp [n]; omega
  apply isTapePRG_of_two_query_marginal (by have := hadamard_stretch k hk; omega)
  intro i j u v
  let a : Fin n := ⟨if i < n then i else 0, by split <;> omega⟩
  let c : Fin n := ⟨if j < n then j else 0, by split <;> omega⟩
  obtain ⟨b, hab, hc⟩ : ∃ b : Fin n, a ≠ b ∧ (c = a ∨ c = b) := by
    by_cases h : c = a
    · by_cases h₀ : a.val = 0
      · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; dsimp at this; omega, Or.inl h⟩
      · exact ⟨⟨0, by omega⟩, fun e => h₀ (congrArg Fin.val e), Or.inl h⟩
    · exact ⟨c, Ne.symm h, Or.inr rfl⟩
  let g (z : Bool × Bool) : ℝ :=
    if (if i < n then z.1 else false) = u ∧
       (if j < n then (if c = a then z.1 else z.2) else false) = v then 1 else 0
  have he (x : BitVec n) : (if wordTape x i = u ∧ wordTape x j = v then (1 : ℝ) else 0) =
      g (x.getLsbD a, x.getLsbD b) := by
    have hi : wordTape x i = (if i < n then x.getLsbD a else false) := by split <;> simp_all [wordTape, a]
    have hj : wordTape x j = (if j < n then x.getLsbD c else false) := by split <;> simp_all [wordTape, c]
    rw [hi, hj]
    rcases hc with h | h <;> simp [g, h, hab.symm]
  simp_rw [he]
  exact marginals hab g

/-- Hadamard expansion can increase time-bounded entropy by more than any prescribed `M`
when the seed and output distributions are evaluated under the same budget. -/
theorem exists_sameBudget_timeEntropy_creation (M : ℝ) :
    ∃ (k : ℕ) (b : TimeBudget),
      M < timeEntropy b ((Dist.uniform k).map (hadamardPRG k)) - timeEntropy b (Dist.uniform k) := by
  obtain ⟨t, ht⟩ := exists_nat_gt (M + unifModelConst + 4)
  let k := t + 2
  let n := 2 ^ k - 1
  let b : TimeBudget := ⟨3, 2 * n + 1, max (unifFuelBound k) (unifFuelBound n)⟩
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hn : 2 * k ≤ n + 1 := by have := hadamard_stretch k hk; dsimp [n]; omega
  have h := timeEntropy_prg_sub_uniform_gt (b := b) (bSeed := b) (by omega : 1 ≤ n)
    ⟨show 1 ≤ 3 by decide, le_rfl, le_max_right ..⟩ ⟨show 1 ≤ 3 by decide, by dsimp [b, unifBudget]; omega, le_max_left ..⟩
    (isTapePRG_hadamardPRG hk)
  refine ⟨k, b, lt_trans ?_ h⟩
  have h' : (2 : ℝ) * k ≤ n + 1 := by exact_mod_cast hn
  dsimp [k] at h' ⊢
  push_cast at *
  linarith

/-- The first three masks satisfy the relation `1 ⊕ 2 = 3`. Three queries
and a halt detect it with advantage exactly one half. -/
theorem not_isTapePRG_hadamardPRG_four {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : ε < 1/2) :
    ¬ IsTapePRG 4 ε (hadamardPRG k) := by
  intro hprg
  let n := 2 ^ k - 1
  have hn : 3 ≤ n := by have := hadamard_stretch k hk; dsimp [n]; omega
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let l : Fin n := ⟨2, by omega⟩
  let parity := coordHom i + coordHom j + coordHom l
  have hx : ∀ a b, binaryBit (bne a b) = binaryBit a + binaryBit b := by decide
  have masks : binaryWord k (mask l) = binaryWord k (mask i) + binaryWord k (mask j) := by
    have hxor : mask i ^^^ mask j = mask l := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_xor, mask, BitVec.toNat_ofNatLT, i, j, l]; decide
    rw [← hxor]
    funext t
    exact (congrArg binaryBit (BitVec.getLsbD_xor ..)).trans (hx _ _)
  have hzero (s : BitVec k) : parity (binaryWord n (hadamardPRG k s)) = 0 := by
    change binaryWord n (hadamardPRG k s) i + binaryWord n (hadamardPRG k s) j +
      binaryWord n (hadamardPRG k s) l = 0
    simp only [n, hadamardPRG, Equiv.apply_symm_apply, masks, add_dotProduct]
    exact (by decide : ∀ z : ZMod 2, z + z = 0) _
  have hsurj : Function.Surjective parity := by
    intro z
    refine ⟨Pi.single i z, ?_⟩
    change (Pi.single i z : BinarySpace n) i + (Pi.single i z : BinarySpace n) j + (Pi.single i z : BinarySpace n) l = z
    simp [Pi.single_eq_of_ne (show j ≠ i from fun e => by have := congrArg Fin.val e; contradiction),
      Pi.single_eq_of_ne (show l ≠ i from fun e => by have := congrArg Fin.val e; contradiction)]
  obtain ⟨c, _, fuel, hstep⟩ := Code.exists_evaln_finset_of_partrec
    (Partrec.nat_iff.1 primrec_parityDistStep.to_comp.partrec) parityRegs
  let pred : Option (List Bool × ℕ) → Bool
    | some (_, 0) => true
    | _ => false
  let g (z : ZMod 2) : ℝ := if z = 0 then 1 else 0
  have hobs (x : BitVec n) : (if pred (runTape 4 fuel c (wordTape x) (parityReg false .init) [])
      then (1 : ℝ) else 0) = g (parity (binaryWord n x)) := by
    rw [runTape_parityDistStep hstep]
    change (if pred (some ([], (bne (bne (wordTape x 0) (wordTape x 1)) (wordTape x 2)).toNat)) = true then (1 : ℝ) else 0) =
      g (binaryBit (x.getLsbD 0) + binaryBit (x.getLsbD 1) + binaryBit (x.getLsbD 2))
    simp only [wordTape, ite_eq_left (show 0 < n by omega), ite_eq_left (show 1 < n by omega),
      ite_eq_left (show 2 < n by omega)]
    generalize x.getLsbD 0 = a
    generalize x.getLsbD 1 = b
    generalize x.getLsbD 2 = d
    cases a <;> cases b <;> cases d <;> norm_num [pred, g, binaryBit] <;> decide
  have h := hprg.2.2 fuel c (parityReg false .init) pred
  simp_rw [hobs] at h
  rw [expect_binary_hom parity hsurj g, Dist.expect_map] at h
  have hG : (fun s : BitVec k => g (parity (binaryWord n (hadamardPRG k s)))) = fun _ => 1 := by
    funext s; simp [hzero, g]
  change |(Dist.uniform k).expect (fun s => g (parity (binaryWord n (hadamardPRG k s)))) -
    (∑ y, g y) / Fintype.card (ZMod 2)| ≤ ε at h
  rw [hG, Dist.expect_const] at h
  norm_num [g, ZMod.card] at h
  linarith

/-! ### 6. Conditional Epiplexity & One-Way Permutations (Theorem 25 & Corollary 26) -/

/-- Concatenate two bitvectors `x : BitVec m` and `y : BitVec n` onto a single bit-tape. -/
def pairTape {m n : ℕ} (x : BitVec m) (y : BitVec n) (i : ℕ) : Bool :=
  if i < m then x.getLsbD i else if i < m + n then y.getLsbD (i - m) else false

/-- Conditional probability `P(y | x)` evaluated by `c` under budget `b`. -/
noncomputable def condModelProb (b : TimeBudget) (m n : ℕ) (c : Code)
    (x : BitVec m) (y : BitVec n) : ℝ :=
  match runTape b.evalSteps b.fuel c (pairTape x y) (Nat.pair evalMode (Nat.pair m n)) [] with
  | none => 0
  | some (_, out) => (out.unpair.1 : ℝ) / (2 : ℝ) ^ out.unpair.2

/-- Conditional sampler `Sample(x, u)` producing `y : BitVec n` from condition `x` and coins `u`. -/
def condModelSample (b : TimeBudget) (m n : ℕ) {r : ℕ} (c : Code)
    (x : BitVec m) (u : BitVec r) : Option (BitVec n) :=
  match runTape b.sampleSteps b.fuel c (pairTape x u) (Nat.pair sampleMode (Nat.pair 0 (Nat.pair m n))) [] with
  | none => none
  | some (bits, _) => if bits.length = n then some (listToBitVec n bits) else none

/-- **`b`-time conditional probabilistic model `P(Y | X)` (`2601.03220`, Definition 11)**. -/
structure IsCondTimeModel (b : TimeBudget) (m n : ℕ) (c : Code) : Prop where
  eval_halts : ∀ (x : BitVec m) (y : BitVec n),
    (runTape b.evalSteps b.fuel c (pairTape x y) (Nat.pair evalMode (Nat.pair m n)) []).isSome
  sum_eq_one : ∀ x : BitVec m, ∑ y : BitVec n, condModelProb b m n c x y = 1
  sampler : ∃ r ≤ b.sampleSteps,
    (∀ (x : BitVec m) (u : BitVec r), (condModelSample b m n c x u).isSome) ∧
    ∀ (x : BitVec m) (y : BitVec n),
      (((univ.filter fun u : BitVec r => condModelSample b m n c x u = some y).card : ℝ) /
        (2 : ℝ) ^ r) = condModelProb b m n c x y

theorem condModelProb_nonneg (b : TimeBudget) (m n : ℕ) (c : Code) (x : BitVec m) (y : BitVec n) :
    0 ≤ condModelProb b m n c x y := by
  unfold condModelProb
  rcases runTape b.evalSteps b.fuel c (pairTape x y) (Nat.pair evalMode (Nat.pair m n)) []
    with _ | ⟨_, out⟩
  · exact le_rfl
  · dsimp only; positivity

theorem condModelProb_le_one {b : TimeBudget} {m n : ℕ} {c : Code} (h : IsCondTimeModel b m n c)
    (x : BitVec m) (y : BitVec n) : condModelProb b m n c x y ≤ 1 := by
  rw [← h.sum_eq_one x]
  exact Finset.single_le_sum (fun y' _ => condModelProb_nonneg b m n c x y') (Finset.mem_univ y)

/-- Admissible conditional `b`-time models for a joint distribution `XY` on `BitVec m × BitVec n`. -/
def AdmissibleCondModel (b : TimeBudget) {m n : ℕ} (XY : Dist (BitVec m × BitVec n))
    (c : Code) : Prop :=
  IsCondTimeModel b m n c ∧ ∀ xy : BitVec m × BitVec n,
    0 < XY.pmf xy → 0 < condModelProb b m n c xy.1 xy.2

/-- Every condition induces the uniform output distribution once the budget suffices
to read and emit its coin block. -/
theorem isCondTimeModel_condUnifCode {m n : ℕ} {b : TimeBudget} (hb : condUnifBudget m n ≤ b) :
    IsCondTimeModel b m n condUnifCode ∧
      ∀ x y, condModelProb b m n condUnifCode x y = (2 : ℝ)⁻¹ ^ n := by
  have hd : dimensions true (Nat.pair m n) = (m, n) := Nat.unpair_pair ..
  have hr (x : BitVec m) (y : BitVec n) := uniform_runs hd hb (pairTape x y)
  have hp (x : BitVec m) (y : BitVec n) :
      condModelProb b m n condUnifCode x y = (2 : ℝ)⁻¹ ^ n := by
    simp [condModelProb, condUnifCode, (hr x y).1, one_div, inv_pow]
  have hs (x : BitVec m) (u : BitVec n) : condModelSample b m n condUnifCode x u = some u := by
    have hcoin (j : ℕ) : pairTape x u (m + j) = wordTape u j := by simp [pairTape, wordTape]
    simp [condModelSample, condUnifCode, (hr x u).2, hcoin, listToBitVec_wordTape]
  refine ⟨⟨fun x y => by rw [condUnifCode, (hr x y).1]; rfl, ?_, n, ?_,
    fun x u => by simp [hs], ?_⟩, hp⟩
  · intro x; simpa only [hp, Dist.uniform_pmf] using (Dist.uniform n).sum_eq_one
  · have := hb.2.1; change 2 * n + 1 ≤ _ at this; omega
  · intro x y; rw [hp]; exact uniform_fiber (hs x) y

theorem admissibleCondModel_condUnifCode {m n : ℕ} {b : TimeBudget}
    (hb : condUnifBudget m n ≤ b) (XY : Dist (BitVec m × BitVec n)) :
    AdmissibleCondModel b XY condUnifCode := by
  obtain ⟨hm, hp⟩ := isCondTimeModel_condUnifCode hb
  exact ⟨hm, fun xy _ => by rw [hp]; positivity⟩

/-- Conditional cross-entropy `E_{(x, y) ~ XY}[-log₂ P(y | x)]`. -/
noncomputable def condCrossEntropy {m n : ℕ} (XY : Dist (BitVec m × BitVec n))
    (P : BitVec m → BitVec n → ℝ) : ℝ :=
  crossEntropy XY (fun xy => P xy.1 xy.2)

/-- Conditional two-part MDL objective `|P| + E_{(x, y) ~ XY}[-log₂ P(y | x)]`. -/
noncomputable def condMdlScore (b : TimeBudget) {m n : ℕ} (XY : Dist (BitVec m × BitVec n))
    (c : Code) : ℝ :=
  (codeLen c : ℝ) + condCrossEntropy XY (condModelProb b m n c)

/-- An admissible conditional model minimizes MDL, with ties resolved by shortest code. -/
theorem exists_condMdlMinimizer {m n : ℕ} {b : TimeBudget} (XY : Dist (BitVec m × BitVec n))
    (hne : ∃ c₀, AdmissibleCondModel b XY c₀) :
    ∃ cStar : Code, AdmissibleCondModel b XY cStar ∧
      (∀ c, AdmissibleCondModel b XY c → condMdlScore b XY cStar ≤ condMdlScore b XY c) ∧
      (∀ c, AdmissibleCondModel b XY c → condMdlScore b XY c ≤ condMdlScore b XY cStar →
        codeLen cStar ≤ codeLen c) :=
  exists_code_mdlMinimizer
    (P := AdmissibleCondModel b XY)
    (loss := fun c => condCrossEntropy XY (condModelProb b m n c))
    (fun _ hc => crossEntropy_nonneg XY hc.2 (fun xy => condModelProb_le_one hc.1 xy.1 xy.2))
    hne

open Classical in
/-- Canonical conditional MDL minimizer for `XY`. -/
noncomputable def condMdlOptModel (b : TimeBudget) {m n : ℕ}
    (XY : Dist (BitVec m × BitVec n)) : Code :=
  if h : ∃ c₀, AdmissibleCondModel b XY c₀ then Classical.choose (exists_condMdlMinimizer XY h)
  else condUnifCode

/-- Conditional epiplexity `S_b(Y | X)` (`2601.03220`, Definition 11). -/
noncomputable def condEpiplexity (b : TimeBudget) {m n : ℕ}
    (XY : Dist (BitVec m × BitVec n)) : ℕ :=
  codeLen (condMdlOptModel b XY)

/-- Conditional time-bounded entropy `H_b(Y | X)` (`2601.03220`, Definition 11). -/
noncomputable def condTimeEntropy (b : TimeBudget) {m n : ℕ}
    (XY : Dist (BitVec m × BitVec n)) : ℝ :=
  condCrossEntropy XY (condModelProb b m n (condMdlOptModel b XY))

theorem condMdlOptModel_spec {m n : ℕ} {b : TimeBudget} (XY : Dist (BitVec m × BitVec n))
    (hne : ∃ c₀, AdmissibleCondModel b XY c₀) :
    AdmissibleCondModel b XY (condMdlOptModel b XY) ∧
      (∀ c, AdmissibleCondModel b XY c →
        condMdlScore b XY (condMdlOptModel b XY) ≤ condMdlScore b XY c) ∧
      (∀ c, AdmissibleCondModel b XY c →
        condMdlScore b XY c ≤ condMdlScore b XY (condMdlOptModel b XY) →
        condEpiplexity b XY ≤ codeLen c) := by
  classical
  have h := Classical.choose_spec (exists_condMdlMinimizer XY hne)
  have heq : condMdlOptModel b XY = Classical.choose (exists_condMdlMinimizer XY hne) := by
    unfold condMdlOptModel; exact dite_eq_left hne
  simpa only [condEpiplexity, heq] using h

/-- Forward joint distribution `(X, f(X))` for `X ~ Unif(BitVec n)`. -/
noncomputable def forwardGraphDist {n : ℕ} (f : BitVec n → BitVec n) :
    Dist (BitVec n × BitVec n) :=
  (Dist.uniform n).map fun x => (x, f x)

/-- Reverse joint distribution `(f(X), X)` for `X ~ Unif(BitVec n)` (conditioning `X` on `f(X)`). -/
noncomputable def reverseGraphDist {n : ℕ} (f : BitVec n → BitVec n) :
    Dist (BitVec n × BitVec n) :=
  (Dist.uniform n).map fun x => (f x, x)

/-- **`(b, δ)`-One-Way Permutation** on `BitVec n`. -/
structure IsOWP (b : TimeBudget) (δ : ℝ) {n : ℕ} (f : BitVec n → BitVec n) where
  bijective : Function.Bijective f
  delta_pos : 0 < δ
  cFwd : Code
  fwd_model : IsCondTimeModel b n n cFwd
  fwd_exact : ∀ x : BitVec n, condModelProb b n n cFwd x (f x) = 1
  hard_invert : ∀ c : Code, IsCondTimeModel b n n c →
    (Dist.uniform n).expect (fun x => condModelProb b n n c (f x) x) ≤ δ

/-- **`2601.03220`, Theorem 25 (One-Way Permutations Break Time-Bounded Symmetry of Information)**:
for a `(b, δ)`-one-way permutation `f : BitVec n → BitVec n` (`X = U_n`, `Y = f(X)`), whenever
`log₂(1 / δ) > unifModelConst + codeLen howp.cFwd + Δ`,
`H_b(X | Y) + H_b(Y) > H_b(Y | X) + H_b(X) + Δ`. -/
theorem owp_breaks_symmetry_of_information {n : ℕ} {b : TimeBudget} {δ Δ : ℝ}
    {f : BitVec n → BitVec n} (hb : unifBudget n ≤ b) (hcond : condUnifBudget n n ≤ b)
    (howp : IsOWP b δ f)
    (hgap : unifModelConst + codeLen howp.cFwd + Δ < Real.logb 2 (1 / δ)) :
    condTimeEntropy b (forwardGraphDist f) + timeEntropy b (Dist.uniform n) + Δ <
      condTimeEntropy b (reverseGraphDist f) + timeEntropy b ((Dist.uniform n).map f) := by
  have hY_eq : (Dist.uniform n).map f = Dist.uniform n := Dist.map_bijective_uniform howp.bijective
  have hHY : (n : ℝ) ≤ timeEntropy b ((Dist.uniform n).map f) := by
    rw [hY_eq]; exact le_timeEntropy_uniform hb
  have hHX : timeEntropy b (Dist.uniform n) ≤ n + unifModelConst :=
    timeEntropy_uniform_le hb
  have hfwd_adm : AdmissibleCondModel b (forwardGraphDist f) howp.cFwd := by
    refine ⟨howp.fwd_model, fun xy hxy => ?_⟩
    simp only [forwardGraphDist, Dist.map_pmf] at hxy
    have hne : (univ.filter fun x : BitVec n => (x, f x) = xy).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hxy
    obtain ⟨x, hx⟩ := hne
    obtain rfl : (x, f x) = xy := (Finset.mem_filter.1 hx).2
    rw [howp.fwd_exact x]
    exact zero_lt_one
  have hHY_given_X : condTimeEntropy b (forwardGraphDist f) ≤ codeLen howp.cFwd := by
    obtain ⟨-, hmin_fwd, -⟩ := condMdlOptModel_spec (forwardGraphDist f) ⟨howp.cFwd, hfwd_adm⟩
    have hle := hmin_fwd howp.cFwd hfwd_adm
    have hloss_zero : condCrossEntropy (forwardGraphDist f)
        (condModelProb b n n howp.cFwd) = 0 := by
      unfold condCrossEntropy crossEntropy
      change (forwardGraphDist f).expect
        (fun xy => -Real.logb 2 (condModelProb b n n howp.cFwd xy.1 xy.2)) = 0
      rw [forwardGraphDist, Dist.expect_map]
      dsimp only [Function.comp_def]
      simp only [howp.fwd_exact, Real.logb_one, neg_zero, Dist.expect_const]
    unfold condMdlScore at hle
    rw [hloss_zero, add_zero] at hle
    have hpos_len : (0 : ℝ) ≤ codeLen (condMdlOptModel b (forwardGraphDist f)) :=
      Nat.cast_nonneg _
    unfold condTimeEntropy
    linarith
  obtain ⟨hcRev_adm, -⟩ := condMdlOptModel_spec (reverseGraphDist f)
    ⟨condUnifCode, admissibleCondModel_condUnifCode hcond _⟩
  set cRev := condMdlOptModel b (reverseGraphDist f)
  have hϕ_pos : ∀ x : BitVec n, 0 < condModelProb b n n cRev (f x) x := by
    intro x
    refine hcRev_adm.2 (f x, x) ?_
    simp only [reverseGraphDist, Dist.map_pmf]
    have hmem : x ∈ univ.filter (fun x' : BitVec n => (f x', x') = (f x, x)) := by simp
    refine Finset.sum_pos' (fun x' _ => (Dist.uniform n).nonneg x') ⟨x, hmem, ?_⟩
    simp only [Dist.uniform_pmf]; positivity
  have hexp_rev : condTimeEntropy b (reverseGraphDist f) =
      (Dist.uniform n).expect (fun x => -Real.logb 2 (condModelProb b n n cRev (f x) x)) := by
    unfold condTimeEntropy condCrossEntropy crossEntropy
    change (reverseGraphDist f).expect
      (fun xy => -Real.logb 2 (condModelProb b n n cRev xy.1 xy.2)) = _
    rw [reverseGraphDist, Dist.expect_map]
    rfl
  have hjensen := logb_inv_expect_le_expect_neg_logb (Dist.uniform n) hϕ_pos
  have hinv_le : (Dist.uniform n).expect (fun x => condModelProb b n n cRev (f x) x) ≤ δ :=
    howp.hard_invert cRev hcRev_adm.1
  have hμ_pos : 0 < (Dist.uniform n).expect (fun x => condModelProb b n n cRev (f x) x) :=
    (Dist.uniform n).expect_pos_of_pos hϕ_pos
  have hlog_ge : Real.logb 2 (1 / δ) ≤
      Real.logb 2 (1 / (Dist.uniform n).expect (fun x => condModelProb b n n cRev (f x) x)) := by
    refine Real.logb_le_logb_of_le (by norm_num) (one_div_pos.2 howp.delta_pos) ?_
    exact one_div_le_one_div_of_le hμ_pos hinv_le
  have hHX_given_Y : Real.logb 2 (1 / δ) ≤ condTimeEntropy b (reverseGraphDist f) := by
    rw [hexp_rev]; exact hlog_ge.trans hjensen
  linarith

/-- **`2601.03220`, Corollary 26 (One-Way Permutations Force Violations of Bayes' Rule)**. -/
theorem owp_violates_bayes {n : ℕ} {b : TimeBudget} {δ ε : ℝ} {f : BitVec n → BitVec n}
    (howp : IsOWP b δ f)
    {P₁ P₂ : BitVec n → ℝ} {P₂₁ : BitVec n → BitVec n → ℝ} {cRev : Code}
    (hP₁_pos : ∀ x, 0 < P₁ x)
    (hP₂_sum : ∑ y, P₂ y = 1) (hP₂_pos : ∀ y, 0 < P₂ y)
    (hP₂₁_pos : ∀ x, 0 < P₂₁ x (f x))
    (hcRev : IsCondTimeModel b n n cRev)
    (hcRev_pos : ∀ x, 0 < condModelProb b n n cRev (f x) x)
    (hfwd₁ : crossEntropy (Dist.uniform n) P₁ ≤ n + ε)
    (hfwd₂ : (Dist.uniform n).expect (fun x => -Real.logb 2 (P₂₁ x (f x))) ≤ ε) :
    ∃ x : BitVec n,
      δ⁻¹ * (2 : ℝ) ^ (-(2 * ε)) * (P₂ (f x) * condModelProb b n n cRev (f x) x) ≤
        P₁ x * P₂₁ x (f x) := by
  have hP₂_ce : (n : ℝ) ≤ (Dist.uniform n).expect (fun x => -Real.logb 2 (P₂ (f x))) := by
    have heq : (Dist.uniform n).expect (fun x => -Real.logb 2 (P₂ (f x))) =
        crossEntropy ((Dist.uniform n).map f) P₂ := by
      unfold crossEntropy
      change _ = ((Dist.uniform n).map f).expect (fun y => -Real.logb 2 (P₂ y))
      rw [Dist.expect_map]; rfl
    rw [heq, Dist.map_bijective_uniform howp.bijective]
    have := shannonEntropy_le_crossEntropy (Dist.uniform n) (fun y => (hP₂_pos y).le) hP₂_sum.le
      (fun y _ => hP₂_pos y)
    rwa [shannonEntropy_uniform] at this
  have hjensen := logb_inv_expect_le_expect_neg_logb (Dist.uniform n) hcRev_pos
  have hinv := howp.hard_invert cRev hcRev
  have hμ_pos : 0 < (Dist.uniform n).expect (fun x => condModelProb b n n cRev (f x) x) :=
    (Dist.uniform n).expect_pos_of_pos hcRev_pos
  have hrev_ce : Real.logb 2 (1 / δ) ≤
      (Dist.uniform n).expect (fun x => -Real.logb 2 (condModelProb b n n cRev (f x) x)) := by
    refine le_trans ?_ hjensen
    exact Real.logb_le_logb_of_le (by norm_num) (one_div_pos.2 howp.delta_pos)
      (one_div_le_one_div_of_le hμ_pos hinv)
  let ratio : BitVec n → ℝ := fun x =>
    (P₁ x * P₂₁ x (f x)) / (P₂ (f x) * condModelProb b n n cRev (f x) x)
  have hratio_pos : ∀ x, 0 < ratio x := fun x =>
    div_pos (mul_pos (hP₁_pos x) (hP₂₁_pos x)) (mul_pos (hP₂_pos (f x)) (hcRev_pos x))
  have hexp_ratio :
      Real.logb 2 (1 / δ) - 2 * ε ≤ (Dist.uniform n).expect (fun x => Real.logb 2 (ratio x)) := by
    have hpt : ∀ x : BitVec n,
        Real.logb 2 (ratio x) =
          (-Real.logb 2 (P₂ (f x))) + (-Real.logb 2 (condModelProb b n n cRev (f x) x)) -
            (-Real.logb 2 (P₁ x)) - (-Real.logb 2 (P₂₁ x (f x))) := by
      intro x
      dsimp [ratio]
      have hnum : 0 < P₁ x * P₂₁ x (f x) := mul_pos (hP₁_pos x) (hP₂₁_pos x)
      have hden : 0 < P₂ (f x) * condModelProb b n n cRev (f x) x :=
        mul_pos (hP₂_pos (f x)) (hcRev_pos x)
      simp only [Real.logb, Real.log_div hnum.ne' hden.ne',
        Real.log_mul (hP₁_pos x).ne' (hP₂₁_pos x).ne',
        Real.log_mul (hP₂_pos (f x)).ne' (hcRev_pos x).ne']
      ring
    unfold Dist.expect at hP₂_ce hrev_ce hfwd₂ ⊢
    unfold crossEntropy at hfwd₁
    have hlin : (∑ x : BitVec n, (Dist.uniform n).pmf x * Real.logb 2 (ratio x)) =
        (∑ x, (Dist.uniform n).pmf x * (-Real.logb 2 (P₂ (f x)))) +
          (∑ x, (Dist.uniform n).pmf x * (-Real.logb 2 (condModelProb b n n cRev (f x) x))) -
          (∑ x, (Dist.uniform n).pmf x * (-Real.logb 2 (P₁ x))) -
          (∑ x, (Dist.uniform n).pmf x * (-Real.logb 2 (P₂₁ x (f x)))) := by
      simp_rw [hpt, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  obtain ⟨x, hx⟩ : ∃ x : BitVec n, Real.logb 2 (1 / δ) - 2 * ε ≤ Real.logb 2 (ratio x) := by
    by_contra hcon
    push Not at hcon
    have hlt : (Dist.uniform n).expect (fun x => Real.logb 2 (ratio x)) <
        Real.logb 2 (1 / δ) - 2 * ε := by
      calc (Dist.uniform n).expect (fun x => Real.logb 2 (ratio x))
          < (Dist.uniform n).expect (fun _ => Real.logb 2 (1 / δ) - 2 * ε) := by
            unfold Dist.expect
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => ?_
            refine mul_lt_mul_of_pos_left (hcon x) ?_
            simp only [Dist.uniform_pmf]; positivity
        _ = Real.logb 2 (1 / δ) - 2 * ε := Dist.expect_const _ _
    linarith
  refine ⟨x, ?_⟩
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hx
  rw [Real.rpow_logb (by norm_num) (by norm_num) (hratio_pos x),
    sub_eq_add_neg, Real.rpow_add (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.2 howp.delta_pos), one_div] at hpow
  have hden_pos : 0 < P₂ (f x) * condModelProb b n n cRev (f x) x :=
    mul_pos (hP₂_pos (f x)) (hcRev_pos x)
  exact (le_div_iff₀ hden_pos).1 hpow

end SOA.Bounded

#print axioms SOA.Bounded.epiplexity_add_timeEntropy_le
#print axioms SOA.Bounded.le_timeEntropy_uniform
#print axioms SOA.Bounded.timeEntropy_uniform_le
#print axioms SOA.Bounded.epiplexity_uniform_le
#print axioms SOA.Bounded.timeEntropy_uniform_bounds
#print axioms SOA.Bounded.prob_heavySet_ge_half
#print axioms SOA.Bounded.uniform_heavySet_le
#print axioms SOA.Bounded.timeEntropy_prg_gt
#print axioms SOA.Bounded.timeEntropy_prg_sub_uniform_gt
#print axioms SOA.Bounded.epiplexity_prg_lt
#print axioms SOA.Bounded.card_hadamardPRG_pair
#print axioms SOA.Bounded.hadamardPRG_pair_surjective
#print axioms SOA.Bounded.isTapePRG_hadamardPRG
#print axioms SOA.Bounded.exists_sameBudget_timeEntropy_creation
#print axioms SOA.Bounded.not_isTapePRG_hadamardPRG_four
#print axioms SOA.Bounded.isTapePRG_parityPRG
#print axioms SOA.Bounded.not_isTapePRG_parityPRG_four
#print axioms SOA.Bounded.owp_breaks_symmetry_of_information
#print axioms SOA.Bounded.owp_violates_bayes
