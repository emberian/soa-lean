import Mathlib

/-!
# Levin's universal search

A **program space** is a type of programs `P` with a length `len : P → ℕ`, the finite sets
`upto j` of programs of length at most `j`, and Kraft's inequality in its finite form
`∑_{len p ≤ j} 2^{j - len p} ≤ 2^j` (equivalently `∑ 2^{-len p} ≤ 1`: the lengths are those of
a prefix-free code). A **task** says which programs succeed within a given fuel `b`; success is
monotone in the fuel. Fuel counts everything a candidate does: producing its answer *and* having
the answer checked (Hutter: "`time_p(x)` is the runtime of `p(x)` plus the time to verify the
correctness of the result").

**Levin search** runs, in phase `j = 0, 1, 2, …`, every program `p` with `len p ≤ j` for
`2^{j - len p}` steps, and stops at the first success. This is the algorithm `search` of
Li–Vitányi as Hutter states it: "runs all `p` (of length less than `i`) for `2^i 2^{-l(p)}`
steps in phase `i`", and Schmidhuber's PHASE `i` of FAST ("Execute `2^{i-l(p)}` instructions of
all program prefixes `p` satisfying `l(p) ≤ i`").

## Main definitions

* `ProgramSpace`, `Task`: as above.
* `FoundIn S T j`: phase `j` of the search finds a success.
* `kt S T : ℕ∞`: the first successful phase (`⊤` if there is none). By `kt_le_iff` it is
  **Levin's complexity** `Kt = min_p (len p + ⌈log₂ t_p⌉)` of the task, the minimum over all
  programs and fuels that succeed.
* `phaseCost S j`, `costBefore S j`: the fuel handed out in phase `j`, and in the phases before
  `j`. The search stops during phase `kt`, so the fuel it spends is at most
  `searchCost S T = costBefore S (kt + 1)`.

## Main results

* `kt_le_iff`: the search succeeds in phase `j` iff some program succeeds within fuel `b` with
  `len p + ⌈log₂ b⌉ ≤ j`.
* `costBefore_lt`: `costBefore S j < 2^j` (Kraft).
* `levin`: **Levin's bound.** If `p` succeeds within fuel `t ≥ 1`, the search stops having
  spent less than `4 · 2^{len p} · t`; `levin_kt`: less than `2^{Kt + 1}`.
* `gamma`: the program space of Elias-gamma lengths `2 ⌊log₂ (n+1)⌋ + 1` on `ℕ`, with phase
  cost `∑_{k < ⌈j/2⌉} 2^{j-1-k}` (`gamma_phase`); it satisfies Kraft.
* `codeTask v z`: the search task "find a `Nat.Partrec.Code` (by its index) whose output on
  `z` is accepted by the verifier code `v`", with fuel `Nat.Partrec.Code.evaln`, charged for the
  candidate and for the verifier. `levinSearch` is the search itself and `levinSearch_partrec`
  shows it is a partial recursive function; it halts iff the instance has a solution
  (`levinSearch_dom_iff`), its answers are verified (`levinSearch_sound`), and it stops in phase
  `Kt` (`levinSearch_phase`).

## Fidelity

* **Source claims.** Levin (1973), Theorem 2: "For an arbitrary sequential search problem
  `A(x, y)`, there exists an algorithm that solves it in time optimal to within multiplication
  by a constant and addition of a value comparable to the length of `x`." The 1973 note states
  no explicit `2^{K}` factor; the bound "`2^{l(p)} · time⁺_p(x)`" is Hutter's statement of the
  algorithm (2002, §2) and Schmidhuber's "within `2^{k+1}` TM steps … FAST will generate all
  prefixes `x_n` satisfying `Kt(x_n) ≤ k`" (2000, §6.2), credited to Levin.
* **Proved.** The bound with the explicit constant `4` (`levin`), and with `2^{Kt+1}`
  (`levin_kt`), for every program space satisfying Kraft and every monotone task.
* **Cost model.** The cost of the search is the total fuel handed out (`∑ 2^{j - len p}`). The
  overhead of interleaving and of simulating a step (a constant factor of the host machine) is
  not modelled. For `codeTask`, a unit of fuel is one unit of `Nat.Partrec.Code.evaln`'s fuel
  (which bounds both the recursion depth and the input size), not a Turing-machine step.
* **Programs are a prefix-free family.** Kraft is what makes phase `j` cost at most `2^j`. A
  search over *all* bit strings of length `≤ j` costs `(j+1) 2^j` per phase and gives the
  weaker bound with an extra factor `len p + log t`; Hutter's `K(k) ≤ l(p_k) ≤ 2 log k` is the
  Elias-gamma space `gamma` used here.
* **Negative test.** The closing `example`: a program space and two tasks where one program is
  *shorter* than every program for the other task and is still found later (its fuel is
  larger); so `Kt` is not length alone.
* **Non-vacuity.** `gamma` is a program space (Kraft holds with the exact phase cost);
  `codeTask` is a task for every verifier; `Example.kt_fast`, `Example.kt_slow` compute `Kt`
  (`3` and `11`) on it.
* **Use.** `SOA.Selection.SpeedPrior` bounds Schmidhuber's speed prior by `2 · 2^{-Kt}`
  (`mixS_le_two_mul_twoPowNeg_kt`), with `kt` from here.

## References

* L. A. Levin, *Universal sequential search problems*, Problems of Information Transmission
  9(3) (1973) 265–266 (English translation used: `source/levin/levin1973.txt`).
* M. Hutter, *The fastest and shortest algorithm for all well-defined problems*,
  International Journal of Foundations of Computer Science 13(3) (2002) 431–443,
  arXiv:cs/0206022. Read: §§1–2.
* J. Schmidhuber, *Algorithmic theories of everything*, arXiv:quant-ph/0011122 (2000). Read:
  §6.1–6.5 (FAST, Levin complexity `Kt`, the speed prior).
* J. Schmidhuber, *Optimal ordered problem solver*, Machine Learning 54 (2004) 211–254,
  arXiv:cs/0207097. Read: §2 (bias-optimality; Method 2.1, Lsearch).
-/

open Finset

namespace SOA.Solomonoff.Search

/-! ### Program spaces and tasks -/

/-- A space of programs with prefix-code lengths: the programs of length at most `j` form a
finite set, and Kraft's inequality holds in the form `∑_{len p ≤ j} 2^{j - len p} ≤ 2^j`. -/
structure ProgramSpace (P : Type*) where
  /-- The length of a program, in bits. -/
  len : P → ℕ
  /-- The programs of length at most `j`. -/
  upto : ℕ → Finset P
  mem_upto : ∀ {j : ℕ} {p : P}, p ∈ upto j ↔ len p ≤ j
  /-- Kraft's inequality. -/
  kraft : ∀ j, ∑ p ∈ upto j, 2 ^ (j - len p) ≤ 2 ^ j

/-- A search task: `ok p b` says that program `p`, run with fuel `b`, produces an answer and the
answer passes the check within that fuel. More fuel never hurts. -/
structure Task (P : Type*) where
  /-- `p` succeeds within fuel `b`. -/
  ok : P → ℕ → Prop
  mono : ∀ {p : P} {b b' : ℕ}, b ≤ b' → ok p b → ok p b'

variable {P : Type*} (S : ProgramSpace P) (T : Task P)

/-- Phase `j` of Levin search finds a success: a program of length at most `j` succeeds within
fuel `2^{j - len p}`. -/
def FoundIn (j : ℕ) : Prop := ∃ p ∈ S.upto j, T.ok p (2 ^ (j - S.len p))

/-- The fuel handed out in phase `j`. -/
def phaseCost (j : ℕ) : ℕ := ∑ p ∈ S.upto j, 2 ^ (j - S.len p)

/-- The fuel handed out in the phases before `j`. -/
def costBefore (j : ℕ) : ℕ := ∑ i ∈ range j, phaseCost S i

open Classical in
/-- **Levin's complexity of a task**: the first phase in which the search succeeds (`⊤` if no
program ever succeeds). By `kt_le_iff` this is `min (len p + ⌈log₂ b⌉)` over the successes. -/
noncomputable def kt : ℕ∞ := if h : ∃ j, FoundIn S T j then (Nat.find h : ℕ∞) else ⊤

variable {S T}

theorem foundIn_mono {i j : ℕ} (hij : i ≤ j) (h : FoundIn S T i) : FoundIn S T j := by
  obtain ⟨p, hp, hok⟩ := h
  refine ⟨p, S.mem_upto.2 ((S.mem_upto.1 hp).trans hij), T.mono ?_ hok⟩
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The search succeeds by phase `j` iff some program has `len p + ⌈log₂ b⌉ ≤ j`.** -/
theorem foundIn_iff {j : ℕ} :
    FoundIn S T j ↔ ∃ p b, T.ok p b ∧ S.len p + Nat.clog 2 b ≤ j := by
  constructor
  · rintro ⟨p, hp, hok⟩
    refine ⟨p, _, hok, ?_⟩
    rw [Nat.clog_pow 2 _ (by norm_num)]
    have := S.mem_upto.1 hp
    omega
  · rintro ⟨p, b, hok, hle⟩
    refine ⟨p, S.mem_upto.2 (by omega), T.mono ?_ hok⟩
    exact (Nat.le_pow_clog (by norm_num) b).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem kt_le_iff {j : ℕ} : kt S T ≤ j ↔ FoundIn S T j := by
  classical
  unfold kt
  split_ifs with h
  · rw [Nat.cast_le]
    exact ⟨fun hle => foundIn_mono hle (Nat.find_spec h), fun hj => Nat.find_min' h hj⟩
  · simp only [top_le_iff, ENat.natCast_ne_top, false_iff]
    exact fun hj => h ⟨j, hj⟩

/-- `Kt` is at most `len p + ⌈log₂ b⌉` for every success. -/
theorem kt_le {p : P} {b : ℕ} (h : T.ok p b) : kt S T ≤ (S.len p + Nat.clog 2 b : ℕ) :=
  kt_le_iff.2 (foundIn_iff.2 ⟨p, b, h, le_rfl⟩)

/-- `Kt` is at least `k` if every success has `len p + ⌈log₂ b⌉ ≥ k`. -/
theorem le_kt {k : ℕ} (h : ∀ p b, T.ok p b → k ≤ S.len p + Nat.clog 2 b) : (k : ℕ∞) ≤ kt S T := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨j, hj, hjk⟩ : ∃ j : ℕ, kt S T = j ∧ j < k := by
    obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    exact ⟨j, hj.symm, by rw [← hj] at hlt; exact_mod_cast hlt⟩
  obtain ⟨p, b, hok, hle⟩ := foundIn_iff.1 (kt_le_iff.1 hj.le)
  exact absurd (h p b hok) (by omega)

theorem kt_ne_top {p : P} {b : ℕ} (h : T.ok p b) : kt S T ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (kt_le h)

/-! ### The cost of the search -/

variable (S) in
theorem phaseCost_le (j : ℕ) : phaseCost S j ≤ 2 ^ j := S.kraft j

variable (S) in
/-- **Kraft bounds the fuel**: the phases before `j` hand out less than `2^j` units of fuel. -/
theorem costBefore_lt (j : ℕ) : costBefore S j < 2 ^ j := by
  induction j with
  | zero => simp [costBefore]
  | succ j ih =>
    rw [costBefore, sum_range_succ, ← costBefore, pow_succ]
    have := phaseCost_le S j
    omega

variable (S) in
theorem costBefore_mono {i j : ℕ} (h : i ≤ j) : costBefore S i ≤ costBefore S j :=
  sum_le_sum_of_subset (range_subset_range.2 h)

variable (S T) in
/-- The fuel handed out up to and including the phase in which the search succeeds: an upper
bound for the cost of the whole search (it may stop part-way through that phase). -/
noncomputable def searchCost : ℕ := costBefore S ((kt S T).toNat + 1)

theorem two_pow_clog_lt {t : ℕ} (ht : 1 ≤ t) : 2 ^ Nat.clog 2 t < 2 * t := by
  rcases Nat.lt_or_ge 1 t with h1 | h1
  · have h := Nat.pow_pred_clog_lt_self 2 h1
    have hpos : 0 < Nat.clog 2 t := Nat.clog_pos (by norm_num) h1
    calc 2 ^ Nat.clog 2 t = 2 * 2 ^ (Nat.clog 2 t).pred := by
          rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hpos).symm
      _ < 2 * t := by omega
  · obtain rfl : t = 1 := le_antisymm h1 ht
    simp

/-- **Levin's bound in terms of `Kt`**: the search spends less than `2^{Kt + 1}`. -/
theorem levin_kt : searchCost S T < 2 ^ ((kt S T).toNat + 1) :=
  costBefore_lt S _

/-- **Levin's bound.** If the program `p` succeeds within fuel `t ≥ 1`, the search stops having
spent less than `4 · 2^{len p} · t`. -/
theorem levin {p : P} {t : ℕ} (h : T.ok p t) (ht : 1 ≤ t) :
    searchCost S T < 4 * 2 ^ S.len p * t := by
  have hk : (kt S T).toNat ≤ S.len p + Nat.clog 2 t := by
    have := kt_le (S := S) h
    rw [← ENat.natCast_toNat (kt_ne_top (S := S) h)] at this
    exact_mod_cast this
  calc searchCost S T ≤ costBefore S (S.len p + Nat.clog 2 t + 1) :=
        costBefore_mono S (by omega)
    _ < 2 ^ (S.len p + Nat.clog 2 t + 1) := costBefore_lt S _
    _ = 2 * 2 ^ S.len p * 2 ^ Nat.clog 2 t := by ring
    _ ≤ 2 * 2 ^ S.len p * (2 * t) :=
        Nat.mul_le_mul_left _ (two_pow_clog_lt ht).le
    _ = 4 * 2 ^ S.len p * t := by ring

/-! ### The Elias-gamma program space on `ℕ` -/

/-- The Elias-gamma code length of `n`: `2 ⌊log₂ (n+1)⌋ + 1` bits. -/
def gammaLen (n : ℕ) : ℕ := 2 * Nat.log 2 (n + 1) + 1

theorem lt_iff_gammaLen_le {n j : ℕ} : n < 2 ^ ((j + 1) / 2) - 1 ↔ gammaLen n ≤ j := by
  have h := Nat.log_lt_iff_lt_pow (b := 2) (by norm_num) (x := (j + 1) / 2) (y := n + 1)
    (by omega)
  unfold gammaLen
  constructor
  · intro hn
    have := h.2 (by omega)
    omega
  · intro hj
    have := h.1 (by omega)
    omega

/-- Summing a function of `⌊log₂ (n+1)⌋` over `n < 2^m - 1`: the value `k` is taken `2^k` times. -/
theorem sum_range_log (m : ℕ) (f : ℕ → ℕ) :
    ∑ n ∈ range (2 ^ m - 1), f (Nat.log 2 (n + 1)) = ∑ k ∈ range m, 2 ^ k * f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : 2 ^ (m + 1) - 1 = (2 ^ m - 1) + 2 ^ m := by
      have := Nat.one_le_two_pow (n := m)
      rw [pow_succ]
      omega
    rw [e, sum_range_add, ih, sum_range_succ]
    congr 1
    have hc : ∀ x ∈ range (2 ^ m), f (Nat.log 2 (2 ^ m - 1 + x + 1)) = f m := by
      intro x hx
      have := Nat.one_le_two_pow (n := m)
      have hx' := mem_range.1 hx
      congr 1
      rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩), pow_succ]
      omega
    rw [sum_congr rfl hc, sum_const, card_range, smul_eq_mul]

theorem sum_range_two_pow_lt (j : ℕ) : ∑ k ∈ range j, 2 ^ k < 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, pow_succ]; omega

theorem gamma_phase (j : ℕ) :
    ∑ n ∈ range (2 ^ ((j + 1) / 2) - 1), 2 ^ (j - gammaLen n) =
      ∑ k ∈ range ((j + 1) / 2), 2 ^ (j - 1 - k) := by
  have := sum_range_log ((j + 1) / 2) (fun k => 2 ^ (j - (2 * k + 1)))

  rw [show (∑ n ∈ range (2 ^ ((j + 1) / 2) - 1), 2 ^ (j - gammaLen n)) =
    ∑ n ∈ range (2 ^ ((j + 1) / 2) - 1), 2 ^ (j - (2 * Nat.log 2 (n + 1) + 1)) from rfl, this]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.1 hk
  rw [← pow_add]
  congr 1
  omega

/-- **The Elias-gamma program space**: programs are natural numbers (Gödel numbers), the program
`n` has length `2 ⌊log₂ (n+1)⌋ + 1`. Phase `j` costs `∑_{k < ⌈j/2⌉} 2^{j-1-k} < 2^j`. -/
def gamma : ProgramSpace ℕ where
  len := gammaLen
  upto j := range (2 ^ ((j + 1) / 2) - 1)
  mem_upto := by intro j p; rw [mem_range]; exact lt_iff_gammaLen_le
  kraft j := by
    rw [gamma_phase]
    calc ∑ k ∈ range ((j + 1) / 2), 2 ^ (j - 1 - k)
        ≤ ∑ k ∈ range j, 2 ^ (j - 1 - k) := sum_le_sum_of_subset (range_subset_range.2 (by omega))
      _ = ∑ k ∈ range j, 2 ^ k := sum_range_reflect (fun k => 2 ^ k) j
      _ ≤ 2 ^ j := (sum_range_two_pow_lt j).le

/-! ### Searching over `Nat.Partrec.Code` -/

open Nat.Partrec

/-- **The search task of a verifier**: find a code (by its index `n`) whose output `y` on the
instance `z` is accepted by the verifier code `v` (`v` outputs `0` on `⟨z, y⟩`). Fuel is
`Nat.Partrec.Code.evaln` fuel, and the same fuel must suffice for the candidate and for the
verifier, so the success time of a candidate is the larger of its running time and the
verification time of its answer. -/
def codeTask (v : Code) (z : ℕ) : Task ℕ where
  ok n b := ∃ y, y ∈ Code.evaln b (Denumerable.ofNat Code n) z ∧ 0 ∈ Code.evaln b v (Nat.pair z y)
  mono := by
    rintro n b b' hbb ⟨y, hy, hv⟩
    exact ⟨y, Code.evaln_mono hbb hy, Code.evaln_mono hbb hv⟩

/-- A success of `codeTask v z` is a genuine solution: the candidate outputs `y` on `z` and the
verifier accepts `⟨z, y⟩`. -/
theorem codeTask_sound {v : Code} {z n b : ℕ} (h : (codeTask v z).ok n b) :
    ∃ y, y ∈ Code.eval (Denumerable.ofNat Code n) z ∧ 0 ∈ Code.eval v (Nat.pair z y) := by
  obtain ⟨y, hy, hv⟩ := h
  exact ⟨y, Code.evaln_sound hy, Code.evaln_sound hv⟩

/-- **The search task of a verifier is solvable iff the instance has a solution.** -/
theorem codeTask_solvable_iff {v : Code} {z : ℕ} :
    (∃ n b, (codeTask v z).ok n b) ↔ ∃ y, 0 ∈ Code.eval v (Nat.pair z y) := by
  constructor
  · rintro ⟨n, b, h⟩
    obtain ⟨y, -, hv⟩ := codeTask_sound h
    exact ⟨y, hv⟩
  · rintro ⟨y, hv⟩
    obtain ⟨b₁, hb₁⟩ := Code.evaln_complete.1 (show y ∈ Code.eval (Code.const y) z by
      simp [Code.eval_const])
    obtain ⟨b₂, hb₂⟩ := Code.evaln_complete.1 hv
    refine ⟨Encodable.encode (Code.const y), max b₁ b₂, y, ?_, Code.evaln_mono (le_max_right _ _) hb₂⟩
    rw [Denumerable.ofNat_encode]
    exact Code.evaln_mono (le_max_left _ _) hb₁

/-- **Levin's bound for verifier search over codes.** If the code with index `n` outputs, on `z`,
an answer the verifier accepts, both within `evaln` fuel `t ≥ 1`, Levin search over the
Elias-gamma space spends less than `4 · 2^{2 ⌊log₂ (n+1)⌋ + 1} · t`. -/
theorem levin_codeTask {v : Code} {z n t : ℕ} (h : (codeTask v z).ok n t) (ht : 1 ≤ t) :
    searchCost gamma (codeTask v z) < 4 * 2 ^ gammaLen n * t :=
  levin h ht

/-! ### The search as a partial recursive function -/

/-- The candidates of phase `j` in the Elias-gamma space, with their fuel: the programs
`2^k - 1 + r` (`r < 2^k`, length `2k + 1 ≤ j`) with fuel `2^{j - (2k+1)}`. -/
def phaseList (j : ℕ) : List (ℕ × ℕ) :=
  (List.range ((j + 1) / 2)).flatMap fun k =>
    (List.range (2 ^ k)).map fun r => (2 ^ k - 1 + r, 2 ^ (j - (2 * k + 1)))

theorem gammaLen_eq {k r : ℕ} (hr : r < 2 ^ k) : gammaLen (2 ^ k - 1 + r) = 2 * k + 1 := by
  have := Nat.one_le_two_pow (n := k)
  unfold gammaLen
  congr 2
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩), pow_succ]
  omega

theorem mem_phaseList {j n b : ℕ} :
    (n, b) ∈ phaseList j ↔ gammaLen n ≤ j ∧ b = 2 ^ (j - gammaLen n) := by
  simp only [phaseList, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, r, hr, rfl, rfl⟩
    rw [gammaLen_eq hr]
    exact ⟨by omega, rfl⟩
  · rintro ⟨hj, rfl⟩
    refine ⟨Nat.log 2 (n + 1), ?_, n + 1 - 2 ^ Nat.log 2 (n + 1), ?_, ?_, rfl⟩
    · unfold gammaLen at hj; omega
    · have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + 1)
      have h2 := Nat.pow_log_le_self 2 (x := n + 1) (by omega)
      rw [pow_succ] at h1
      omega
    · have h2 := Nat.pow_log_le_self 2 (x := n + 1) (by omega)
      have := Nat.one_le_two_pow (n := Nat.log 2 (n + 1))
      omega

/-- Run the candidate `n` with fuel `b` and check its answer with the verifier `v`. -/
def tryCand (v : Code) (z : ℕ) (nb : ℕ × ℕ) : Option ℕ :=
  (Code.evaln nb.2 (Denumerable.ofNat Code nb.1) z).bind fun y =>
    bif decide (Code.evaln nb.2 v (Nat.pair z y) = some 0) then some y else none

theorem tryCand_eq_some {v : Code} {z n b y : ℕ} :
    tryCand v z (n, b) = some y ↔
      y ∈ Code.evaln b (Denumerable.ofNat Code n) z ∧ 0 ∈ Code.evaln b v (Nat.pair z y) := by
  simp only [tryCand, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨y', hy', h⟩
    cases hc : decide (Code.evaln b v (Nat.pair z y') = some 0) <;> rw [hc] at h
    · simp at h
    · simp only [Bool.cond_true, Option.some.injEq] at h
      subst h
      exact ⟨hy', of_decide_eq_true hc⟩
  · rintro ⟨hy, hv⟩
    exact ⟨y, hy, by simp [show Code.evaln b v (Nat.pair z y) = some 0 from hv]⟩

/-- The answer found in phase `j`, if any. -/
def phaseResult (v : Code) (z j : ℕ) : Option ℕ := ((phaseList j).filterMap (tryCand v z)).head?

theorem phaseResult_isSome_iff {v : Code} {z j : ℕ} :
    (phaseResult v z j).isSome ↔ FoundIn gamma (codeTask v z) j := by
  rw [phaseResult, Option.isSome_iff_exists]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨⟨n, b⟩, hmem, hb⟩ := List.mem_filterMap.1 (List.mem_of_mem_head? hy)
    obtain ⟨hj, rfl⟩ := mem_phaseList.1 hmem
    exact ⟨n, (gamma.mem_upto).2 hj, y, tryCand_eq_some.1 hb⟩
  · rintro ⟨n, hn, y, hy⟩
    have hmem : (n, 2 ^ (j - gammaLen n)) ∈ phaseList j :=
      mem_phaseList.2 ⟨(gamma.mem_upto).1 hn, rfl⟩
    have : y ∈ (phaseList j).filterMap (tryCand v z) :=
      List.mem_filterMap.2 ⟨_, hmem, tryCand_eq_some.2 hy⟩
    cases hl : (phaseList j).filterMap (tryCand v z) with
    | nil => rw [hl] at this; simp at this
    | cons a l => exact ⟨a, by simp⟩

theorem phaseResult_sound {v : Code} {z j y : ℕ} (h : phaseResult v z j = some y) :
    0 ∈ Code.eval v (Nat.pair z y) := by
  obtain ⟨⟨n, b⟩, -, hb⟩ := List.mem_filterMap.1 (List.mem_of_mem_head? h)
  exact Code.evaln_sound (tryCand_eq_some.1 hb).2

/-- **Levin search over `Nat.Partrec.Code`**: try the phases `j = 0, 1, …` in order and return
the first verified answer. -/
def levinSearch (v : Code) (z : ℕ) : Part ℕ := Nat.rfindOpt (phaseResult v z)

/-- Every answer of `levinSearch` is verified. -/
theorem levinSearch_sound {v : Code} {z y : ℕ} (h : y ∈ levinSearch v z) :
    0 ∈ Code.eval v (Nat.pair z y) := by
  obtain ⟨j, hj⟩ := Nat.rfindOpt_spec h
  exact phaseResult_sound hj

/-- `levinSearch v z` halts iff the instance `z` has a solution. -/
theorem levinSearch_dom_iff {v : Code} {z : ℕ} :
    (levinSearch v z).Dom ↔ ∃ y, 0 ∈ Code.eval v (Nat.pair z y) := by
  rw [levinSearch, Nat.rfindOpt_dom, ← codeTask_solvable_iff]
  constructor
  · rintro ⟨j, y, hy⟩
    obtain ⟨n, -, h⟩ := phaseResult_isSome_iff.1 (Option.isSome_iff_exists.2 ⟨y, hy⟩)
    exact ⟨n, _, h⟩
  · rintro ⟨n, b, h⟩
    obtain ⟨j, hj⟩ : ∃ j, FoundIn gamma (codeTask v z) j :=
      ⟨_, foundIn_iff.2 ⟨n, b, h, le_rfl⟩⟩
    exact ⟨j, Option.isSome_iff_exists.1 (phaseResult_isSome_iff.2 hj)⟩

/-- **`levinSearch` stops in phase `Kt`**: its answer comes from the phase `kt gamma (codeTask v z)`,
so the fuel it hands out is at most `searchCost gamma (codeTask v z)` (`levin_codeTask`). -/
theorem levinSearch_phase {v : Code} {z y : ℕ} (h : y ∈ levinSearch v z) :
    ∃ j : ℕ, (j : ℕ∞) = kt gamma (codeTask v z) ∧ phaseResult v z j = some y := by
  obtain ⟨j, hj, hy⟩ := Part.mem_bind_iff.1 h
  refine ⟨j, le_antisymm ?_ ?_, Part.mem_coe.1 hy⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨i, hi⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    rw [← hi, Nat.cast_lt] at hlt
    have hf : FoundIn gamma (codeTask v z) i := kt_le_iff.1 hi.symm.le
    have := (Nat.mem_rfind.1 hj).2 hlt
    rw [Part.coe_some, Part.mem_some_iff, phaseResult_isSome_iff.2 hf] at this
    exact Bool.noConfusion this
  · refine kt_le_iff.2 (phaseResult_isSome_iff.1 ?_)
    have := (Nat.mem_rfind.1 hj).1
    rw [Part.coe_some, Part.mem_some_iff] at this
    exact this.symm

theorem primrec_phaseList : Primrec phaseList := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  unfold phaseList
  refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.nat_div.comp Primrec.succ
    (Primrec.const 2))) ?_
  refine Primrec₂.mk (Primrec.list_map (Primrec.list_range.comp (hpow.comp (Primrec.const 2)
    Primrec.snd)) ?_)
  refine Primrec₂.mk (Primrec.pair (Primrec.nat_add.comp (Primrec.nat_sub.comp
    (hpow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)) Primrec.snd)
    (hpow.comp (Primrec.const 2) (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.snd.comp Primrec.fst))))))

theorem primrec_tryCand :
    Primrec fun a : (Code × ℕ) × (ℕ × ℕ) => tryCand a.1.1 a.1.2 a.2 := by
  unfold tryCand
  have hev : Primrec fun a : (ℕ × Code) × ℕ => Code.evaln a.1.1 a.1.2 a.2 := Code.primrec_evaln
  refine Primrec.option_bind
    (hev.comp (Primrec.pair (Primrec.pair (Primrec.snd.comp Primrec.snd)
      ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.fst)))
    ?_
  refine Primrec₂.mk (Primrec.cond ?_ (Primrec.option_some.comp Primrec.snd) (Primrec.const none))
  refine (Primrec.eq.comp (hev.comp (Primrec.pair (Primrec.pair
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp (Primrec.fst.comp
      Primrec.fst))) (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd))) (Primrec.const (some 0))).decide

/-- **Levin search is a partial recursive function** of the verifier and the instance. -/
theorem levinSearch_partrec : Partrec₂ levinSearch := by
  have h : Computable₂ fun (a : Code × ℕ) (j : ℕ) => phaseResult a.1 a.2 j := by
    refine Primrec.to_comp ?_
    show Primrec fun p : (Code × ℕ) × ℕ => phaseResult p.1.1 p.1.2 p.2
    unfold phaseResult
    exact Primrec.list_head?.comp (Primrec.listFilterMap (primrec_phaseList.comp Primrec.snd)
      (primrec_tryCand.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂)
  exact (Partrec.rfindOpt h).of_eq fun a => rfl

/-! ### Examples -/

namespace Example

/-- A task whose only program is `0` (length `1`), which needs fuel `2^10`. -/
def slow : Task ℕ where
  ok n b := n = 0 ∧ 2 ^ 10 ≤ b
  mono := fun hbb h => ⟨h.1, h.2.trans hbb⟩

/-- A task whose only program is `1` (length `3`), which needs fuel `1`. -/
def fast : Task ℕ where
  ok n b := n = 1 ∧ 1 ≤ b
  mono := fun hbb h => ⟨h.1, h.2.trans hbb⟩

theorem gammaLen_zero : gammaLen 0 = 1 := by simp [gammaLen]

theorem gammaLen_one : gammaLen 1 = 3 := by
  have : Nat.log 2 2 = 1 := by simpa using Nat.log_pow (b := 2) (by norm_num) 1
  simp [gammaLen, this]

theorem kt_fast : kt gamma fast = 3 := by
  refine le_antisymm ?_ ?_
  · have := kt_le (S := gamma) (show fast.ok 1 1 from ⟨rfl, le_rfl⟩)
    have e : gamma.len 1 + Nat.clog 2 1 = 3 := by
      show gammaLen 1 + _ = 3; rw [gammaLen_one]; simp
    rw [e] at this; exact_mod_cast this
  · exact le_kt fun q b h => by
      obtain ⟨rfl, hb⟩ := h
      show 3 ≤ gammaLen 1 + _
      rw [gammaLen_one]; omega

theorem kt_slow : kt gamma slow = 11 := by
  refine le_antisymm ?_ ?_
  · have := kt_le (S := gamma) (show slow.ok 0 (2 ^ 10) from ⟨rfl, le_rfl⟩)
    have e : gamma.len 0 + Nat.clog 2 (2 ^ 10) = 11 := by
      show gammaLen 0 + _ = 11; rw [gammaLen_zero, Nat.clog_pow 2 _ (by norm_num)]
    rw [e] at this; exact_mod_cast this
  · exact le_kt fun q b h => by
      obtain ⟨rfl, hb⟩ := h
      have := Nat.clog_mono_right 2 hb
      rw [Nat.clog_pow 2 _ (by norm_num)] at this
      show 11 ≤ gammaLen 0 + _
      rw [gammaLen_zero]; omega

/-- **Negative test: a short program is not enough.** The program for `slow` is shorter than
every program for `fast`, and yet `fast` is found in a strictly earlier phase: `Kt` charges for
fuel as well as length. -/
example : (∀ q b, fast.ok q b → gammaLen 0 < gammaLen q) ∧ kt gamma fast < kt gamma slow :=
  ⟨fun q b h => by rw [h.1]; decide, by rw [kt_fast, kt_slow]; decide⟩

end Example

end SOA.Solomonoff.Search
