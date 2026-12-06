import SOA.Solomonoff.Tactic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Critch's Parametric Bounded Löb Theorem, Sized Proof Systems, & Concrete DAG Checker

Formalizes resource-bounded provability over sized sentence languages (`SizedLang`, `SizedProp`,
`SizedSystem`), **Critch's Parametric Bounded Löb Theorem** (`arXiv:1602.04184`), a concrete
consistent `Primrec`-verified DAG proof system (`concreteDAGSystem`), and the headline
game-theoretic applications from Critch (2016) and Critch–Dennis–Russell (2022):

1. **Elementary Explicit Thresholds (`polyTwoPowThreshold`, `polyLog_le_linear`):**
   * Pure `ℕ` closed-form thresholds proving `C * (n + 1)^d ≤ 2^n` and `C * (log₂ x + 1)^d ≤ x`
     with no real-analysis overhead.

2. **Polynomial-Scale Growth & Sized Proof Systems (`PolyBdd`, `LogBdd`, `Hilbert`,
   `SizedLang`, `SizedProp`, `SizedSystem`, `SoundInterp`):**
   * In a real first-order proof system such as `𝗣𝗔`, the length of an axiom instance, a box law,
     or a diagonal equivalence grows polynomially in the sizes of the sentences and the bit
     lengths of the budgets involved.
   * Short proofs of polynomially sized sentence families form a `Hilbert` system
     (`SizedProp.hilbert`), separating propositional combinators cleanly from proof-length bounds.
   * Constant-overhead systems embed canonically via `PropLang.zeroSized`.

3. **Critch's Parametric Bounded Löb Theorem (`SizedSystem.lob`, `lob_atTop`, `lob_self`,
   `mutual_lob`, `joint_lob`, `lob_subpoly`):**
   * **`SizedSystem.lob`**: fit-form Parametric Bounded Löb over an arbitrary index type, scale,
     and filter.
   * **`SizedSystem.lob_unbounded` / `lob_atTop`**: polylogarithmic output proof lengths eventually
     below any budget dominating polylogarithms.
   * **`SizedSystem.lob_self`, `mutual_lob`, `joint_lob`**: self-play, mutual two-agent, and
     joint-outcome Löb corollaries.
   * **`SizedSystem.lob_subpoly`**: uniform primitive-recursive monomial budget selection
     `b1 = fun k => (Nat.log2 k + 1) ^ D` (`staggeredPolyBudget`) for `(k, b)`-indexed
     self-referential families.

4. **Bounded Open-Source Agents (`dupoc_unexploitable`, `cupod_never_exploits`,
   `gfair_bounded_cooperation`, `dupoc_self_cooperates`, `cupod_self_defects`):**
   * Unexploitability of `DUPOC(k)` and non-exploitation of `CUPOD(k)` under any `SoundInterp`.
   * **Critch Theorem 4 (`gfair_bounded_cooperation`):** any two `G`-fair bounded agents
     `A_m, B_n` mutually cooperate `(C, C)` for all `m, n ≥ k_hat` (asymmetric budgets).
   * **Critch–Dennis–Russell Theorems 3.7 & 3.4 (`dupoc_self_cooperates`, `cupod_self_defects`):**
     two `DUPOC(k)` agents cooperate `(C, C)` and two `CUPOD(k)` agents defect `(D, D)` for all
     `k ≥ k_hat`.

5. **Concrete `Primrec`-Verified Inhabitation (`concreteDAGSystem`):**
   * `DAGSent` and slice-checked DAG proofs `DAGProof := List (DAGSent × DAGJust)` with binary
     numeral costs (`Nat.size`) and linear expansion `E a = 2 * a + 2`.
   * Proves `Primcodable DAGSent`, `Primcodable DAGJust`, `Primrec dagCheckProof` (`primrec_tac`),
     soundness `dag_sound`, strict consistency `concreteDAGSystem_consistent`, unprovability of
     bounded consistency `concreteDAGSystem_no_bounded_con`, and the concrete phase transition
     `concreteDAG_dupoc_cupod_phase_transition` from `k = 0` to `k ≥ k_hat`.

## References

* A. Critch, *Parametric Bounded Löb's Theorem and Robust Cooperation of Bounded Agents*,
  arXiv:1602.04184 (2016) / Journal of Symbolic Logic 84(4) (2019), 1368–1381.
* A. Critch, M. Dennis, S. Russell, *Cooperative and Uncooperative Institution Designs:
  Surprises and Problems in Open-Source Game Theory*, arXiv:2208.07006 (2022).
-/

namespace SOA.Logic.BoundedLob

open Encodable Denumerable Filter
open Nat.Partrec (Code)
open SOA.Solomonoff.Tactic

/-! ### 1. Elementary `Nat.log2` and Explicit Polylog-vs-Linear Thresholds -/

theorem lt_two_pow_log2_succ (n : ℕ) : n < 2 ^ (Nat.log2 n + 1) := by
  by_cases hn : n = 0
  · subst hn; decide
  · exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)

theorem log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr ((Nat.log2_self_le ha).trans h)

theorem log2_le_self (n : ℕ) : Nat.log2 n ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · exact Nat.le_of_lt ((Nat.log2_lt hn).mpr Nat.lt_two_pow_self)

theorem size_le_log2_succ (n : ℕ) : Nat.size n ≤ Nat.log2 n + 1 :=
  Nat.size_le.mpr (lt_two_pow_log2_succ n)

theorem log2_le_size (n : ℕ) : Nat.log2 n ≤ Nat.size n := by
  by_cases hn : n = 0
  · subst hn; simp
  · exact Nat.le_of_lt (Nat.lt_size.mpr (Nat.log2_self_le hn))

theorem log2_eq_size_sub_one (n : ℕ) : Nat.log2 n = Nat.size n - 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have h1 : Nat.size n ≤ Nat.log2 n + 1 := size_le_log2_succ n
    have h2 : Nat.log2 n < Nat.size n := Nat.lt_size.mpr (Nat.log2_self_le hn)
    omega

theorem primrec_log2 : Primrec Nat.log2 := by
  have h : Primrec (fun n : ℕ => Nat.size n - 1) := by primrec_tac
  exact h.of_eq fun n => (log2_eq_size_sub_one n).symm

/-- Canonical uniform primitive-recursive polylogarithmic monomial schedule `(Nat.log2 k + 1) ^ D`
used for single-theory subpolynomial budget staggering (`lob_subpoly`, `staggered_cde`). -/
def staggeredPolyBudget (D k : ℕ) : ℕ :=
  (Nat.log2 k + 1) ^ D

theorem primrec₂_staggeredPolyBudget : Primrec₂ staggeredPolyBudget := by
  have h : Primrec₂ (fun D k : ℕ => (Nat.size k - 1 + 1) ^ D) := by primrec_tac
  exact h.of_eq fun D k => by rw [staggeredPolyBudget, log2_eq_size_sub_one]

theorem primrec_staggeredPolyBudget (D : ℕ) : Primrec (staggeredPolyBudget D) :=
  primrec₂_staggeredPolyBudget.comp (Primrec.const D) Primrec.id

theorem log2_two_pow (k : ℕ) : Nat.log2 (2 ^ k) = k := by
  have hne : (2 ^ k : ℕ) ≠ 0 := by positivity
  have h1 : k ≤ Nat.log2 (2 ^ k) := (Nat.le_log2 hne).mpr le_rfl
  have h2 : Nat.log2 (2 ^ k) < k + 1 :=
    (Nat.log2_lt hne).mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
  omega

theorem log2_add_le (a b : ℕ) : Nat.log2 (a + b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases hab : a + b = 0
  · simp [hab]
  · have ha : a < 2 ^ (Nat.log2 a + 1) := lt_two_pow_log2_succ a
    have hb : b < 2 ^ (Nat.log2 b + 1) := lt_two_pow_log2_succ b
    have h1 : 2 ^ (Nat.log2 a + 1) ≤ 2 ^ (Nat.log2 a + Nat.log2 b + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ (Nat.log2 a + Nat.log2 b + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hsum : a + b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
      have : 2 ^ (Nat.log2 a + Nat.log2 b + 2) =
          2 ^ (Nat.log2 a + Nat.log2 b + 1) + 2 ^ (Nat.log2 a + Nat.log2 b + 1) := by
        rw [Nat.pow_succ]; omega
      omega
    exact Nat.lt_succ_iff.mp ((Nat.log2_lt hab).mpr hsum)

theorem log2_mul_le (a b : ℕ) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases hab : a * b = 0
  · simp [hab]
  · have ha : a < 2 ^ (Nat.log2 a + 1) := lt_two_pow_log2_succ a
    have hb : b < 2 ^ (Nat.log2 b + 1) := lt_two_pow_log2_succ b
    have hmul : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
      calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
            Nat.mul_lt_mul_of_lt_of_lt ha hb
        _ = 2 ^ (Nat.log2 a + 1 + (Nat.log2 b + 1)) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by ring_nf
    exact Nat.lt_succ_iff.mp ((Nat.log2_lt hab).mpr hmul)

theorem log2_pow_le (a d : ℕ) : Nat.log2 (a ^ d) ≤ d * (Nat.log2 a + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ]
    have h1 := log2_mul_le (a ^ d) a
    have : (d + 1) * (Nat.log2 a + 1) = d * (Nat.log2 a + 1) + Nat.log2 a + 1 := by ring
    omega

theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- Explicit closed-form threshold above which `C * (n + 1)^d ≤ 2^n`. -/
def polyTwoPowThreshold (C d : ℕ) : ℕ :=
  (d + 1) * (Nat.log2 (C * (d + 1) ^ d) + 1)

/-- For all `n ≥ polyTwoPowThreshold C d`, `C * (n + 1)^d ≤ 2^n`. -/
theorem poly_le_two_pow (C d n : ℕ) (hn : polyTwoPowThreshold C d ≤ n) :
    C * (n + 1) ^ d ≤ 2 ^ n := by
  let q := n / (d + 1)
  let r := n % (d + 1)
  have hdiv : (d + 1) * q + r = n := Nat.div_add_mod n (d + 1)
  have hr : r < d + 1 := Nat.mod_lt n (Nat.succ_pos d)
  have hq : Nat.log2 (C * (d + 1) ^ d) + 1 ≤ q := by
    have : (d + 1) * (Nat.log2 (C * (d + 1) ^ d) + 1) ≤ (d + 1) * q + r := by
      simpa [polyTwoPowThreshold, hdiv] using hn
    by_contra hlt
    push Not at hlt
    have : (d + 1) * q + r < (d + 1) * (Nat.log2 (C * (d + 1) ^ d) + 1) := by
      have h1 : q + 1 ≤ Nat.log2 (C * (d + 1) ^ d) + 1 := hlt
      have h2 : (d + 1) * (q + 1) ≤ (d + 1) * (Nat.log2 (C * (d + 1) ^ d) + 1) :=
        Nat.mul_le_mul_left _ h1
      have h3 : (d + 1) * q + r < (d + 1) * (q + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      omega
    omega
  have hC : C * (d + 1) ^ d ≤ 2 ^ q :=
    (Nat.le_of_lt (lt_two_pow_log2_succ _)).trans (Nat.pow_le_pow_right (by decide) hq)
  have hn1 : n + 1 ≤ (d + 1) * (q + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hqpow : (q + 1) ^ d ≤ (2 ^ q) ^ d := Nat.pow_le_pow_left (succ_le_two_pow q) d
  have hmul : (d + 1) * q ≤ n := by omega
  calc C * (n + 1) ^ d
      ≤ C * ((d + 1) * (q + 1)) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hn1 d)
    _ = (C * (d + 1) ^ d) * (q + 1) ^ d := by rw [Nat.mul_pow]; ring
    _ ≤ 2 ^ q * (2 ^ q) ^ d := Nat.mul_le_mul hC hqpow
    _ = 2 ^ ((d + 1) * q) := by
        rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hmul

/-- Explicit closed-form threshold above which `C * (Nat.log2 x + 1)^d ≤ x`. -/
def polyLogThreshold (C d : ℕ) : ℕ :=
  2 ^ (polyTwoPowThreshold C d)

/-- For all `x ≥ polyLogThreshold C d`, `C * (Nat.log2 x + 1)^d ≤ x`. -/
theorem polyLog_le_linear (C d x : ℕ) (hx : polyLogThreshold C d ≤ x) :
    C * (Nat.log2 x + 1) ^ d ≤ x := by
  have hxpos : x ≠ 0 := by
    have : 1 ≤ polyLogThreshold C d := Nat.one_le_two_pow
    omega
  have hlog : polyTwoPowThreshold C d ≤ Nat.log2 x := (Nat.le_log2 hxpos).mpr hx
  exact (poly_le_two_pow C d (Nat.log2 x) hlog).trans (Nat.log2_self_le hxpos)

/-! ### 2. Polynomial-Scale Growth (`PolyBdd`, `LogBdd`) and Propositional `Hilbert` Systems -/

section PolyBdd

variable {ι : Type} {n : ι → ℕ} {g h a b : ι → ℕ}

/-- `g` is bounded by a polynomial in `n + 1`. -/
def PolyBdd (n g : ι → ℕ) : Prop := ∃ C d : ℕ, ∀ i, g i ≤ C * (n i + 1) ^ d

theorem PolyBdd.mono (hh : PolyBdd n h) (hgh : ∀ i, g i ≤ h i) : PolyBdd n g := by
  obtain ⟨C, d, hC⟩ := hh
  exact ⟨C, d, fun i => (hgh i).trans (hC i)⟩

theorem PolyBdd.const (c : ℕ) : PolyBdd n fun _ => c := ⟨c, 0, fun _ => by simp⟩

theorem PolyBdd.scale : PolyBdd n n := ⟨1, 1, fun i => by rw [pow_one]; omega⟩

theorem PolyBdd.add (hg : PolyBdd n g) (hh : PolyBdd n h) : PolyBdd n fun i => g i + h i := by
  obtain ⟨C, d, hC⟩ := hg
  obtain ⟨C', d', hC'⟩ := hh
  refine ⟨C + C', d + d', fun i => ?_⟩
  have h1 : (n i + 1) ^ d ≤ (n i + 1) ^ (d + d') := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (n i + 1) ^ d' ≤ (n i + 1) ^ (d + d') := Nat.pow_le_pow_right (by omega) (by omega)
  calc g i + h i ≤ C * (n i + 1) ^ d + C' * (n i + 1) ^ d' := Nat.add_le_add (hC i) (hC' i)
    _ ≤ C * (n i + 1) ^ (d + d') + C' * (n i + 1) ^ (d + d') :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (C + C') * (n i + 1) ^ (d + d') := by ring

theorem PolyBdd.mul (hg : PolyBdd n g) (hh : PolyBdd n h) : PolyBdd n fun i => g i * h i := by
  obtain ⟨C, d, hC⟩ := hg
  obtain ⟨C', d', hC'⟩ := hh
  refine ⟨C * C', d + d', fun i => ?_⟩
  calc g i * h i ≤ C * (n i + 1) ^ d * (C' * (n i + 1) ^ d') := Nat.mul_le_mul (hC i) (hC' i)
    _ = C * C' * (n i + 1) ^ (d + d') := by rw [pow_add]; ring

theorem PolyBdd.pow (hg : PolyBdd n g) (e : ℕ) : PolyBdd n fun i => g i ^ e := by
  induction e with
  | zero => exact (PolyBdd.const 1).mono fun i => by simp
  | succ e ih => exact (ih.mul hg).mono fun i => (pow_succ _ _).le

/-- A polynomial of a polynomially bounded function is polynomially bounded. -/
theorem PolyBdd.poly (hg : PolyBdd n g) (c d : ℕ) : PolyBdd n fun i => c * (g i + 1) ^ d :=
  (PolyBdd.const c).mul ((hg.add (PolyBdd.const 1)).pow d)

/-- Transitivity under polynomial change of scale. -/
theorem PolyBdd.comp {n₁ n₂ g : ι → ℕ} (hg : PolyBdd n₁ g) (hn : PolyBdd n₂ n₁) :
    PolyBdd n₂ g := by
  obtain ⟨C, d, hC⟩ := hg
  exact (hn.poly C d).mono hC

theorem PolyBdd.comap {κ : Type} {n' : κ → ℕ} (u : κ → ι) (hu : ∀ j, n (u j) ≤ n' j)
    (hg : PolyBdd n g) : PolyBdd n' fun j => g (u j) := by
  obtain ⟨C, d, hC⟩ := hg
  exact ⟨C, d, fun j => (hC (u j)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hu j; omega) _))⟩

/-- A function polynomially bounded in `Nat.log2 (M i)` is eventually below `M i` whenever `M`
tends to `∞` along `l`. -/
theorem PolyBdd.eventually_le_of_unbounded {l : Filter ι} {M g : ι → ℕ}
    (hM : ∀ K : ℕ, ∀ᶠ i in l, K ≤ M i) (hg : PolyBdd (fun i => Nat.log2 (M i)) g) :
    ∀ᶠ i in l, g i ≤ M i := by
  obtain ⟨C, d, hC⟩ := hg
  exact (hM (polyLogThreshold C d)).mono fun i hi =>
    (hC i).trans (polyLog_le_linear C d (M i) hi)

/-- A polylogarithmic function is eventually below the identity. -/
theorem PolyBdd.eventually_le {g : ℕ → ℕ} (hg : PolyBdd Nat.log2 g) :
    ∀ᶠ k in atTop, g k ≤ k :=
  hg.eventually_le_of_unbounded eventually_ge_atTop

/-- The bit length of `b` is polynomially bounded. -/
def LogBdd (n b : ι → ℕ) : Prop := PolyBdd n fun i => Nat.log2 (b i)

theorem PolyBdd.logBdd (hg : PolyBdd n g) : LogBdd n g := PolyBdd.mono hg fun _ => log2_le_self _

theorem LogBdd.mono (hb : LogBdd n b) (h : ∀ i, a i ≤ b i) : LogBdd n a :=
  PolyBdd.mono hb fun i => log2_mono (h i)

theorem LogBdd.const (c : ℕ) : LogBdd n fun _ => c := PolyBdd.const _

theorem LogBdd.add (ha : LogBdd n a) (hb : LogBdd n b) : LogBdd n fun i => a i + b i :=
  PolyBdd.mono (PolyBdd.add (PolyBdd.add ha hb) (PolyBdd.const 1)) fun _ => log2_add_le _ _

theorem LogBdd.mul (ha : LogBdd n a) (hb : LogBdd n b) : LogBdd n fun i => a i * b i :=
  PolyBdd.mono (PolyBdd.add (PolyBdd.add ha hb) (PolyBdd.const 1)) fun _ => log2_mul_le _ _

theorem LogBdd.pow (ha : LogBdd n a) (e : ℕ) : LogBdd n fun i => a i ^ e :=
  PolyBdd.mono (PolyBdd.mul (PolyBdd.const e) (PolyBdd.add ha (PolyBdd.const 1)))
    fun _ => log2_pow_le _ _

theorem LogBdd.poly (ha : LogBdd n a) (c d : ℕ) : LogBdd n fun i => c * (a i + 1) ^ d :=
  (LogBdd.const c).mul ((ha.add (LogBdd.const 1)).pow d)

theorem LogBdd.comp {n₁ n₂ b : ι → ℕ} (hb : LogBdd n₁ b) (hn : PolyBdd n₂ n₁) : LogBdd n₂ b :=
  PolyBdd.comp hb hn

theorem LogBdd.comap {κ : Type} {n' : κ → ℕ} (u : κ → ι) (hu : ∀ j, n (u j) ≤ n' j)
    (hb : LogBdd n b) : LogBdd n' fun j => b (u j) :=
  PolyBdd.comap u hu hb

theorem logBdd_id : LogBdd Nat.log2 fun k => k := PolyBdd.scale

end PolyBdd

/-- Joint logarithmic scale `Nat.log2 x.1 + Nat.log2 x.2` on pairs `(x.1, x.2) : ℕ × ℕ`. -/
abbrev pairLogScale (x : ℕ × ℕ) : ℕ := Nat.log2 x.1 + Nat.log2 x.2

/-- A shared propositional sentence language (`bot`, `imp`) with standard derived connectives. -/
structure PropLang where
  Sent : Type
  bot : Sent
  imp : Sent → Sent → Sent

namespace PropLang

variable (L : PropLang)

def neg (φ : L.Sent) : L.Sent := L.imp φ L.bot
def top : L.Sent := L.imp L.bot L.bot
def conj (φ ψ : L.Sent) : L.Sent := L.neg (L.imp φ (L.neg ψ))
def disj (φ ψ : L.Sent) : L.Sent := L.imp (L.neg φ) ψ
def iff (φ ψ : L.Sent) : L.Sent := L.conj (L.imp φ ψ) (L.imp ψ φ)

end PropLang

/-- Provability closed under modus ponens and containing the axioms K, S, and double-negation
elimination. -/
structure Hilbert (L : PropLang) where
  Thm : L.Sent → Prop
  ax_k : ∀ φ ψ, Thm (L.imp φ (L.imp ψ φ))
  ax_s : ∀ φ ψ χ, Thm (L.imp (L.imp φ (L.imp ψ χ)) (L.imp (L.imp φ ψ) (L.imp φ χ)))
  ax_dne : ∀ φ, Thm (L.imp (L.neg (L.neg φ)) φ)
  mp : ∀ {φ ψ}, Thm (L.imp φ ψ) → Thm φ → Thm ψ

namespace Hilbert

variable {L : PropLang} (H : Hilbert L) {φ ψ χ γ : L.Sent}

theorem id (φ : L.Sent) : H.Thm (L.imp φ φ) :=
  H.mp (H.mp (H.ax_s φ (L.imp φ φ) φ) (H.ax_k φ (L.imp φ φ))) (H.ax_k φ φ)

theorem mp_under (h1 : H.Thm (L.imp φ (L.imp ψ χ))) (h2 : H.Thm (L.imp φ ψ)) :
    H.Thm (L.imp φ χ) :=
  H.mp (H.mp (H.ax_s φ ψ χ) h1) h2

theorem comp (h1 : H.Thm (L.imp φ ψ)) (h2 : H.Thm (L.imp ψ χ)) : H.Thm (L.imp φ χ) :=
  H.mp_under (H.mp (H.ax_k (L.imp ψ χ) φ) h2) h1

theorem flip (h : H.Thm (L.imp φ (L.imp ψ χ))) : H.Thm (L.imp ψ (L.imp φ χ)) :=
  H.comp (H.ax_k ψ φ) (H.mp (H.ax_s φ ψ χ) h)

theorem comp_thm (φ ψ χ : L.Sent) :
    H.Thm (L.imp (L.imp φ ψ) (L.imp (L.imp ψ χ) (L.imp φ χ))) :=
  H.flip (H.comp (H.ax_k (L.imp ψ χ) φ) (H.ax_s φ ψ χ))

theorem flip_thm (φ ψ χ : L.Sent) :
    H.Thm (L.imp (L.imp φ (L.imp ψ χ)) (L.imp ψ (L.imp φ χ))) :=
  H.comp (H.ax_s φ ψ χ) (H.mp (H.comp_thm ψ (L.imp φ ψ) (L.imp φ χ)) (H.ax_k ψ φ))

theorem efq (φ : L.Sent) : H.Thm (L.imp L.bot φ) :=
  H.comp (H.ax_k L.bot (L.neg φ)) (H.ax_dne φ)

theorem imp_of_neg (φ ψ : L.Sent) : H.Thm (L.imp (L.neg φ) (L.imp φ ψ)) :=
  H.flip (H.comp (H.flip (H.id (L.neg φ)))
    (H.mp (H.ax_s (L.neg φ) L.bot ψ) (H.mp (H.ax_k (L.imp L.bot ψ) (L.neg φ)) (H.efq ψ))))

theorem conj_left (φ ψ : L.Sent) : H.Thm (L.imp (L.conj φ ψ) φ) :=
  H.comp (H.mp (H.comp_thm (L.neg φ) (L.imp φ (L.neg ψ)) L.bot) (H.imp_of_neg φ (L.neg ψ)))
    (H.ax_dne φ)

theorem conj_right (φ ψ : L.Sent) : H.Thm (L.imp (L.conj φ ψ) ψ) :=
  H.comp (H.mp (H.comp_thm (L.neg ψ) (L.imp φ (L.neg ψ)) L.bot) (H.ax_k (L.neg ψ) φ))
    (H.ax_dne ψ)

theorem conj_intro (φ ψ : L.Sent) : H.Thm (L.imp φ (L.imp ψ (L.conj φ ψ))) :=
  H.comp (H.flip (H.id (L.imp φ (L.neg ψ)))) (H.flip_thm (L.imp φ (L.neg ψ)) ψ L.bot)

theorem conj_under (h1 : H.Thm (L.imp γ φ)) (h2 : H.Thm (L.imp γ ψ)) :
    H.Thm (L.imp γ (L.conj φ ψ)) :=
  H.mp_under (H.comp h1 (H.conj_intro φ ψ)) h2

/-- Discharge a list of proven premises into an iterated implication `xs.foldr L.imp β`. -/
theorem foldr_imp :
    ∀ (xs : List L.Sent) {β : L.Sent},
      (∀ x ∈ xs, H.Thm x) → H.Thm (xs.foldr L.imp β) → H.Thm β
  | [], _, _, hb => hb
  | x :: xs, _, hx, hb =>
    foldr_imp xs (fun y hy => hx y (List.mem_cons_of_mem x hy))
      (H.mp hb (hx x (List.mem_cons_self ..)))

end Hilbert

/-! ### 3. Sized Languages, Proof Systems, and Sound Interpretations -/

/-- A propositional language equipped with a syntactic size on sentences. -/
structure SizedLang extends PropLang where
  size : Sent → ℕ
  c_size : ℕ
  size_bot : size bot ≤ c_size
  size_imp : ∀ φ ψ, size (imp φ ψ) ≤ size φ + size ψ + c_size

/-- Embed any `PropLang` as a `SizedLang` in which every sentence has size `0` (for proof systems
with formula-size-independent axiom costs). -/
def PropLang.zeroSized (L : PropLang) : SizedLang where
  toPropLang := L
  size := fun _ => 0
  c_size := 0
  size_bot := le_rfl
  size_imp := fun _ _ => le_rfl

/-- A family of sentences of polynomially bounded size. -/
def Small {ι : Type} (L : SizedLang) (n : ι → ℕ) (φ : ι → L.Sent) : Prop :=
  PolyBdd n fun i => L.size (φ i)

theorem Small.zeroSized {ι : Type} (L : PropLang) (n : ι → ℕ) (φ : ι → L.Sent) :
    Small L.zeroSized n φ :=
  ⟨0, 0, fun _ => le_rfl⟩

/-- The language of polynomially sized families of sentences, with pointwise connectives. -/
def famLang {ι : Type} (L : SizedLang) (n : ι → ℕ) : PropLang where
  Sent := {φ : ι → L.Sent // Small L n φ}
  bot := ⟨fun _ => L.bot, PolyBdd.mono (PolyBdd.const L.c_size) fun _ => L.size_bot⟩
  imp φ ψ := ⟨fun i => L.imp (φ.1 i) (ψ.1 i),
    PolyBdd.mono (PolyBdd.add (PolyBdd.add φ.2 ψ.2) (PolyBdd.const L.c_size))
      fun _ => L.size_imp _ _⟩

/-- Lift any sentence family over `L : PropLang` into `(famLang L.zeroSized n).Sent`. -/
def PropLang.zeroFam {ι : Type} (L : PropLang) {n : ι → ℕ} (φ : ι → L.Sent) :
    (famLang L.zeroSized n).Sent :=
  ⟨φ, Small.zeroSized L n φ⟩

/-- Families of sentences indexed by a budget `k : ℕ`, of size polylogarithmic in `k`. -/
abbrev SizedLang.logFam (L : SizedLang) : PropLang := famLang L Nat.log2

/-- Families of sentences indexed by `(k, b) : ℕ × ℕ`, of size polynomial in
`Nat.log2 k + Nat.log2 b`. -/
abbrev SizedLang.pairFam (L : SizedLang) : PropLang := famLang L pairLogScale

/-- A resource-bounded Hilbert system: `ThmAt k φ` says that `φ` has a proof of length at most
`k`, and each axiom has a proof of length polynomial in the sizes of the sentences involved. -/
structure SizedProp (L : SizedLang) where
  ThmAt : ℕ → L.Sent → Prop
  c_mp : ℕ
  thm_mono : ∀ {a b φ}, a ≤ b → ThmAt a φ → ThmAt b φ
  ax_k : ∃ c d : ℕ, ∀ φ ψ,
    ThmAt (c * (L.size φ + L.size ψ + 1) ^ d) (L.imp φ (L.imp ψ φ))
  ax_s : ∃ c d : ℕ, ∀ φ ψ χ, ThmAt (c * (L.size φ + L.size ψ + L.size χ + 1) ^ d)
    (L.imp (L.imp φ (L.imp ψ χ)) (L.imp (L.imp φ ψ) (L.imp φ χ)))
  ax_dne : ∃ c d : ℕ, ∀ φ, ThmAt (c * (L.size φ + 1) ^ d) (L.imp (L.neg (L.neg φ)) φ)
  mp : ∀ {a b φ ψ}, ThmAt a (L.imp φ ψ) → ThmAt b φ → ThmAt (a + b + c_mp) ψ

/-- A resource-bounded proof system with an internal provability predicate `Box k φ`, in which the
length of every law is polynomial in the sizes of the sentences and the bit lengths of the budgets
involved, and `E` bounds the length of external necessitation. -/
structure SizedSystem (L : SizedLang) extends SizedProp L where
  Box : ℕ → L.Sent → L.Sent
  E : ℕ → ℕ
  E_le : ∃ c d : ℕ, ∀ a, E a ≤ c * (a + 1) ^ d
  size_box : ∃ c d : ℕ, ∀ a φ, L.size (Box a φ) ≤ c * (Nat.log2 a + L.size φ + 1) ^ d
  box_mono : ∃ c d : ℕ, ∀ a b φ, a ≤ b →
    ThmAt (c * (Nat.log2 b + L.size φ + 1) ^ d) (L.imp (Box a φ) (Box b φ))
  box_dist : ∃ c d : ℕ, ∀ a b φ ψ,
    ThmAt (c * (Nat.log2 a + Nat.log2 b + L.size φ + L.size ψ + 1) ^ d)
      (L.imp (Box a (L.imp φ ψ)) (L.imp (Box b φ) (Box (a + b + c_mp) ψ)))
  ext_nec : ∀ {a φ}, ThmAt a φ → ThmAt (E a) (Box a φ)
  inner_nec : ∃ c d : ℕ, ∀ a φ,
    ThmAt (c * (Nat.log2 a + L.size φ + 1) ^ d) (L.imp (Box a φ) (Box (E a) (Box a φ)))
  /-- Parametric `Box`-guarded diagonalization: `ψ` equivalent to `Box b ψ → p`. -/
  diag : ∃ c d : ℕ, ∀ b p, ∃ ψ, L.size ψ ≤ c * (Nat.log2 b + L.size p + 1) ^ d ∧
    ThmAt (c * (Nat.log2 b + L.size p + 1) ^ d) (L.imp ψ (L.imp (Box b ψ) p)) ∧
    ThmAt (c * (Nat.log2 b + L.size p + 1) ^ d) (L.imp (L.imp (Box b ψ) p) ψ)

instance {L : SizedLang} : CoeOut (SizedSystem L) (SizedProp L) := ⟨SizedSystem.toSizedProp⟩

/-- A sound truth interpretation for `S : SizedProp L`, guaranteeing consistency and faithful
propositional semantics of `bot` and `imp`. -/
structure SoundInterp {L : SizedLang} (S : SizedProp L) where
  Holds : L.Sent → Prop
  sound : ∀ {k φ}, S.ThmAt k φ → Holds φ
  not_bot : ¬ Holds L.bot
  holds_imp : ∀ {φ ψ}, Holds (L.imp φ ψ) ↔ (Holds φ → Holds ψ)

theorem SoundInterp.consistent {L : SizedLang} {S : SizedProp L} (I : SoundInterp S) :
    ∀ k, ¬ S.ThmAt k L.bot :=
  fun _ h => I.not_bot (I.sound h)

theorem SoundInterp.holds_neg {L : SizedLang} {S : SizedProp L} (I : SoundInterp S)
    {φ : L.Sent} : I.Holds (L.neg φ) ↔ ¬ I.Holds φ := by
  simp only [PropLang.neg, I.holds_imp]
  exact ⟨fun h hp => I.not_bot (h hp), fun h hp => False.elim (h hp)⟩

theorem SoundInterp.holds_conj {L : SizedLang} {S : SizedProp L} (I : SoundInterp S)
    {φ ψ : L.Sent} : I.Holds (L.conj φ ψ) ↔ (I.Holds φ ∧ I.Holds ψ) := by
  simp only [PropLang.conj, I.holds_neg, I.holds_imp]
  tauto

namespace SizedProp

variable {L : SizedLang} (S : SizedProp L) {ι : Type}

/-- `φ` has proofs of length polynomial in the scale `n`, eventually along `l`. -/
def Short (l : Filter ι) (n : ι → ℕ) (φ : ι → L.Sent) : Prop :=
  ∃ g : ι → ℕ, PolyBdd n g ∧ ∀ᶠ i in l, S.ThmAt (g i) (φ i)

/-- Short provability of polynomially sized families is a Hilbert system. -/
def hilbert (l : Filter ι) (n : ι → ℕ) : Hilbert (famLang L n) where
  Thm φ := S.Short l n φ.1
  ax_k φ ψ := by
    obtain ⟨c, d, h⟩ := S.ax_k
    exact ⟨_, (PolyBdd.add φ.2 ψ.2).poly c d, Eventually.of_forall fun _ => h _ _⟩
  ax_s φ ψ χ := by
    obtain ⟨c, d, h⟩ := S.ax_s
    exact ⟨_, (PolyBdd.add (PolyBdd.add φ.2 ψ.2) χ.2).poly c d,
      Eventually.of_forall fun _ => h _ _ _⟩
  ax_dne φ := by
    obtain ⟨c, d, h⟩ := S.ax_dne
    exact ⟨_, PolyBdd.poly φ.2 c d, Eventually.of_forall fun _ => h _⟩
  mp := by
    rintro φ ψ ⟨g, hg, h⟩ ⟨g', hg', h'⟩
    exact ⟨fun i => g i + g' i + S.c_mp, (hg.add hg').add (PolyBdd.const _), by
      filter_upwards [h, h'] with i hi hi' using S.mp hi hi'⟩

variable {l : Filter ι} {n : ι → ℕ}

theorem thm_of {g : ι → ℕ} (hg : PolyBdd n g) {φ : (famLang L n).Sent}
    (h : ∀ᶠ i in l, S.ThmAt (g i) (φ.1 i)) : (S.hilbert l n).Thm φ :=
  show S.Short l n φ.1 from ⟨g, hg, h⟩

theorem thm_filter_mono {l' : Filter ι} (hl : l' ≤ l) {φ : (famLang L n).Sent}
    (h : (S.hilbert l n).Thm φ) : (S.hilbert l' n).Thm φ := by
  obtain ⟨g, hg, e⟩ := h
  exact S.thm_of hg (e.filter_mono hl)

end SizedProp

namespace SizedSystem

variable {L : SizedLang} (S : SizedSystem L) {ι : Type} {l : Filter ι} {n : ι → ℕ}

/-- The box of a polynomially sized family at budgets of polynomial bit length. -/
def box (b : ι → ℕ) (hb : LogBdd n b) (φ : (famLang L n).Sent) : (famLang L n).Sent :=
  ⟨fun i => S.Box (b i) (φ.1 i), by
    obtain ⟨c, d, h⟩ := S.size_box
    exact PolyBdd.mono ((PolyBdd.add hb φ.2).poly c d) fun _ => h _ _⟩

theorem polyBdd_E {g : ι → ℕ} (hg : PolyBdd n g) : PolyBdd n fun i => S.E (g i) := by
  obtain ⟨c, d, h⟩ := S.E_le
  exact PolyBdd.mono (hg.poly c d) fun _ => h _

theorem logBdd_E {b : ι → ℕ} (hb : LogBdd n b) : LogBdd n fun i => S.E (b i) := by
  obtain ⟨c, d, h⟩ := S.E_le
  exact (hb.poly c d).mono fun _ => h _

theorem short_box_mono {a b : ι → ℕ} (ha : LogBdd n a) (hb : LogBdd n b)
    (hab : ∀ᶠ i in l, a i ≤ b i) (φ : (famLang L n).Sent) :
    (S.hilbert l n).Thm ((famLang L n).imp (S.box a ha φ) (S.box b hb φ)) := by
  obtain ⟨c, d, h⟩ := S.box_mono
  exact S.thm_of ((PolyBdd.add hb φ.2).poly c d) (hab.mono fun _ hi => h _ _ _ hi)

theorem short_box_dist {a b : ι → ℕ} (ha : LogBdd n a) (hb : LogBdd n b)
    (φ ψ : (famLang L n).Sent) :
    (S.hilbert l n).Thm ((famLang L n).imp (S.box a ha ((famLang L n).imp φ ψ))
      ((famLang L n).imp (S.box b hb φ)
        (S.box (fun i => a i + b i + S.c_mp) ((ha.add hb).add (LogBdd.const _)) ψ))) := by
  obtain ⟨c, d, h⟩ := S.box_dist
  exact S.thm_of ((PolyBdd.add (PolyBdd.add (PolyBdd.add ha hb) φ.2) ψ.2).poly c d)
    (Eventually.of_forall fun _ => h _ _ _ _)

/-- A proof of `φ → ψ` of length `g` turns a box of `φ` into a box of `ψ` at a budget larger
by `g + c_mp`. -/
theorem short_box_map {g : ι → ℕ} (hg : PolyBdd n g) {φ ψ : (famLang L n).Sent}
    (h : ∀ᶠ i in l, S.ThmAt (g i) (L.imp (φ.1 i) (ψ.1 i))) {b : ι → ℕ} (hb : LogBdd n b) :
    (S.hilbert l n).Thm ((famLang L n).imp (S.box b hb φ)
      (S.box (fun i => g i + b i + S.c_mp) ((hg.logBdd.add hb).add (LogBdd.const _)) ψ)) :=
  (S.hilbert l n).mp (S.short_box_dist hg.logBdd hb φ ψ)
    (S.thm_of (φ := S.box g hg.logBdd ((famLang L n).imp φ ψ))
      (S.polyBdd_E hg) (h.mono fun _ hi => S.ext_nec hi))

/-! ### 4. Critch's Parametric Bounded Löb Theorem -/

/-- **Parametric Bounded Löb, fit form.** If `Box (f i) (p i) → p i` has short proofs, there is
a polynomially bounded `g` such that `p i` has a proof of length `b i + E (b i) + c_mp` for every
budget `b i` that is at least `g i` and for which `2 * b i + E (b i) + 2 * c_mp ≤ f i`. -/
theorem lob (p : (famLang L n).Sent) {b f : ι → ℕ} (hb : LogBdd n b) (hf : LogBdd n f)
    (h : (S.hilbert l n).Thm ((famLang L n).imp (S.box f hf p) p)) :
    ∃ g : ι → ℕ, PolyBdd n g ∧ ∀ᶠ i in l, g i ≤ b i →
      2 * b i + S.E (b i) + 2 * S.c_mp ≤ f i → S.ThmAt (b i + S.E (b i) + S.c_mp) (p.1 i) := by
  obtain ⟨cd, dd, hdiag⟩ := S.diag
  obtain ⟨cn, dn, hnec⟩ := S.inner_nec
  choose ψ₀ hsize hfwd hbwd using fun i => hdiag (b i) (p.1 i)
  set Ld : ι → ℕ := fun i => cd * (Nat.log2 (b i) + L.size (p.1 i) + 1) ^ dd
  have hLd : PolyBdd n Ld := (PolyBdd.add hb p.2).poly cd dd
  let ψ : (famLang L n).Sent := ⟨ψ₀, PolyBdd.mono hLd hsize⟩
  let s : Set ι := {i | Ld i + b i + S.c_mp + S.E (b i) + S.c_mp ≤ f i}
  let H := S.hilbert (l ⊓ 𝓟 s) n
  let Bψ := S.box b hb ψ
  have hEb := S.logBdd_E hb
  have hm₁ : LogBdd n fun i => Ld i + b i + S.c_mp := (hLd.logBdd.add hb).add (LogBdd.const _)
  have hm₂ : LogBdd n fun i => Ld i + b i + S.c_mp + S.E (b i) + S.c_mp :=
    (hm₁.add hEb).add (LogBdd.const _)
  have h2 : H.Thm ((famLang L n).imp Bψ (S.box _ hm₁ ((famLang L n).imp Bψ p))) :=
    S.short_box_map (φ := ψ) (ψ := (famLang L n).imp Bψ p) hLd (Eventually.of_forall hfwd) hb
  have h3 := H.comp h2 (S.short_box_dist hm₁ hEb Bψ p)
  have hin : H.Thm ((famLang L n).imp Bψ (S.box _ hEb Bψ)) :=
    S.thm_of ((PolyBdd.add hb ψ.2).poly cn dn) (Eventually.of_forall fun i => hnec _ _)
  have h4 := H.mp_under h3 hin
  have hmono : H.Thm ((famLang L n).imp (S.box _ hm₂ p) (S.box f hf p)) :=
    S.short_box_mono hm₂ hf (eventually_inf_principal.mpr (Eventually.of_forall fun _ hi => hi)) p
  have h6 : H.Thm ((famLang L n).imp Bψ p) :=
    H.comp (H.comp h4 hmono) (S.thm_filter_mono inf_le_left h)
  have hbwd' : H.Thm ((famLang L n).imp ((famLang L n).imp Bψ p) ψ) :=
    S.thm_of hLd (Eventually.of_forall hbwd)
  obtain ⟨g₇, hg₇, e₇⟩ := H.mp hbwd' h6
  obtain ⟨g₆, hg₆, e₆⟩ := h6
  refine ⟨fun i => g₆ i + g₇ i + Ld i, (hg₆.add hg₇).add hLd, ?_⟩
  filter_upwards [eventually_inf_principal.mp e₆, eventually_inf_principal.mp e₇]
    with i h6i h7i hfit hout
  have hs : i ∈ s := by
    show Ld i + b i + S.c_mp + S.E (b i) + S.c_mp ≤ f i
    omega
  have hψ : S.ThmAt (b i) (ψ₀ i) := S.thm_mono (by omega) (h7i hs)
  exact S.thm_mono (by omega) (S.mp (h6i hs) (S.ext_nec hψ))

/-- **Parametric Bounded Löb along an unbounded scale `M : ι → ℕ`.** For families indexed by `ι`
with scale `Nat.log2 (M i)` where `M` grows without bound along `l`: if `Box (f i) (p i) → p i`
has proofs of length polynomial in `Nat.log2 (M i)` and `f` eventually dominates every such
polynomial, then `p i` eventually has a proof of polynomial length in `Nat.log2 (M i)` below
`f i`. -/
theorem lob_unbounded {M : ι → ℕ} (hM : ∀ K : ℕ, ∀ᶠ i in l, K ≤ M i)
    (p : (famLang L (fun i => Nat.log2 (M i))).Sent)
    {f : ι → ℕ} (hf : LogBdd (fun i => Nat.log2 (M i)) f)
    (hdom : ∀ g, PolyBdd (fun i => Nat.log2 (M i)) g → ∀ᶠ i in l, g i ≤ f i)
    (h : (S.hilbert l (fun i => Nat.log2 (M i))).Thm
      ((famLang L (fun i => Nat.log2 (M i))).imp (S.box f hf p) p)) :
    ∃ g : ι → ℕ, PolyBdd (fun i => Nat.log2 (M i)) g ∧
      ∀ᶠ i in l, g i ≤ f i ∧ S.ThmAt (g i) (p.1 i) := by
  let sc : ι → ℕ := fun i => Nat.log2 (M i)
  let n' : ι × ℕ → ℕ := fun x => sc x.1 + Nat.log2 x.2
  have hfst : ∀ x : ι × ℕ, sc x.1 ≤ n' x := fun _ => Nat.le_add_right _ _
  let p' : (famLang L n').Sent := ⟨fun x => p.1 x.1, PolyBdd.comap Prod.fst hfst p.2⟩
  have hb' : LogBdd n' Prod.snd := PolyBdd.mono PolyBdd.scale fun _ => Nat.le_add_left _ _
  have hf' : LogBdd n' fun x => f x.1 := PolyBdd.comap Prod.fst hfst hf
  have h' : (S.hilbert (comap Prod.fst l) n').Thm
      ((famLang L n').imp (S.box _ hf' p') p') := by
    obtain ⟨g, hg, e⟩ := h
    exact S.thm_of (hg.comap Prod.fst hfst) (e.comap Prod.fst)
  obtain ⟨g, ⟨C, d, hC⟩, e⟩ := S.lob p' hb' hf' h'
  let β : ι → ℕ := fun i => (sc i + 1) ^ (d + 1)
  have hβ : PolyBdd sc β := (PolyBdd.scale.add (PolyBdd.const 1)).pow (d + 1)
  have hEβ : PolyBdd sc fun i => S.E (β i) := S.polyBdd_E hβ
  have htarget : PolyBdd sc fun i => 2 * β i + S.E (β i) + 2 * S.c_mp :=
    (((PolyBdd.const 2).mul hβ).add hEβ).add (PolyBdd.const _)
  refine ⟨fun i => β i + S.E (β i) + S.c_mp, (hβ.add hEβ).add (PolyBdd.const _), ?_⟩
  filter_upwards [eventually_comap.mp e, hdom _ htarget,
    hM (2 ^ (C * (d + 2) ^ d))] with i hi hdi hbig
  have hM0 : M i ≠ 0 := by
    have : 1 ≤ 2 ^ (C * (d + 2) ^ d) := Nat.one_le_two_pow
    omega
  have hN : C * (d + 2) ^ d ≤ sc i := (Nat.le_log2 hM0).mpr hbig
  have hloglog : Nat.log2 (sc i + 1) + 1 ≤ sc i + 1 :=
    (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
  have hlogβ : Nat.log2 (β i) ≤ (d + 1) * (sc i + 1) :=
    (log2_pow_le _ _).trans (Nat.mul_le_mul_left _ hloglog)
  have hfit : g (i, β i) ≤ β i := by
    have e1 : (d + 2) * (sc i + 1) = (d + 1) * (sc i + 1) + (sc i + 1) := by ring
    calc g (i, β i) ≤ C * (sc i + Nat.log2 (β i) + 1) ^ d := hC (i, β i)
      _ ≤ C * ((d + 2) * (sc i + 1)) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = C * (d + 2) ^ d * (sc i + 1) ^ d := by rw [Nat.mul_pow]; ring
      _ ≤ (sc i + 1) * (sc i + 1) ^ d := Nat.mul_le_mul_right _ (by omega)
      _ = β i := by simp only [β]; ring
  exact ⟨by omega, hi (i, β i) rfl hfit hdi⟩

/-- **Parametric Bounded Löb (`lob_atTop`).** For families indexed by `k : ℕ` with polylogarithmic
sizes: if `Box (f k) (p k) → p k` has proofs of polylogarithmic length and `f` eventually exceeds
every polylogarithmic function, then `p k` eventually has a proof of polylogarithmic length below
`f k`. -/
theorem lob_atTop (p : L.logFam.Sent) {f : ℕ → ℕ} (hf : LogBdd Nat.log2 f)
    (hdom : ∀ g, PolyBdd Nat.log2 g → ∀ᶠ k in atTop, g k ≤ f k)
    (h : (S.hilbert atTop Nat.log2).Thm (L.logFam.imp (S.box f hf p) p)) :
    ∃ g : ℕ → ℕ, PolyBdd Nat.log2 g ∧ ∀ᶠ k in atTop, g k ≤ f k ∧ S.ThmAt (g k) (p.1 k) :=
  S.lob_unbounded eventually_ge_atTop p hf hdom h

/-- **Löb at the identity budget.** If `Box k (A k) → A k` has proofs of polylogarithmic
length, then `A k` eventually has a proof of length at most `k`. -/
theorem lob_self (A : L.logFam.Sent)
    (h : (S.hilbert atTop Nat.log2).Thm (L.logFam.imp (S.box _ logBdd_id A) A)) :
    ∀ᶠ k in atTop, S.ThmAt k (A.1 k) := by
  obtain ⟨g, -, e⟩ := S.lob_atTop A logBdd_id (fun _ hg => hg.eventually_le) h
  exact e.mono fun _ hk => S.thm_mono hk.1 hk.2

/-- **Mutual Löb.** If `A k` follows from `Box k (B k)` and `B k` from `Box k (A k)`, both with
proofs of polylogarithmic length, then `A k` and `B k` eventually have proofs of length at most
`k`. -/
theorem mutual_lob (A B : L.logFam.Sent)
    (hA : (S.hilbert atTop Nat.log2).Thm (L.logFam.imp (S.box _ logBdd_id B) A))
    (hB : (S.hilbert atTop Nat.log2).Thm (L.logFam.imp (S.box _ logBdd_id A) B)) :
    ∀ᶠ k in atTop, S.ThmAt k (A.1 k) ∧ S.ThmAt k (B.1 k) := by
  let H := S.hilbert atTop Nat.log2
  let P := L.logFam.conj A B
  obtain ⟨gL, hgL, eL⟩ := H.conj_left A B
  obtain ⟨gR, hgR, eR⟩ := H.conj_right A B
  let π : ℕ → ℕ := fun k => gL k + gR k + S.c_mp
  have hπ : PolyBdd Nat.log2 π := (hgL.add hgR).add (PolyBdd.const _)
  have hroom : ∀ᶠ k in atTop, π k ≤ k := hπ.eventually_le
  have hf : LogBdd Nat.log2 fun k => k - π k := logBdd_id.mono fun _ => Nat.sub_le _ _
  have toA : H.Thm (L.logFam.imp (S.box _ hf P) A) :=
    H.comp (H.comp (S.short_box_map (φ := P) (ψ := B) hgR eR hf)
      (S.short_box_mono _ logBdd_id (hroom.mono fun k hk => by
        show gR k + (k - π k) + S.c_mp ≤ k
        simp only [π] at hk ⊢; omega) B)) hA
  have toB : H.Thm (L.logFam.imp (S.box _ hf P) B) :=
    H.comp (H.comp (S.short_box_map (φ := P) (ψ := A) hgL eL hf)
      (S.short_box_mono _ logBdd_id (hroom.mono fun k hk => by
        show gL k + (k - π k) + S.c_mp ≤ k
        simp only [π] at hk ⊢; omega) A)) hB
  obtain ⟨g, -, e⟩ := S.lob_atTop P hf
    (fun g hg => ((hg.add hπ).eventually_le).mono fun k hk => by
      show g k ≤ k - π k
      omega)
    (H.conj_under toA toB)
  filter_upwards [e, eL, eR, hroom] with k hk hL hR hπk
  have hgk : g k ≤ k - π k := hk.1
  simp only [π] at hgk hπk
  exact ⟨S.thm_mono (by omega) (S.mp hL hk.2), S.thm_mono (by omega) (S.mp hR hk.2)⟩

/-- **Löb for a joint statement.** Let `X k` be a statement that implies `A k` and follows from
`A k` and `B k` together. If `A k` follows from `Box k (X k)` and `B k` from `Box k (A k)`, all
with proofs of polylogarithmic length, then `X k` and `A k` eventually have proofs of length at
most `k`. -/
theorem joint_lob (A B X : L.logFam.Sent)
    (hXA : (S.hilbert atTop Nat.log2).Thm (L.logFam.imp X A))
    (hAX : (S.hilbert atTop Nat.log2).Thm (L.logFam.imp A (L.logFam.imp B X)))
    (hA : (S.hilbert atTop Nat.log2).Thm (L.logFam.imp (S.box _ logBdd_id X) A))
    (hB : (S.hilbert atTop Nat.log2).Thm (L.logFam.imp (S.box _ logBdd_id A) B)) :
    ∀ᶠ k in atTop, S.ThmAt k (X.1 k) ∧ S.ThmAt k (A.1 k) := by
  let H := S.hilbert atTop Nat.log2
  obtain ⟨gL, hgL, eL⟩ := hXA
  let π : ℕ → ℕ := fun k => gL k + S.c_mp
  have hπ : PolyBdd Nat.log2 π := hgL.add (PolyBdd.const _)
  have hroom : ∀ᶠ k in atTop, π k ≤ k := hπ.eventually_le
  have hf : LogBdd Nat.log2 fun k => k - π k := logBdd_id.mono fun _ => Nat.sub_le _ _
  have toA : H.Thm (L.logFam.imp (S.box _ hf X) A) :=
    H.comp (S.short_box_mono hf logBdd_id (Eventually.of_forall fun _ => Nat.sub_le _ _) X) hA
  have toB : H.Thm (L.logFam.imp (S.box _ hf X) B) :=
    H.comp (H.comp (S.short_box_map (φ := X) (ψ := A) hgL eL hf)
      (S.short_box_mono _ logBdd_id (hroom.mono fun k hk => by
        show gL k + (k - π k) + S.c_mp ≤ k
        simp only [π] at hk ⊢; omega) A)) hB
  obtain ⟨g, -, e⟩ := S.lob_atTop X hf
    (fun g hg => ((hg.add hπ).eventually_le).mono fun k hk => by
      show g k ≤ k - π k
      omega)
    (H.mp_under (H.comp toA hAX) toB)
  filter_upwards [e, eL, hroom] with k hk hL hπk
  have hgk : g k ≤ k - π k := hk.1
  simp only [π] at hgk hπk
  exact ⟨S.thm_mono (by omega) hk.2, S.thm_mono (by omega) (S.mp hL hk.2)⟩

/-- **Subpolynomial Budget Selection via Parametric Bounded Löb (`lob_subpoly`).**
Given a family `W : L.pairFam.Sent` indexed by `(k, b) : ℕ × ℕ` (where `b` is a candidate
Branch-1 budget that may appear inside `W (k, b)` itself) and a polylogarithmic slack `π`, if
`Box (b - π (k, b)) (W (k, b)) → W (k, b)` has short proofs whenever `b ≤ k` and `π (k, b) ≤ b`,
then there exists a uniform primitive-recursive polylogarithmic monomial schedule `b1 : ℕ → ℕ`
(`∃ D : ℕ, b1 = fun k => (Nat.log2 k + 1) ^ D`, hence `PolyBdd Nat.log2 b1`) such that eventually
`b1 k ≤ k`, `π (k, b1 k) ≤ b1 k`, and `W (k, b1 k)` is provable at budget `b1 k - π (k, b1 k)`. -/
theorem lob_subpoly (W : L.pairFam.Sent) {π : ℕ × ℕ → ℕ} (hπ : PolyBdd pairLogScale π)
    (hf : LogBdd pairLogScale fun x => x.2 - π x)
    (h : (S.hilbert (comap Prod.fst atTop ⊓ 𝓟 {x : ℕ × ℕ | x.2 ≤ x.1 ∧ π x ≤ x.2})
      pairLogScale).Thm (L.pairFam.imp (S.box (fun x => x.2 - π x) hf W) W)) :
    ∃ b1 : ℕ → ℕ, (∃ D : ℕ, b1 = fun k => (Nat.log2 k + 1) ^ D) ∧ PolyBdd Nat.log2 b1 ∧
      ∀ᶠ k in atTop,
        b1 k ≤ k ∧ π (k, b1 k) ≤ b1 k ∧ S.ThmAt (b1 k - π (k, b1 k)) (W.1 (k, b1 k)) := by
  let s : Set (ℕ × ℕ) := {x | x.2 ≤ x.1 ∧ π x ≤ x.2}
  let n3 : (ℕ × ℕ) × ℕ → ℕ := fun y => pairLogScale y.1 + Nat.log2 y.2
  have hfst : ∀ y : (ℕ × ℕ) × ℕ, pairLogScale y.1 ≤ n3 y := fun _ => Nat.le_add_right _ _
  let W' : (famLang L n3).Sent := ⟨fun y => W.1 y.1, W.2.comap Prod.fst hfst⟩
  have hz : LogBdd n3 Prod.snd := PolyBdd.mono PolyBdd.scale fun _ => Nat.le_add_left _ _
  have hf' : LogBdd n3 (fun y => y.1.2 - π y.1) := hf.comap Prod.fst hfst
  let l₃ : Filter ((ℕ × ℕ) × ℕ) :=
    comap Prod.fst (comap Prod.fst atTop) ⊓ 𝓟 {y : (ℕ × ℕ) × ℕ | y.1 ∈ s}
  have h' : (S.hilbert l₃ n3).Thm ((famLang L n3).imp (S.box _ hf' W') W') := by
    obtain ⟨g₀, hg₀, e₀⟩ := h
    have e₁ : ∀ᶠ y : (ℕ × ℕ) × ℕ in comap Prod.fst (comap Prod.fst atTop),
        y ∈ {y : (ℕ × ℕ) × ℕ | y.1 ∈ s} →
          S.ThmAt (g₀ y.1) (((famLang L n3).imp (S.box _ hf' W') W').1 y) :=
      (eventually_inf_principal.mp e₀).comap Prod.fst
    exact S.thm_of (hg₀.comap Prod.fst hfst) (eventually_inf_principal.mpr e₁)
  obtain ⟨g, ⟨C_g, d_g, hCg⟩, e⟩ := S.lob W' hz hf' h'
  obtain ⟨c_E, d_E, hE⟩ := S.E_le
  obtain ⟨C_π, d_π, hCπ⟩ := hπ
  let d_z := d_g + 1
  let D_sub := max (d_z * max 1 d_E) d_π
  let D := D_sub + 1
  let z : ℕ → ℕ := fun k => (Nat.log2 k + 1) ^ d_z
  let b1 : ℕ → ℕ := fun k => (Nat.log2 k + 1) ^ D
  have hb1 : PolyBdd Nat.log2 b1 := (PolyBdd.scale.add (PolyBdd.const 1)).pow D
  let K_g := C_g * (1 + D + d_z) ^ d_g
  let K_tot := 2 + c_E * 2 ^ d_E + 2 * S.c_mp + C_π * (D + 1) ^ d_π
  refine ⟨b1, ⟨D, rfl⟩, hb1, ?_⟩
  filter_upwards [eventually_comap.mp (eventually_comap.mp (eventually_inf_principal.mp e)),
    hb1.eventually_le, eventually_ge_atTop (2 ^ max K_g K_tot)] with k hk hbk_le hbig
  set m := Nat.log2 k + 1
  have hk0 : k ≠ 0 := by
    have : 1 ≤ 2 ^ max K_g K_tot := Nat.one_le_two_pow
    omega
  have hm_big : max K_g K_tot ≤ Nat.log2 k := (Nat.le_log2 hk0).mpr hbig
  have hm_Kg : K_g ≤ m := (le_max_left _ _).trans (hm_big.trans (Nat.le_succ _))
  have hm_Ktot : K_tot ≤ m := (le_max_right _ _).trans (hm_big.trans (Nat.le_succ _))
  have hm_pos : 1 ≤ m := by omega
  have hlogm : Nat.log2 m + 1 ≤ m := (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
  have hlog_z : Nat.log2 (z k) ≤ d_z * m :=
    (log2_pow_le m d_z).trans (Nat.mul_le_mul_left _ hlogm)
  have hlog_b1 : Nat.log2 (b1 k) ≤ D * m :=
    (log2_pow_le m D).trans (Nat.mul_le_mul_left _ hlogm)
  -- 1. Inner fit: `g ((k, b1 k), z k) ≤ z k`
  have hfit : g ((k, b1 k), z k) ≤ z k := by
    have hsc : pairLogScale (k, b1 k) + Nat.log2 (z k) + 1 ≤ (1 + D + d_z) * m := by
      show Nat.log2 k + Nat.log2 (b1 k) + Nat.log2 (z k) + 1 ≤ (1 + D + d_z) * m
      have : (1 + D + d_z) * m = m + D * m + d_z * m := by ring
      omega
    calc g ((k, b1 k), z k)
        ≤ C_g * (pairLogScale (k, b1 k) + Nat.log2 (z k) + 1) ^ d_g := hCg ((k, b1 k), z k)
      _ ≤ C_g * ((1 + D + d_z) * m) ^ d_g :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsc _)
      _ = K_g * m ^ d_g := by simp only [K_g]; rw [Nat.mul_pow]; ring
      _ ≤ m * m ^ d_g := Nat.mul_le_mul_right _ hm_Kg
      _ = z k := by simp only [z, d_z]; ring
  -- 2. Outer fit: `2 * z k + E (z k) + 2 * c_mp + π (k, b1 k) ≤ b1 k`
  have hout_sum : 2 * z k + S.E (z k) + 2 * S.c_mp + π (k, b1 k) ≤ b1 k := by
    have hpow_pos : 1 ≤ m ^ d_z := Nat.one_le_pow _ _ hm_pos
    have hpow_Dsub : 1 ≤ m ^ D_sub := Nat.one_le_pow _ _ hm_pos
    have hdz_le : d_z ≤ D_sub :=
      (Nat.le_mul_of_pos_right d_z (by omega : 0 < max 1 d_E)).trans (le_max_left _ _)
    have hzk_le : z k ≤ m ^ D_sub := Nat.pow_le_pow_right hm_pos hdz_le
    have hEz : S.E (z k) ≤ (c_E * 2 ^ d_E) * m ^ D_sub := by
      have hzk1 : z k + 1 ≤ 2 * m ^ d_z := by show m ^ d_z + 1 ≤ 2 * m ^ d_z; omega
      have hmul_exp : d_z * d_E ≤ D_sub :=
        (Nat.mul_le_mul_left d_z (le_max_right 1 d_E)).trans (le_max_left _ _)
      calc S.E (z k) ≤ c_E * (z k + 1) ^ d_E := hE (z k)
        _ ≤ c_E * (2 * m ^ d_z) ^ d_E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hzk1 _)
        _ = (c_E * 2 ^ d_E) * m ^ (d_z * d_E) := by rw [Nat.mul_pow, ← Nat.pow_mul]; ring
        _ ≤ (c_E * 2 ^ d_E) * m ^ D_sub :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm_pos hmul_exp)
    have hπ_le : π (k, b1 k) ≤ (C_π * (D + 1) ^ d_π) * m ^ D_sub := by
      have hsc_π : pairLogScale (k, b1 k) + 1 ≤ (D + 1) * m := by
        show Nat.log2 k + Nat.log2 (b1 k) + 1 ≤ (D + 1) * m
        have : (D + 1) * m = D * m + m := by ring
        omega
      calc π (k, b1 k) ≤ C_π * (pairLogScale (k, b1 k) + 1) ^ d_π := hCπ (k, b1 k)
        _ ≤ C_π * ((D + 1) * m) ^ d_π := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsc_π _)
        _ = (C_π * (D + 1) ^ d_π) * m ^ d_π := by rw [Nat.mul_pow]; ring
        _ ≤ (C_π * (D + 1) ^ d_π) * m ^ D_sub :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm_pos (le_max_right _ _))
    have hcmp_le : 2 * S.c_mp ≤ (2 * S.c_mp) * m ^ D_sub :=
      Nat.le_mul_of_pos_right _ hpow_Dsub
    calc 2 * z k + S.E (z k) + 2 * S.c_mp + π (k, b1 k)
        ≤ 2 * m ^ D_sub + (c_E * 2 ^ d_E) * m ^ D_sub +
          (2 * S.c_mp) * m ^ D_sub + (C_π * (D + 1) ^ d_π) * m ^ D_sub := by omega
      _ = K_tot * m ^ D_sub := by simp only [K_tot]; ring
      _ ≤ m * m ^ D_sub := Nat.mul_le_mul_right _ hm_Ktot
      _ = b1 k := by simp only [b1, D]; ring
  have hs_mem : (k, b1 k) ∈ s := ⟨hbk_le, by omega⟩
  have hthm : S.ThmAt (z k + S.E (z k) + S.c_mp) (W.1 (k, b1 k)) :=
    hk (k, b1 k) rfl ((k, b1 k), z k) rfl hs_mem hfit (by dsimp only; omega)
  exact ⟨hbk_le, by omega, S.thm_mono (by omega) hthm⟩

end SizedSystem

/-! ### 5. Bounded Open-Source Agents: Critch Theorem 4 & `CUPOD` Self-Defection -/

/-- Two-action Prisoner's Dilemma action space. -/
inductive Action2 : Type
  | C
  | D
  deriving DecidableEq, Repr, Inhabited

/-- Standard Prisoner's Dilemma payoff matrix (`(C,C)=(2,2)`, `(C,D)=(0,3)`, `(D,C)=(3,0)`,
`(D,D)=(1,1)`). -/
def pdPayoff : Action2 → Action2 → ℤ × ℤ
  | .C, .C => (2, 2)
  | .C, .D => (0, 3)
  | .D, .C => (3, 0)
  | .D, .D => (1, 1)

/-- Semantic execution of `DUPOC(k)` against an opponent represented by `oppCoop k`:
cooperates iff `S` proves `oppCoop k` within budget `k`. -/
noncomputable def dupocAction {L : SizedLang} (S : SizedProp L)
    (oppCoop : ℕ → L.Sent) (k : ℕ) : Action2 :=
  letI := Classical.propDecidable
  if S.ThmAt k (oppCoop k) then .C else .D

/-- Semantic execution of `CUPOD(k)` against an opponent represented by `oppDef k`:
defects iff `S` proves `oppDef k` within budget `k`. -/
noncomputable def cupodAction {L : SizedLang} (S : SizedProp L)
    (oppDef : ℕ → L.Sent) (k : ℕ) : Action2 :=
  letI := Classical.propDecidable
  if S.ThmAt k (oppDef k) then .D else .C

/-- **Proposition 3.2 of Critch–Dennis–Russell (2022):** `DUPOC(k)` is unexploitable under any
sound interpretation — it never plays `C` when the opponent plays `D`. -/
theorem dupoc_unexploitable {L : SizedLang} {S : SizedProp L} (I : SoundInterp S)
    (oppAct : ℕ → Action2) (oppCoop : ℕ → L.Sent)
    (hrep : ∀ k, I.Holds (oppCoop k) ↔ oppAct k = .C) (k : ℕ) :
    ¬ (dupocAction S oppCoop k = .C ∧ oppAct k = .D) := by
  rintro ⟨hC, hD⟩
  simp only [dupocAction] at hC
  split_ifs at hC with hthm
  have := (hrep k).mp (I.sound hthm)
  rw [hD] at this; cases this

/-- **Proposition 3.1 of Critch–Dennis–Russell (2022):** `CUPOD(k)` never exploits its opponent
under any sound interpretation — it never plays `D` when the opponent plays `C`. -/
theorem cupod_never_exploits {L : SizedLang} {S : SizedProp L} (I : SoundInterp S)
    (oppAct : ℕ → Action2) (oppDef : ℕ → L.Sent)
    (hrep : ∀ k, I.Holds (oppDef k) ↔ oppAct k = .D) (k : ℕ) :
    ¬ (cupodAction S oppDef k = .D ∧ oppAct k = .C) := by
  rintro ⟨hD, hC⟩
  simp only [cupodAction] at hD
  split_ifs at hD with hthm
  have := (hrep k).mp (I.sound hthm)
  rw [hC] at this; cases this

/-- **Critch Theorem 4 (`gfair_bounded_cooperation`):**
Let `A_m` and `B_n` be any two `G`-fair bounded agents over a sized proof system `S` with sound
interpretation `I`, where `G` satisfies `2^ℓ ≤ G ℓ` and `LogBdd id G` (e.g. Critch's
`G ℓ = 6 * 2^ℓ`), and the `G`-fairness implications
* `Box (m + G (log₂ n)) (pB (m, n)) ⟶ pA (m, n)`,
* `Box (n + G (log₂ m)) (pA (m, n)) ⟶ pB (m, n)`
have short proofs in `Nat.log2 m + Nat.log2 n`. Then there exists a threshold `k_hat` such that
for ALL `m ≥ k_hat` and ALL `n ≥ k_hat` (asymmetric budgets!), both `A_m(B_n) = C` and
`B_n(A_m) = C`. -/
theorem gfair_bounded_cooperation {L : SizedLang} (S : SizedSystem L)
    (I : SoundInterp S.toSizedProp)
    (G : ℕ → ℕ) (hG_lo : ∀ ℓ, 2 ^ ℓ ≤ G ℓ) (hG_hi : LogBdd (fun ℓ => ℓ) G)
    (actA actB : ℕ → ℕ → Action2)
    (pA pB : L.pairFam.Sent)
    (hrepA : ∀ m n, I.Holds (pA.1 (m, n)) ↔ actA m n = .C)
    (hrepB : ∀ m n, I.Holds (pB.1 (m, n)) ↔ actB m n = .C)
    (hbA : LogBdd pairLogScale (fun x => x.1 + G (Nat.log2 x.2)) :=
      LogBdd.add (PolyBdd.mono PolyBdd.scale fun _ => Nat.le_add_right _ _)
        (hG_hi.comap (fun x : ℕ × ℕ => Nat.log2 x.2) fun _ => Nat.le_add_left _ _))
    (hbB : LogBdd pairLogScale (fun x => x.2 + G (Nat.log2 x.1)) :=
      LogBdd.add (PolyBdd.mono PolyBdd.scale fun _ => Nat.le_add_left _ _)
        (hG_hi.comap (fun x : ℕ × ℕ => Nat.log2 x.1) fun _ => Nat.le_add_right _ _))
    (hfairA : (S.hilbert (comap (fun x : ℕ × ℕ => min x.1 x.2) atTop) pairLogScale).Thm
      (L.pairFam.imp (S.box (fun x => x.1 + G (Nat.log2 x.2)) hbA pB) pA))
    (hfairB : (S.hilbert (comap (fun x : ℕ × ℕ => min x.1 x.2) atTop) pairLogScale).Thm
      (L.pairFam.imp (S.box (fun x => x.2 + G (Nat.log2 x.1)) hbB pA) pB)) :
    ∃ k_hat : ℕ, ∀ m n, k_hat ≤ m → k_hat ≤ n → actA m n = .C ∧ actB m n = .C := by
  let l : Filter (ℕ × ℕ) := comap (fun x : ℕ × ℕ => min x.1 x.2) atTop
  let M : ℕ × ℕ → ℕ := fun x => max x.1 x.2
  let sc : ℕ × ℕ → ℕ := fun x => Nat.log2 (M x)
  have hM_unb : ∀ K : ℕ, ∀ᶠ x in l, K ≤ M x := fun K =>
    ((eventually_ge_atTop K).comap _).mono fun x hx =>
      hx.trans ((min_le_left x.1 x.2).trans (le_max_left x.1 x.2))
  have hsc_pair : PolyBdd sc pairLogScale := by
    refine ⟨2, 1, fun x => ?_⟩
    have h1 : Nat.log2 x.1 ≤ sc x := log2_mono (le_max_left x.1 x.2)
    have h2 : Nat.log2 x.2 ≤ sc x := log2_mono (le_max_right x.1 x.2)
    rw [pow_one]; show Nat.log2 x.1 + Nat.log2 x.2 ≤ 2 * (sc x + 1); omega
  let pA' : (famLang L sc).Sent := ⟨pA.1, pA.2.comp hsc_pair⟩
  let pB' : (famLang L sc).Sent := ⟨pB.1, pB.2.comp hsc_pair⟩
  have hbA' : LogBdd sc (fun x => x.1 + G (Nat.log2 x.2)) := hbA.comp hsc_pair
  have hbB' : LogBdd sc (fun x => x.2 + G (Nat.log2 x.1)) := hbB.comp hsc_pair
  have hfairA' : (S.hilbert l sc).Thm
      ((famLang L sc).imp (S.box _ hbA' pB') pA') := by
    obtain ⟨g, hg, e⟩ := hfairA
    exact S.thm_of (hg.comp hsc_pair) e
  have hfairB' : (S.hilbert l sc).Thm
      ((famLang L sc).imp (S.box _ hbB' pA') pB') := by
    obtain ⟨g, hg, e⟩ := hfairB
    exact S.thm_of (hg.comp hsc_pair) e
  let H := S.hilbert l sc
  let P := (famLang L sc).conj pA' pB'
  obtain ⟨gL, hgL, eL⟩ := H.conj_left pA' pB'
  obtain ⟨gR, hgR, eR⟩ := H.conj_right pA' pB'
  let π : ℕ × ℕ → ℕ := fun x => gL x + gR x + S.c_mp
  have hπ : PolyBdd sc π := (hgL.add hgR).add (PolyBdd.const _)
  have hroom : ∀ᶠ x in l, π x ≤ M x / 2 := by
    refine (((PolyBdd.const 2).mul hπ).eventually_le_of_unbounded hM_unb).mono fun x hx => ?_
    change 2 * π x ≤ M x at hx; omega
  have hf : LogBdd sc fun x => M x / 2 - π x :=
    PolyBdd.scale.mono fun x => log2_mono ((Nat.sub_le _ _).trans (Nat.div_le_self _ _))
  have hG_half : ∀ a b : ℕ, max a b / 2 ≤ a + G (Nat.log2 b) := by
    intro a b
    by_cases hab : b ≤ a
    · rw [max_eq_left hab]; omega
    · rw [max_eq_right (le_of_not_ge hab)]
      have hlt := lt_two_pow_log2_succ b
      rw [Nat.pow_succ] at hlt
      have hG := hG_lo (Nat.log2 b)
      omega
  have toA : H.Thm ((famLang L sc).imp (S.box _ hf P) pA') :=
    H.comp (H.comp (S.short_box_map (φ := P) (ψ := pB') hgR eR hf)
      (S.short_box_mono _ hbA' (hroom.mono fun x hx => by
        have hgh := hG_half x.1 x.2
        show gR x + (M x / 2 - π x) + S.c_mp ≤ x.1 + G (Nat.log2 x.2)
        simp only [π, M] at hx ⊢; omega) pB')) hfairA'
  have toB : H.Thm ((famLang L sc).imp (S.box _ hf P) pB') :=
    H.comp (H.comp (S.short_box_map (φ := P) (ψ := pA') hgL eL hf)
      (S.short_box_mono _ hbB' (hroom.mono fun x hx => by
        have hgh := hG_half x.2 x.1
        rw [Nat.max_comm] at hgh
        show gL x + (M x / 2 - π x) + S.c_mp ≤ x.2 + G (Nat.log2 x.1)
        simp only [π, M] at hx ⊢; omega) pA')) hfairB'
  obtain ⟨g, -, e⟩ := S.lob_unbounded hM_unb P hf
    (fun g hg => (((PolyBdd.const 2).mul (hg.add hπ)).eventually_le_of_unbounded hM_unb).mono
      fun x hx => by
        change 2 * (g x + π x) ≤ M x at hx
        show g x ≤ M x / 2 - π x
        omega)
    (H.conj_under toA toB)
  obtain ⟨k_hat, hk⟩ := eventually_atTop.mp (eventually_comap.mp e)
  refine ⟨k_hat, fun m n hm hn => ?_⟩
  have hthm := (hk (min m n) (le_min hm hn) (m, n) rfl).2
  have hholds := I.holds_conj.mp (I.sound hthm)
  exact ⟨(hrepA m n).mp hholds.1, (hrepB m n).mp hholds.2⟩

/-- **Critch–Dennis–Russell (2022) Theorem 3.7 (`dupoc_self_cooperates`):**
Two `DUPOC(k)` agents with polylogarithmic specifications `Box k (pB k) ⟶ pA k` and
`Box k (pA k) ⟶ pB k` mutually cooperate `(C, C)` for all `k ≥ k_hat`. -/
theorem dupoc_self_cooperates {L : SizedLang} (S : SizedSystem L)
    (pA pB : L.logFam.Sent)
    (hspecA : (S.hilbert atTop Nat.log2).Thm (L.logFam.imp (S.box _ logBdd_id pB) pA))
    (hspecB : (S.hilbert atTop Nat.log2).Thm (L.logFam.imp (S.box _ logBdd_id pA) pB)) :
    ∃ k_hat : ℕ, ∀ k, k_hat ≤ k →
      dupocAction S.toSizedProp pB.1 k = .C ∧ dupocAction S.toSizedProp pA.1 k = .C := by
  obtain ⟨k_hat, hk⟩ := eventually_atTop.mp (S.mutual_lob pA pB hspecA hspecB)
  exact ⟨k_hat, fun k hkk => by
    obtain ⟨hA, hB⟩ := hk k hkk
    simp [dupocAction, hA, hB]⟩

/-- **Critch–Dennis–Russell (2022) Theorem 3.4 (`cupod_self_defects`):**
Two `CUPOD(k)` ("Cooperate Unless Proof of Defection") agents mutually **defect** `(D, D)` for
all `k ≥ k_hat`, refuting the intuitive no-proof conjecture. -/
theorem cupod_self_defects {L : SizedLang} (S : SizedSystem L)
    (pA pB : L.logFam.Sent)
    (hspecA : (S.hilbert atTop Nat.log2).Thm (L.logFam.imp (S.box _ logBdd_id pB) pA))
    (hspecB : (S.hilbert atTop Nat.log2).Thm (L.logFam.imp (S.box _ logBdd_id pA) pB)) :
    ∃ k_hat : ℕ, ∀ k, k_hat ≤ k →
      cupodAction S.toSizedProp pB.1 k = .D ∧ cupodAction S.toSizedProp pA.1 k = .D := by
  obtain ⟨k_hat, hk⟩ := eventually_atTop.mp (S.mutual_lob pA pB hspecA hspecB)
  exact ⟨k_hat, fun k hkk => by
    obtain ⟨hA, hB⟩ := hk k hkk
    simp [cupodAction, hA, hB]⟩

/-! ### 6. Concrete Consistent `Primrec`-Verified Inhabitation (`concreteDAGSystem`) -/

/-- Retract-based `Primcodable` construction (following `SOA.Agency.LogicalInduction.Basic`). -/
@[instance_reducible] private def retractCoding {α : Type} (pack : α → ℕ) (unpack : ℕ → α)
    (hk : ∀ a, unpack (pack a) = a) (hp : Primrec fun n => pack (unpack n)) : Primcodable α :=
  let e : Encodable α := ⟨pack, fun n => some (unpack n), fun a => congrArg some (hk a)⟩
  { __ := e, prim := Nat.Primrec.succ.comp (Primrec.nat_iff.mp hp) }

/-- Concrete syntactic sentences for the slice-DAG proof system, including resource-bounded
provability `box k p`, syntactic Löb fixed-point sentences `lobFix b p`, and Henkin self-play
fixed points `henkinFix b` (`H_b ↔ Box b H_b`). -/
inductive DAGSent : Type
  | atom (n : ℕ)
  | bot
  | imp (p q : DAGSent)
  | box (k : ℕ) (p : DAGSent)
  | lobFix (b : ℕ) (p : DAGSent)
  | henkinFix (b : ℕ)
  deriving DecidableEq, Inhabited

/-- The concrete propositional language of `DAGSent`. -/
def dagLang : PropLang where
  Sent := DAGSent
  bot := .bot
  imp := .imp

namespace DAGSent

def toCode : DAGSent → Code
  | .bot => .zero
  | .atom n => .rfind' (ofNat Code (Nat.pair 0 n))
  | .imp p q => .pair p.toCode q.toCode
  | .box k p => .comp (ofNat Code k) p.toCode
  | .lobFix b p => .prec (ofNat Code b) p.toCode
  | .henkinFix b => .rfind' (ofNat Code (Nat.pair 1 b))

def ofCode (c : Code) : DAGSent :=
  c.recOn .bot .bot .bot .bot
    (fun _ _ s t => .imp s t)
    (fun l _ _ t => .box (encode l) t)
    (fun l _ _ t => .lobFix (encode l) t)
    (fun c _ =>
      let p := (encode c).unpair
      if p.1 = 0 then .atom p.2 else .henkinFix p.2)

@[simp] theorem ofCode_toCode (s : DAGSent) : ofCode s.toCode = s := by
  induction s <;> simp_all [ofCode, toCode]

private theorem primrec_normalize : Primrec fun c : Code => (ofCode c).toCode := by
  let f (c : Code) : Code :=
    c.recOn Code.zero Code.zero Code.zero Code.zero
      (fun _ _ s t => Code.pair s t)
      (fun l _ _ t => Code.comp (ofNat Code (encode l)) t)
      (fun l _ _ t => Code.prec (ofNat Code (encode l)) t)
      (fun c _ =>
        let p := (encode c).unpair
        if p.1 = 0 then Code.rfind' (ofNat Code (Nat.pair 0 p.2))
        else Code.rfind' (ofNat Code (Nat.pair 1 p.2)))
  have hf : Primrec f := by
    apply Code.primrec_recOn Primrec.id <;> primrec_tac
  refine hf.of_eq fun c => ?_
  induction c with
  | rfind' c _ =>
    dsimp only [f, ofCode]
    split_ifs <;> rfl
  | _ => simp_all [f, ofCode, toCode]

instance : Primcodable DAGSent :=
  retractCoding (fun s => encode s.toCode) (fun n => ofCode (ofNat Code n))
    (by simp) (Primrec.encode.comp (primrec_normalize.comp (Primrec.ofNat Code)))

theorem primrec_toCode : Primrec toCode := Primrec.encode_iff.mp Primrec.encode

theorem primrec_atom : Primrec atom := by
  apply Primrec.encode_iff.mp
  change Primrec fun n : ℕ => encode (Code.rfind' (ofNat Code (Nat.pair 0 n)))
  primrec_tac

theorem primrec_henkinFix : Primrec henkinFix := by
  apply Primrec.encode_iff.mp
  change Primrec fun b : ℕ => encode (Code.rfind' (ofNat Code (Nat.pair 1 b)))
  primrec_tac

theorem primrec_imp : Primrec₂ imp := by
  apply Primrec₂.encode_iff.mp
  exact (Primrec.encode.comp (Code.primrec₂_pair.comp (primrec_toCode.comp Primrec.fst)
    (primrec_toCode.comp Primrec.snd))).to₂

theorem primrec_box : Primrec₂ box := by
  apply Primrec₂.encode_iff.mp
  exact (Primrec.encode.comp (Code.primrec₂_comp.comp ((Primrec.ofNat Code).comp Primrec.fst)
    (primrec_toCode.comp Primrec.snd))).to₂

theorem primrec_lobFix : Primrec₂ lobFix := by
  apply Primrec₂.encode_iff.mp
  exact (Primrec.encode.comp (Code.primrec₂_prec.comp ((Primrec.ofNat Code).comp Primrec.fst)
    (primrec_toCode.comp Primrec.snd))).to₂

end DAGSent

/-- Flat justifications for lines in a slice-DAG proof. -/
inductive DAGJust : Type
  | axK (p q : DAGSent)
  | axS (p q r : DAGSent)
  | axDNE (p : DAGSent)
  | axMono (a b : ℕ) (p : DAGSent)
  | axDist (a b : ℕ) (p q : DAGSent)
  | axInnerNec (a : ℕ) (p : DAGSent)
  | axDiagFwd (b : ℕ) (p : DAGSent)
  | axDiagBwd (b : ℕ) (p : DAGSent)
  | axHenkinFwd (b : ℕ)
  | axHenkinBwd (b : ℕ)
  | mp (i j : ℕ)
  | nec (a lo hi : ℕ)
  deriving DecidableEq, Inhabited

namespace DAGJust

private abbrev Raw := ℕ × ℕ × ℕ × ℕ × DAGSent × DAGSent × DAGSent

private def toRaw : DAGJust → Raw
  | .axK p q => (0, 0, 0, 0, p, q, .bot)
  | .axS p q r => (1, 0, 0, 0, p, q, r)
  | .axDNE p => (2, 0, 0, 0, p, .bot, .bot)
  | .axMono a b p => (3, a, b, 0, p, .bot, .bot)
  | .axDist a b p q => (4, a, b, 0, p, q, .bot)
  | .axInnerNec a p => (5, a, 0, 0, p, .bot, .bot)
  | .axDiagFwd b p => (6, b, 0, 0, p, .bot, .bot)
  | .axDiagBwd b p => (7, b, 0, 0, p, .bot, .bot)
  | .axHenkinFwd b => (8, b, 0, 0, .bot, .bot, .bot)
  | .axHenkinBwd b => (9, b, 0, 0, .bot, .bot, .bot)
  | .mp i j => (10, i, j, 0, .bot, .bot, .bot)
  | .nec a lo hi => (11, a, lo, hi, .bot, .bot, .bot)

private def ofRaw (x : Raw) : DAGJust :=
  let tag := x.1
  let n1 := x.2.1
  let n2 := x.2.2.1
  let n3 := x.2.2.2.1
  let s1 := x.2.2.2.2.1
  let s2 := x.2.2.2.2.2.1
  let s3 := x.2.2.2.2.2.2
  if tag = 0 then .axK s1 s2
  else if tag = 1 then .axS s1 s2 s3
  else if tag = 2 then .axDNE s1
  else if tag = 3 then .axMono n1 n2 s1
  else if tag = 4 then .axDist n1 n2 s1 s2
  else if tag = 5 then .axInnerNec n1 s1
  else if tag = 6 then .axDiagFwd n1 s1
  else if tag = 7 then .axDiagBwd n1 s1
  else if tag = 8 then .axHenkinFwd n1
  else if tag = 9 then .axHenkinBwd n1
  else if tag = 10 then .mp n1 n2
  else .nec n1 n2 n3

private theorem ofRaw_toRaw (j : DAGJust) : ofRaw (toRaw j) = j := by
  cases j <;> rfl

private def normRaw (x : Raw) : Raw :=
  let tag := x.1
  let n1 := x.2.1
  let n2 := x.2.2.1
  let n3 := x.2.2.2.1
  let s1 := x.2.2.2.2.1
  let s2 := x.2.2.2.2.2.1
  let s3 := x.2.2.2.2.2.2
  if tag = 0 then (0, 0, 0, 0, s1, s2, .bot)
  else if tag = 1 then (1, 0, 0, 0, s1, s2, s3)
  else if tag = 2 then (2, 0, 0, 0, s1, .bot, .bot)
  else if tag = 3 then (3, n1, n2, 0, s1, .bot, .bot)
  else if tag = 4 then (4, n1, n2, 0, s1, s2, .bot)
  else if tag = 5 then (5, n1, 0, 0, s1, .bot, .bot)
  else if tag = 6 then (6, n1, 0, 0, s1, .bot, .bot)
  else if tag = 7 then (7, n1, 0, 0, s1, .bot, .bot)
  else if tag = 8 then (8, n1, 0, 0, .bot, .bot, .bot)
  else if tag = 9 then (9, n1, 0, 0, .bot, .bot, .bot)
  else if tag = 10 then (10, n1, n2, 0, .bot, .bot, .bot)
  else (11, n1, n2, n3, .bot, .bot, .bot)

private theorem toRaw_ofRaw (x : Raw) : toRaw (ofRaw x) = normRaw x := by
  rcases x with ⟨tag, n1, n2, n3, s1, s2, s3⟩
  rcases tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

private theorem primrec_normRaw : Primrec normRaw := by
  unfold normRaw; primrec_tac

instance : Primcodable DAGJust :=
  retractCoding
    (fun j => encode (toRaw j))
    (fun n => ((decode (α := Raw) n).map ofRaw).getD (.mp 0 0))
    (fun j => by simp [ofRaw_toRaw])
    ((Primrec.option_casesOn (Primrec.decode (α := Raw))
        (Primrec.const (encode (toRaw (.mp 0 0))))
        ((Primrec.encode.comp (primrec_normRaw.comp Primrec.snd)).to₂)).of_eq fun n => by
      cases h : decode (α := Raw) n with
      | none => rfl
      | some x => simp [toRaw_ofRaw])

theorem primrec_toRaw : Primrec toRaw := by
  apply Primrec.encode_iff.mp
  exact Primrec.encode

/-- Cost (length contribution) of a single proof line, charging `Nat.size` for binary numerals. -/
def cost : DAGJust → ℕ
  | .axK _ _ => 1
  | .axS _ _ _ => 1
  | .axDNE _ => 1
  | .axMono a b _ => 1 + Nat.size a + Nat.size b
  | .axDist a b _ _ => 1 + Nat.size a + Nat.size b
  | .axInnerNec a _ => 1 + Nat.size a
  | .axDiagFwd b _ => 1 + Nat.size b
  | .axDiagBwd b _ => 1 + Nat.size b
  | .axHenkinFwd b => 1 + Nat.size b
  | .axHenkinBwd b => 1 + Nat.size b
  | .mp _ _ => 1
  | .nec a _ _ => 1 + Nat.size a

theorem cost_pos (j : DAGJust) : 1 ≤ j.cost := by
  cases j <;> simp [cost] <;> omega

private def costRaw (x : Raw) : ℕ :=
  let tag := x.1
  let n1 := x.2.1
  let n2 := x.2.2.1
  if tag = 3 || tag = 4 then 1 + Nat.size n1 + Nat.size n2
  else if tag = 5 || tag = 6 || tag = 7 || tag = 8 || tag = 9 || tag = 11 then 1 + Nat.size n1
  else 1

theorem primrec_cost : Primrec cost := by
  have h : Primrec costRaw := by unfold costRaw; primrec_tac
  exact (h.comp primrec_toRaw).of_eq fun j => by cases j <;> rfl

/-- Whether a line's backward references stay inside `[lo, ∞)`. -/
def closedFrom (lo : ℕ) : DAGJust → Bool
  | .mp i j => decide (lo ≤ i) && decide (lo ≤ j)
  | .nec _ lo' _ => decide (lo ≤ lo')
  | _ => true

private def closedFromRaw (lo : ℕ) (x : Raw) : Bool :=
  let tag := x.1
  let n1 := x.2.1
  let n2 := x.2.2.1
  if tag = 10 then decide (lo ≤ n1) && decide (lo ≤ n2)
  else if tag = 11 then decide (lo ≤ n2)
  else true

theorem primrec_closedFrom : Primrec₂ closedFrom := by
  have h : Primrec₂ closedFromRaw := by
    apply primrec₂_of_uncurry; unfold closedFromRaw; primrec_tac
  exact (h.comp Primrec.fst (primrec_toRaw.comp Primrec.snd)).to₂.of_eq fun lo j => by
    cases j <;> rfl

/-- Shift all line references up by `d`. -/
def shiftUp (d : ℕ) : DAGJust → DAGJust
  | .mp i j => .mp (i + d) (j + d)
  | .nec a lo hi => .nec a (lo + d) (hi + d)
  | j => j

/-- Shift all line references down by `d`. -/
def shiftDown (d : ℕ) : DAGJust → DAGJust
  | .mp i j => .mp (i - d) (j - d)
  | .nec a lo hi => .nec a (lo - d) (hi - d)
  | j => j

@[simp] theorem cost_shiftUp (d : ℕ) (j : DAGJust) : (j.shiftUp d).cost = j.cost := by
  cases j <;> rfl

@[simp] theorem cost_shiftDown (d : ℕ) (j : DAGJust) : (j.shiftDown d).cost = j.cost := by
  cases j <;> rfl

end DAGJust

/-- A concrete DAG proof is a list of `(sentence, justification)` lines. -/
abbrev DAGProof := List (DAGSent × DAGJust)

/-- Total length of a DAG proof. -/
def dagProofLen (π : DAGProof) : ℕ :=
  (π.map fun l => l.2.cost).sum

/-- Total length of slice `[lo, hi]` (inclusive) inside a DAG proof. -/
def dagSliceLen (π : DAGProof) (lo hi : ℕ) : ℕ :=
  ((List.range (hi + 1 - lo)).map fun d =>
    ((π[lo + d]?).map fun l => l.2.cost).getD 0).sum

/-- Check validity of line `idx` in proof `π`. -/
def dagLineOk (π : DAGProof) (idx : ℕ) : Bool :=
  match π[idx]? with
  | none => false
  | some p =>
    match p.2 with
    | .axK a b => p.1 == .imp a (.imp b a)
    | .axS a b c => p.1 == .imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c))
    | .axDNE a => p.1 == .imp (.imp (.imp a .bot) .bot) a
    | .axMono a b q => decide (a ≤ b) && (p.1 == .imp (.box a q) (.box b q))
    | .axDist a b q r =>
        p.1 == .imp (.box a (.imp q r)) (.imp (.box b q) (.box (a + b + 1) r))
    | .axInnerNec a q => p.1 == .imp (.box a q) (.box (2 * a + 2) (.box a q))
    | .axDiagFwd b q => p.1 == .imp (.lobFix b q) (.imp (.box b (.lobFix b q)) q)
    | .axDiagBwd b q => p.1 == .imp (.imp (.box b (.lobFix b q)) q) (.lobFix b q)
    | .axHenkinFwd b => p.1 == .imp (.henkinFix b) (.box b (.henkinFix b))
    | .axHenkinBwd b => p.1 == .imp (.box b (.henkinFix b)) (.henkinFix b)
    | .mp i j =>
        decide (i < idx) && decide (j < idx) &&
        ((π[i]?).bind fun p1 => (π[j]?).map fun p2 => p1.1 == .imp p2.1 p.1).getD false
    | .nec a lo hi =>
        decide (lo ≤ hi) && decide (hi < idx) &&
        ((List.range (hi + 1 - lo)).all fun d =>
          ((π[lo + d]?).map fun l => l.2.closedFrom lo).getD false) &&
        decide (dagSliceLen π lo hi ≤ a) &&
        ((π[hi]?).map fun l => p.1 == .box a l.1).getD false

/-- Executable validity checker for a DAG proof. -/
def dagValidProof (π : DAGProof) : Bool :=
  decide (0 < π.length) && (List.range π.length).all (dagLineOk π)

/-- Executable bounded proof verifier `dagCheckProof π k φ`: verifies that `π` is a valid DAG
proof of `φ` of total length at most `k`. -/
def dagCheckProof (π : DAGProof) (k : ℕ) (φ : DAGSent) : Bool :=
  dagValidProof π && decide (dagProofLen π ≤ k) &&
  ((π[π.length - 1]?).map fun l => l.1 == φ).getD false

private def dagLineOkRaw (π : DAGProof) (idx : ℕ) : Bool :=
  match π[idx]? with
  | none => false
  | some p =>
    let x := p.2.toRaw
    let tag := x.1
    let n1 := x.2.1
    let n2 := x.2.2.1
    let n3 := x.2.2.2.1
    let s1 := x.2.2.2.2.1
    let s2 := x.2.2.2.2.2.1
    let s3 := x.2.2.2.2.2.2
    if tag = 0 then p.1 == .imp s1 (.imp s2 s1)
    else if tag = 1 then p.1 == .imp (.imp s1 (.imp s2 s3)) (.imp (.imp s1 s2) (.imp s1 s3))
    else if tag = 2 then p.1 == .imp (.imp (.imp s1 .bot) .bot) s1
    else if tag = 3 then decide (n1 ≤ n2) && (p.1 == .imp (.box n1 s1) (.box n2 s1))
    else if tag = 4 then
      p.1 == .imp (.box n1 (.imp s1 s2)) (.imp (.box n2 s1) (.box (n1 + n2 + 1) s2))
    else if tag = 5 then p.1 == .imp (.box n1 s1) (.box (2 * n1 + 2) (.box n1 s1))
    else if tag = 6 then p.1 == .imp (.lobFix n1 s1) (.imp (.box n1 (.lobFix n1 s1)) s1)
    else if tag = 7 then p.1 == .imp (.imp (.box n1 (.lobFix n1 s1)) s1) (.lobFix n1 s1)
    else if tag = 8 then p.1 == .imp (.henkinFix n1) (.box n1 (.henkinFix n1))
    else if tag = 9 then p.1 == .imp (.box n1 (.henkinFix n1)) (.henkinFix n1)
    else if tag = 10 then
      decide (n1 < idx) && decide (n2 < idx) &&
      ((π[n1]?).bind fun p1 => (π[n2]?).map fun p2 => p1.1 == .imp p2.1 p.1).getD false
    else
      decide (n2 ≤ n3) && decide (n3 < idx) &&
      ((List.range (n3 + 1 - n2)).all fun d =>
        ((π[n2 + d]?).map fun l => l.2.closedFrom n2).getD false) &&
      decide (dagSliceLen π n2 n3 ≤ n1) &&
      ((π[n3]?).map fun l => p.1 == .box n1 l.1).getD false

private theorem dagLineOk_eq_raw (π : DAGProof) (idx : ℕ) :
    dagLineOk π idx = dagLineOkRaw π idx := by
  simp only [dagLineOk, dagLineOkRaw]
  cases π[idx]? with
  | none => rfl
  | some p =>
    rcases p with ⟨φ, just⟩
    cases just <;> rfl

/-- **Primitive recursiveness of the concrete DAG proof verifier (`primrec_dagCheckProof`).** -/
theorem primrec_dagCheckProof :
    Primrec fun q : DAGProof × ℕ × DAGSent => dagCheckProof q.1 q.2.1 q.2.2 := by
  have hlen : Primrec dagProofLen := by
    unfold dagProofLen; primrec_tac [DAGJust.primrec_cost]
  have hslice : Primrec fun q : DAGProof × ℕ × ℕ => dagSliceLen q.1 q.2.1 q.2.2 := by
    unfold dagSliceLen; primrec_tac [DAGJust.primrec_cost]
  have hlineRaw : Primrec₂ dagLineOkRaw := by
    apply primrec₂_of_uncurry
    unfold dagLineOkRaw
    primrec_tac [DAGJust.primrec_toRaw, DAGJust.primrec_closedFrom,
      DAGSent.primrec_imp, DAGSent.primrec_box, DAGSent.primrec_lobFix,
      DAGSent.primrec_henkinFix, hslice]
  have hline : Primrec₂ dagLineOk := hlineRaw.of_eq fun π idx => (dagLineOk_eq_raw π idx).symm
  have hvalid : Primrec dagValidProof := by
    unfold dagValidProof; primrec_tac [hline]
  unfold dagCheckProof
  primrec_tac [hvalid, hlen]

/-- Concrete length-indexed provability in `concreteDAGSystem`. -/
def dagThmAt (k : ℕ) (φ : DAGSent) : Prop :=
  ∃ π : DAGProof, dagCheckProof π k φ = true

private theorem dagSliceLen_extract (π : DAGProof) (lo hi : ℕ) (hlo : lo ≤ hi)
    (hhi : hi < π.length) :
    dagProofLen ((List.range (hi + 1 - lo)).map fun d =>
      let l := π.getD (lo + d) (.bot, .mp 0 0)
      (l.1, l.2.shiftDown lo)) = dagSliceLen π lo hi := by
  simp only [dagProofLen, dagSliceLen, List.map_map]
  congr 1
  refine List.map_congr_left fun d hd => ?_
  have hd_lt : d < hi + 1 - lo := List.mem_range.mp hd
  have hlt : lo + d < π.length := by omega
  simp [Function.comp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

private theorem dag_subproof_valid (π : DAGProof) (hvalid : dagValidProof π = true)
    (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < π.length)
    (hclosed : ∀ d < hi + 1 - lo,
      ((π[lo + d]?).map fun l => l.2.closedFrom lo).getD false = true) :
    let sub : DAGProof := (List.range (hi + 1 - lo)).map fun d =>
      let l := π.getD (lo + d) (.bot, .mp 0 0)
      (l.1, l.2.shiftDown lo)
    dagValidProof sub = true ∧
    dagProofLen sub = dagSliceLen π lo hi ∧
    sub[sub.length - 1]? = some ((π.getD hi (.bot, .mp 0 0)).1,
      (π.getD hi (.bot, .mp 0 0)).2.shiftDown lo) := by
  intro sub
  simp only [dagValidProof, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hvalid
  have hsub_len : sub.length = hi + 1 - lo := by simp [sub]
  have hsub_get : ∀ t (ht : t < hi + 1 - lo),
      sub[t]? = some ((π.getD (lo + t) (.bot, .mp 0 0)).1,
        (π.getD (lo + t) (.bot, .mp 0 0)).2.shiftDown lo) := by
    intro t ht
    simp [sub, List.getElem?_map, List.getElem?_range ht]
  have hpi_get : ∀ t (ht : t < π.length),
      π[t]? = some (π.getD t (.bot, .mp 0 0)) := by
    intro t ht
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  refine ⟨?_, dagSliceLen_extract π lo hi hlo hhi, ?_⟩
  · simp only [dagValidProof, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, hsub_len]
    refine ⟨by omega, fun t ht => ?_⟩
    have hidx : lo + t < π.length := by omega
    have hok := hvalid.2 (lo + t) hidx
    have hcl := hclosed t ht
    simp only [dagLineOk] at hok ⊢
    rw [hpi_get (lo + t) hidx] at hok hcl
    rcases hpair : π.getD (lo + t) (.bot, .mp 0 0) with ⟨φ, just⟩
    rw [hpair] at hok hcl
    rw [hsub_get t ht, hpair]
    simp only [Option.map_some, Option.getD_some] at hcl
    cases just with
    | axK _ _ | axS _ _ _ | axDNE _ | axMono _ _ _ | axDist _ _ _ _
    | axInnerNec _ _ | axDiagFwd _ _ | axDiagBwd _ _
    | axHenkinFwd _ | axHenkinBwd _ =>
      simpa [DAGJust.shiftDown] using hok
    | mp i j =>
      simp only [DAGJust.closedFrom, Bool.and_eq_true, decide_eq_true_eq] at hcl
      simp only [DAGJust.shiftDown, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
      obtain ⟨⟨hi_lt, hj_lt⟩, hmatch⟩ := hok
      have hi_sub : i - lo < hi + 1 - lo := by omega
      have hj_sub : j - lo < hi + 1 - lo := by omega
      have hi_pi : i < π.length := by omega
      have hj_pi : j < π.length := by omega
      rw [hpi_get i hi_pi, hpi_get j hj_pi] at hmatch
      rw [hsub_get (i - lo) hi_sub, hsub_get (j - lo) hj_sub]
      have heqi : lo + (i - lo) = i := by omega
      have heqj : lo + (j - lo) = j := by omega
      rw [heqi, heqj]
      exact ⟨⟨by omega, by omega⟩, hmatch⟩
    | nec a lo' hi' =>
      simp only [DAGJust.closedFrom, decide_eq_true_eq] at hcl
      simp only [DAGJust.shiftDown, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_range] at hok ⊢
      obtain ⟨⟨⟨⟨hlo'hi', hhi'lt⟩, hcl'⟩, hsl⟩, hmatch⟩ := hok
      have hhi'_sub : hi' - lo < hi + 1 - lo := by omega
      have hhi'_pi : hi' < π.length := by omega
      rw [hpi_get hi' hhi'_pi] at hmatch
      rw [hsub_get (hi' - lo) hhi'_sub]
      have heqhi' : lo + (hi' - lo) = hi' := by omega
      rw [heqhi']
      refine ⟨⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩, hmatch⟩
      · intro d hd
        have hd' : d < hi' + 1 - lo' := by omega
        have hlt_sub : lo' - lo + d < hi + 1 - lo := by omega
        have hlt_pi : lo' + d < π.length := by omega
        have hc := hcl' d hd'
        rw [hpi_get (lo' + d) hlt_pi] at hc
        rw [hsub_get (lo' - lo + d) hlt_sub]
        have heqd : lo + (lo' - lo + d) = lo' + d := by omega
        rw [heqd]
        simp only [Option.map_some, Option.getD_some] at hc ⊢
        cases hj : (π.getD (lo' + d) (.bot, .mp 0 0)).2 with
        | mp i₁ i₂ =>
          rw [hj] at hc
          simp only [DAGJust.closedFrom, Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [DAGJust.shiftDown, DAGJust.closedFrom, Bool.and_eq_true, decide_eq_true_eq]
          omega
        | nec _ lo'' _ =>
          rw [hj] at hc
          simp only [DAGJust.closedFrom, decide_eq_true_eq] at hc
          simp only [DAGJust.shiftDown, DAGJust.closedFrom, decide_eq_true_eq]
          omega
        | _ => rfl
      · have hseq : dagSliceLen sub (lo' - lo) (hi' - lo) = dagSliceLen π lo' hi' := by
          simp only [dagSliceLen]
          have hrange : hi' - lo + 1 - (lo' - lo) = hi' + 1 - lo' := by omega
          rw [hrange]
          congr 1
          refine List.map_congr_left fun d hd => ?_
          have hd' : d < hi' + 1 - lo' := List.mem_range.mp hd
          have hlt_sub : lo' - lo + d < hi + 1 - lo := by omega
          have hlt_pi : lo' + d < π.length := by omega
          rw [hsub_get (lo' - lo + d) hlt_sub, hpi_get (lo' + d) hlt_pi]
          have heqd : lo + (lo' - lo + d) = lo' + d := by omega
          rw [heqd]
          simp
        rw [hseq]; exact hsl
  · have hlast : hi + 1 - lo - 1 < hi + 1 - lo := by omega
    rw [hsub_len, hsub_get (hi + 1 - lo - 1) hlast]
    have : lo + (hi + 1 - lo - 1) = hi := by omega
    rw [this]

/-- Standard sound truth interpretation of `DAGSent` (parametrized by an atom valuation `val`). -/
def dagEval (val : ℕ → Prop) : DAGSent → Prop
  | .atom n => val n
  | .bot => False
  | .imp p q => dagEval val p → dagEval val q
  | .box k p => dagThmAt k p
  | .lobFix b p => dagThmAt b (.lobFix b p) → dagEval val p
  | .henkinFix b => dagThmAt b (.henkinFix b)

/-- Helper: concatenate two valid proofs with shifted indices for `mp`. -/
private def dagShiftProof (d : ℕ) (π : DAGProof) : DAGProof :=
  π.map fun l => (l.1, l.2.shiftUp d)

private theorem dagProofLen_shift (d : ℕ) (π : DAGProof) :
    dagProofLen (dagShiftProof d π) = dagProofLen π := by
  simp only [dagProofLen, dagShiftProof, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => by simp [Function.comp]

private theorem dagProofLen_append (π₁ π₂ : DAGProof) :
    dagProofLen (π₁ ++ π₂) = dagProofLen π₁ + dagProofLen π₂ := by
  simp [dagProofLen]

private theorem dagLineOk_append_left (π₁ π₂ : DAGProof) (idx : ℕ) (hidx : idx < π₁.length)
    (hok : dagLineOk π₁ idx = true) :
    dagLineOk (π₁ ++ π₂) idx = true := by
  have hget : ∀ t < π₁.length, (π₁ ++ π₂)[t]? = π₁[t]? := fun t ht =>
    List.getElem?_append_left ht
  simp only [dagLineOk, hget idx hidx] at hok ⊢
  cases hp : π₁[idx]? with
  | none => rw [hp] at hok; cases hok
  | some p =>
    rw [hp] at hok
    rcases p with ⟨φ, just⟩
    cases just with
    | axK _ _ | axS _ _ _ | axDNE _ | axMono _ _ _ | axDist _ _ _ _
    | axInnerNec _ _ | axDiagFwd _ _ | axDiagBwd _ _
    | axHenkinFwd _ | axHenkinBwd _ => exact hok
    | mp i j =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
      obtain ⟨⟨hi, hj⟩, hm⟩ := hok
      rw [hget i (by omega), hget j (by omega)]
      exact ⟨⟨hi, hj⟩, hm⟩
    | nec a lo hi =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
      refine ⟨⟨⟨⟨h1, h2⟩, ?_⟩, ?_⟩, ?_⟩
      · intro d hd
        rw [hget (lo + d) (by omega)]
        exact h3 d hd
      · have hseq : dagSliceLen (π₁ ++ π₂) lo hi = dagSliceLen π₁ lo hi := by
          simp only [dagSliceLen]
          congr 1
          refine List.map_congr_left fun d hd => ?_
          have hd' := List.mem_range.mp hd
          rw [hget (lo + d) (by omega)]
        rw [hseq]; exact h4
      · rw [hget hi (by omega)]; exact h5

private theorem dagLineOk_append_shift (π₁ π₂ : DAGProof) (t : ℕ) (ht : t < π₂.length)
    (hok : dagLineOk π₂ t = true) :
    dagLineOk (π₁ ++ dagShiftProof π₁.length π₂) (π₁.length + t) = true := by
  let n := π₁.length
  let π := π₁ ++ dagShiftProof n π₂
  have hget : ∀ u (hu : u < π₂.length),
      π[n + u]? = (π₂[u]?).map fun l => (l.1, l.2.shiftUp n) := by
    intro u hu
    simp only [π, n, List.getElem?_append_right (Nat.le_add_right π₁.length u),
      Nat.add_sub_cancel_left, dagShiftProof, List.getElem?_map]
  simp only [dagLineOk] at hok ⊢
  rw [hget t ht]
  cases hp : π₂[t]? with
  | none => rw [hp] at hok; cases hok
  | some p =>
    rw [hp] at hok
    rcases p with ⟨φ, just⟩
    simp only [Option.map_some]
    cases just with
    | axK _ _ | axS _ _ _ | axDNE _ | axMono _ _ _ | axDist _ _ _ _
    | axInnerNec _ _ | axDiagFwd _ _ | axDiagBwd _ _
    | axHenkinFwd _ | axHenkinBwd _ =>
      simpa [DAGJust.shiftUp] using hok
    | mp i j =>
      simp only [DAGJust.shiftUp, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
      obtain ⟨⟨hi, hj⟩, hm⟩ := hok
      rw [Nat.add_comm i n, Nat.add_comm j n, hget i (by omega), hget j (by omega)]
      cases hpi : π₂[i]? with
      | none => rw [hpi] at hm; cases hm
      | some p1 =>
        cases hpj : π₂[j]? with
        | none => rw [hpi, hpj] at hm; cases hm
        | some p2 =>
          rw [hpi, hpj] at hm
          exact ⟨⟨by omega, by omega⟩, hm⟩
    | nec a lo hi =>
      simp only [DAGJust.shiftUp, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_range] at hok ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
      have hcomm2 : hi + n = n + hi := Nat.add_comm hi n
      refine ⟨⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩, ?_⟩
      · intro d hd
        have hd' : d < hi + 1 - lo := by omega
        have heq : lo + n + d = n + (lo + d) := by omega
        rw [heq, hget (lo + d) (by omega)]
        have hc := h3 d hd'
        cases hpd : π₂[lo + d]? with
        | none => rw [hpd] at hc; cases hc
        | some pd =>
          rw [hpd] at hc
          simp only [Option.map_some, Option.getD_some] at hc ⊢
          cases hjd : pd.2 with
          | mp i₁ i₂ =>
            simp only [hjd, DAGJust.closedFrom, Bool.and_eq_true, decide_eq_true_eq] at hc
            simp only [DAGJust.shiftUp, DAGJust.closedFrom, Bool.and_eq_true, decide_eq_true_eq]
            omega
          | nec _ lo'' _ =>
            simp only [hjd, DAGJust.closedFrom, decide_eq_true_eq] at hc
            simp only [DAGJust.shiftUp, DAGJust.closedFrom, decide_eq_true_eq]
            omega
          | _ => rfl
      · have hseq : dagSliceLen π (lo + n) (hi + n) = dagSliceLen π₂ lo hi := by
          simp only [dagSliceLen]
          have hr : hi + n + 1 - (lo + n) = hi + 1 - lo := by omega
          rw [hr]
          congr 1
          refine List.map_congr_left fun d hd => ?_
          have hd' : d < hi + 1 - lo := List.mem_range.mp hd
          have heq : lo + n + d = n + (lo + d) := by omega
          rw [heq, hget (lo + d) (by omega)]
          cases hpd : π₂[lo + d]? with
          | none => rfl
          | some pd => simp
        rw [hseq]; exact h4
      · rw [hcomm2, hget hi (by omega)]
        cases hphi : π₂[hi]? with
        | none => rw [hphi] at h5; cases h5
        | some phi => rw [hphi] at h5; exact h5

/-- Modus ponens rule on `dagThmAt` (overhead `c_mp = 1`). -/
theorem dagThmAt_mp {a b : ℕ} {φ ψ : DAGSent}
    (h1 : dagThmAt a (.imp φ ψ)) (h2 : dagThmAt b φ) : dagThmAt (a + b + 1) ψ := by
  obtain ⟨π₁, hπ₁⟩ := h1
  obtain ⟨π₂, hπ₂⟩ := h2
  simp only [dagCheckProof, Bool.and_eq_true, decide_eq_true_eq] at hπ₁ hπ₂
  obtain ⟨⟨hv₁, hl₁⟩, hc₁⟩ := hπ₁
  obtain ⟨⟨hv₂, hl₂⟩, hc₂⟩ := hπ₂
  have hv₁' := hv₁
  have hv₂' := hv₂
  simp only [dagValidProof, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hv₁' hv₂'
  let n₁ := π₁.length
  let n₂ := π₂.length
  let body := π₁ ++ dagShiftProof n₁ π₂
  let π := body ++ [(ψ, .mp (n₁ - 1) (n₁ + (n₂ - 1)))]
  refine ⟨π, ?_⟩
  simp only [dagCheckProof, Bool.and_eq_true, decide_eq_true_eq]
  have hlen_body : body.length = n₁ + n₂ := by simp [body, dagShiftProof, n₁, n₂]
  have hlen_π : π.length = n₁ + n₂ + 1 := by simp [π, hlen_body]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [dagValidProof, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, hlen_π]
    refine ⟨by omega, fun idx hidx => ?_⟩
    by_cases h1lt : idx < n₁
    · have hok := dagLineOk_append_left π₁ (dagShiftProof n₁ π₂) idx h1lt (hv₁'.2 idx h1lt)
      exact dagLineOk_append_left body _ idx (by omega) hok
    · by_cases h2lt : idx < n₁ + n₂
      · have hok := dagLineOk_append_shift π₁ π₂ (idx - n₁) (by omega) (hv₂'.2 (idx - n₁) (by omega))
        have heq : n₁ + (idx - n₁) = idx := by omega
        rw [heq] at hok
        exact dagLineOk_append_left body _ idx (by omega) hok
      · have hidx_eq : idx = n₁ + n₂ := by omega
        subst hidx_eq
        simp only [dagLineOk, π]
        have hlast_get : (body ++ [(ψ, .mp (n₁ - 1) (n₁ + (n₂ - 1)))])[n₁ + n₂]? =
            some (ψ, .mp (n₁ - 1) (n₁ + (n₂ - 1))) := by
          rw [List.getElem?_append_right (by omega), hlen_body, Nat.sub_self]; rfl
        have hget1 : (body ++ [(ψ, .mp (n₁ - 1) (n₁ + (n₂ - 1)))])[n₁ - 1]? = π₁[n₁ - 1]? := by
          rw [List.getElem?_append_left (by omega)]
          exact List.getElem?_append_left (by omega)
        have hget2 : (body ++ [(ψ, .mp (n₁ - 1) (n₁ + (n₂ - 1)))])[n₁ + (n₂ - 1)]? =
            (π₂[n₂ - 1]?).map (fun l => (l.1, l.2.shiftUp n₁)) := by
          rw [List.getElem?_append_left (by omega)]
          have hle : π₁.length ≤ n₁ + (n₂ - 1) := Nat.le_add_right n₁ _
          rw [List.getElem?_append_right hle]
          simp only [n₁, Nat.add_sub_cancel_left, dagShiftProof, List.getElem?_map]
        rw [hlast_get]
        dsimp only
        rw [hget1, hget2]
        cases hp1 : π₁[n₁ - 1]? with
        | none => rw [hp1] at hc₁; cases hc₁
        | some p1 =>
          cases hp2 : π₂[n₂ - 1]? with
          | none => rw [hp2] at hc₂; cases hc₂
          | some p2 =>
            rw [hp1] at hc₁; rw [hp2] at hc₂
            simp only [Option.map_some, Option.bind_some, Option.getD_some,
              Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc₁ hc₂ ⊢
            exact ⟨⟨by omega, by omega⟩, by rw [hc₁, hc₂]⟩
  · have : dagProofLen π = dagProofLen π₁ + dagProofLen π₂ + 1 := by
      simp only [π, body, dagProofLen_append, dagProofLen_shift]
      simp [dagProofLen, DAGJust.cost]
    omega
  · rw [hlen_π, Nat.add_sub_cancel]
    have : π[n₁ + n₂]? = some (ψ, .mp (n₁ - 1) (n₁ + (n₂ - 1))) := by
      simp only [π]
      rw [List.getElem?_append_right (by omega), hlen_body, Nat.sub_self]; rfl
    rw [this]; simp

/-- External bounded necessitation on `dagThmAt` with linear expansion `E a = 2 * a + 2`. -/
theorem dagThmAt_ext_nec {a : ℕ} {φ : DAGSent} (h : dagThmAt a φ) :
    dagThmAt (2 * a + 2) (.box a φ) := by
  obtain ⟨π₀, hπ₀⟩ := h
  simp only [dagCheckProof, Bool.and_eq_true, decide_eq_true_eq] at hπ₀
  obtain ⟨⟨hv₀, hl₀⟩, hc₀⟩ := hπ₀
  have hv₀' := hv₀
  simp only [dagValidProof, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hv₀'
  let n := π₀.length
  let π := π₀ ++ [(.box a φ, .nec a 0 (n - 1))]
  refine ⟨π, ?_⟩
  simp only [dagCheckProof, Bool.and_eq_true, decide_eq_true_eq]
  have hlen_π : π.length = n + 1 := by simp [π, n]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [dagValidProof, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, hlen_π]
    refine ⟨by omega, fun idx hidx => ?_⟩
    by_cases hlt : idx < n
    · exact dagLineOk_append_left π₀ _ idx hlt (hv₀'.2 idx hlt)
    · have heq : idx = n := by omega
      subst heq
      simp only [dagLineOk, π]
      have hlast : (π₀ ++ [(.box a φ, .nec a 0 (n - 1))])[n]? =
          some (.box a φ, .nec a 0 (n - 1)) := by
        rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      rw [hlast]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
      refine ⟨⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩, ?_⟩
      · intro d hd
        have hdlt : d < n := by omega
        rw [Nat.zero_add, List.getElem?_append_left hdlt]
        cases hpd : π₀[d]? with
        | none =>
          have := List.getElem?_eq_none_iff.mp hpd
          omega
        | some pd =>
          simp only [Option.map_some, Option.getD_some]
          cases pd.2 <;> simp [DAGJust.closedFrom]
      · have hseq : dagSliceLen (π₀ ++ [(.box a φ, .nec a 0 (n - 1))]) 0 (n - 1) =
            dagProofLen π₀ := by
          simp only [dagSliceLen, dagProofLen]
          have hr : n - 1 + 1 - 0 = π₀.length := by omega
          rw [hr]
          have h1 : ∀ (l : DAGProof),
              ((List.range l.length).map fun d =>
                (((l ++ [(.box a φ, .nec a 0 (n - 1))])[0 + d]?).map fun p => p.2.cost).getD 0) =
              l.map fun p => p.2.cost := by
            intro l
            apply List.ext_getElem
            · simp
            · intro i h1 _
              simp only [List.length_map, List.length_range] at h1
              simp [List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
          rw [h1 π₀]
        rw [hseq]; exact hl₀
      · rw [List.getElem?_append_left (by omega)]
        cases hp : π₀[n - 1]? with
        | none => rw [hp] at hc₀; cases hc₀
        | some p =>
          rw [hp] at hc₀
          simp only [Option.map_some, Option.getD_some, beq_iff_eq] at hc₀ ⊢
          simp [hc₀]
  · have hlen : dagProofLen π = dagProofLen π₀ + (1 + Nat.size a) := by
      simp only [π, dagProofLen_append]
      simp [dagProofLen, DAGJust.cost]
    have hsize : Nat.size a ≤ a := by
      have h1 := size_le_log2_succ a
      by_cases ha : a = 0
      · subst ha; simp
      · have h2 : Nat.log2 a < a := (Nat.log2_lt ha).mpr Nat.lt_two_pow_self
        omega
    omega
  · rw [hlen_π, Nat.add_sub_cancel]
    have : π[n]? = some (.box a φ, .nec a 0 (n - 1)) := by
      simp only [π]
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    rw [this]; simp

/-- **Soundness of `concreteDAGSystem`:** every valid DAG proof proves a true sentence under
`dagEval val`. -/
theorem dag_sound (val : ℕ → Prop) : ∀ {k φ}, dagThmAt k φ → dagEval val φ := by
  intro k φ ⟨π, hπ⟩
  simp only [dagCheckProof, Bool.and_eq_true, decide_eq_true_eq] at hπ
  obtain ⟨⟨hvalid, _⟩, hconcl⟩ := hπ
  have hvalid' := hvalid
  simp only [dagValidProof, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hvalid'
  have hall : ∀ idx < π.length,
      match π[idx]? with | some l => dagEval val l.1 | none => True := by
    intro idx
    refine Nat.strongRecOn idx fun idx ih hidx => ?_
    have hok := hvalid'.2 idx hidx
    simp only [dagLineOk] at hok
    cases hp : π[idx]? with
    | none => trivial
    | some p =>
      rw [hp] at hok
      rcases p with ⟨ψ, just⟩
      cases just with
      | axK a b =>
        simp only [beq_iff_eq] at hok; subst hok
        intro ha _; exact ha
      | axS a b c =>
        simp only [beq_iff_eq] at hok; subst hok
        intro habc hab ha; exact habc ha (hab ha)
      | axDNE a =>
        simp only [beq_iff_eq] at hok; subst hok
        intro hnn; exact Classical.byContradiction fun ha => hnn ha
      | axMono a b p =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        obtain ⟨hab, rfl⟩ := hok
        rintro ⟨π', hπ'⟩
        simp only [dagCheckProof, Bool.and_eq_true, decide_eq_true_eq] at hπ'
        exact ⟨π', by simp [dagCheckProof, hπ'.1.1, hπ'.1.2.trans hab, hπ'.2]⟩
      | axDist a b p q =>
        simp only [beq_iff_eq] at hok; subst hok
        intro h1 h2; exact dagThmAt_mp h1 h2
      | axInnerNec a p =>
        simp only [beq_iff_eq] at hok; subst hok
        intro h1; exact dagThmAt_ext_nec h1
      | axDiagFwd b p =>
        simp only [beq_iff_eq] at hok; subst hok
        exact id
      | axDiagBwd b p =>
        simp only [beq_iff_eq] at hok; subst hok
        exact id
      | axHenkinFwd b =>
        simp only [beq_iff_eq] at hok; subst hok
        exact id
      | axHenkinBwd b =>
        simp only [beq_iff_eq] at hok; subst hok
        exact id
      | mp i j =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hi, hj⟩, hm⟩ := hok
        have ih1 := ih i hi (by omega)
        have ih2 := ih j hj (by omega)
        cases hpi : π[i]? with
        | none => rw [hpi] at hm; cases hm
        | some p1 =>
          cases hpj : π[j]? with
          | none => rw [hpi, hpj] at hm; cases hm
          | some p2 =>
            rw [hpi, hpj] at hm; rw [hpi] at ih1; rw [hpj] at ih2
            simp only [Option.map_some, Option.bind_some, Option.getD_some, beq_iff_eq] at hm
            dsimp only at ih1 ih2
            rw [hm] at ih1
            exact ih1 ih2
      | nec a lo hi =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
        obtain ⟨⟨⟨⟨hlo, hhi⟩, hcl⟩, hsl⟩, hm⟩ := hok
        obtain ⟨hsub_v, hsub_l, hsub_last⟩ :=
          dag_subproof_valid π hvalid lo hi hlo (by omega) hcl
        cases hphi : π[hi]? with
        | none => rw [hphi] at hm; cases hm
        | some phi =>
          rw [hphi] at hm
          simp only [Option.map_some, Option.getD_some, beq_iff_eq] at hm; subst hm
          let sub : DAGProof := (List.range (hi + 1 - lo)).map fun d =>
            let l := π.getD (lo + d) (.bot, .mp 0 0)
            (l.1, l.2.shiftDown lo)
          refine ⟨sub, ?_⟩
          simp only [dagCheckProof, Bool.and_eq_true, decide_eq_true_eq, sub, hsub_v, true_and,
            hsub_l, hsl, hsub_last, Option.map_some, Option.getD_some]
          simp [List.getD_eq_getElem?_getD, hphi]
  have hlast := hall (π.length - 1) (by omega)
  cases hp : π[π.length - 1]? with
  | none => rw [hp] at hconcl; cases hconcl
  | some p =>
    rw [hp] at hconcl hlast
    simp only [Option.map_some, Option.getD_some, beq_iff_eq] at hconcl
    dsimp only at hlast
    rwa [← hconcl]

private theorem dag_single_axiom {φ : DAGSent} {just : DAGJust} {k : ℕ}
    (hok : dagLineOk [(φ, just)] 0 = true) (hcost : just.cost ≤ k) :
    dagThmAt k φ :=
  ⟨[(φ, just)], by
    simp [dagCheckProof, dagValidProof, dagProofLen, hok, hcost]⟩

/-- **Concrete Inhabitation of `SizedSystem` (`concreteDAGSystem`):** a primitive-recursively
checkable, provably consistent sized proof system over `dagLang.zeroSized` with linear expansion
`E a = 2 * a + 2`. -/
def concreteDAGSystem : SizedSystem dagLang.zeroSized where
  ThmAt := dagThmAt
  c_mp := 1
  thm_mono := fun {a b φ} hab ⟨π, hπ⟩ => by
    simp only [dagCheckProof, Bool.and_eq_true, decide_eq_true_eq] at hπ
    exact ⟨π, by simp [dagCheckProof, hπ.1.1, hπ.1.2.trans hab, hπ.2]⟩
  ax_k := ⟨1, 0, fun φ ψ =>
    dag_single_axiom (just := .axK φ ψ) (by simp [dagLineOk, PropLang.zeroSized, dagLang])
      (by simp [DAGJust.cost])⟩
  ax_s := ⟨1, 0, fun φ ψ χ =>
    dag_single_axiom (just := .axS φ ψ χ) (by simp [dagLineOk, PropLang.zeroSized, dagLang])
      (by simp [DAGJust.cost])⟩
  ax_dne := ⟨1, 0, fun φ =>
    dag_single_axiom (just := .axDNE φ)
      (by simp [dagLineOk, PropLang.zeroSized, dagLang, PropLang.neg])
      (by simp [DAGJust.cost])⟩
  mp := dagThmAt_mp
  Box := DAGSent.box
  E := fun a => 2 * a + 2
  E_le := ⟨2, 1, fun a => by rw [pow_one]; omega⟩
  size_box := ⟨0, 0, fun _ _ => le_rfl⟩
  box_mono := ⟨3, 1, fun a b φ hab =>
    dag_single_axiom (just := .axMono a b φ)
      (by simp [dagLineOk, PropLang.zeroSized, dagLang, hab])
      (by
        have ha := size_le_log2_succ a
        have hb := size_le_log2_succ b
        have hle := log2_mono hab
        simp only [DAGJust.cost, PropLang.zeroSized, pow_one]; omega)⟩
  box_dist := ⟨3, 1, fun a b φ ψ =>
    dag_single_axiom (just := .axDist a b φ ψ)
      (by simp [dagLineOk, PropLang.zeroSized, dagLang])
      (by
        have ha := size_le_log2_succ a
        have hb := size_le_log2_succ b
        simp only [DAGJust.cost, PropLang.zeroSized, pow_one]; omega)⟩
  ext_nec := dagThmAt_ext_nec
  inner_nec := ⟨2, 1, fun a φ =>
    dag_single_axiom (just := .axInnerNec a φ)
      (by simp [dagLineOk, PropLang.zeroSized, dagLang])
      (by
        have ha := size_le_log2_succ a
        simp only [DAGJust.cost, PropLang.zeroSized, pow_one]; omega)⟩
  diag := ⟨2, 1, fun b p =>
    ⟨.lobFix b p, Nat.zero_le _,
      dag_single_axiom (just := .axDiagFwd b p)
        (by simp [dagLineOk, PropLang.zeroSized, dagLang])
        (by have := size_le_log2_succ b; simp only [DAGJust.cost, PropLang.zeroSized, pow_one]; omega),
      dag_single_axiom (just := .axDiagBwd b p)
        (by simp [dagLineOk, PropLang.zeroSized, dagLang])
        (by have := size_le_log2_succ b; simp only [DAGJust.cost, PropLang.zeroSized, pow_one]; omega)⟩⟩

/-- Sound standard interpretation for `concreteDAGSystem` (for any atom valuation `val`). -/
def dagSoundInterp (val : ℕ → Prop) : SoundInterp concreteDAGSystem.toSizedProp where
  Holds := dagEval val
  sound := dag_sound val
  not_bot := fun h => h
  holds_imp := Iff.rfl

/-- **Consistency of `concreteDAGSystem`:** `⊥` is not provable at any proof-length budget `k`. -/
theorem concreteDAGSystem_consistent : ∀ k, ¬ concreteDAGSystem.ThmAt k .bot :=
  (dagSoundInterp (fun _ => True)).consistent

/-- Non-standard model forcing all `box` formulas to `True`, proving `concreteDAGSystem` never
proves bounded consistency `¬ Box n bot` at any budget `m`. -/
private def dagEvalAllBoxesTrue : DAGSent → Prop
  | .atom _ => True
  | .bot => False
  | .imp p q => dagEvalAllBoxesTrue p → dagEvalAllBoxesTrue q
  | .box _ _ => True
  | .lobFix _ p => True → dagEvalAllBoxesTrue p
  | .henkinFix _ => True

theorem concreteDAGSystem_no_bounded_con (m n : ℕ) :
    ¬ concreteDAGSystem.ThmAt m (dagLang.neg (.box n .bot)) := by
  intro ⟨π, hπ⟩
  simp only [dagCheckProof, Bool.and_eq_true, decide_eq_true_eq] at hπ
  obtain ⟨⟨hvalid, _⟩, hconcl⟩ := hπ
  simp only [dagValidProof, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hvalid
  have hall : ∀ idx < π.length,
      match π[idx]? with | some l => dagEvalAllBoxesTrue l.1 | none => True := by
    intro idx
    refine Nat.strongRecOn idx fun idx ih hidx => ?_
    have hok := hvalid.2 idx hidx
    simp only [dagLineOk] at hok
    cases hp : π[idx]? with
    | none => trivial
    | some p =>
      rw [hp] at hok
      rcases p with ⟨ψ, just⟩
      cases just with
      | axK a b => simp only [beq_iff_eq] at hok; subst hok; intro ha _; exact ha
      | axS a b c => simp only [beq_iff_eq] at hok; subst hok; intro h1 h2 h3; exact h1 h3 (h2 h3)
      | axDNE a =>
        simp only [beq_iff_eq] at hok; subst hok
        intro hnn; exact Classical.byContradiction fun ha => hnn ha
      | axMono a b p =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        obtain ⟨_, rfl⟩ := hok; intro _; trivial
      | axDist a b p q =>
        simp only [beq_iff_eq] at hok; subst hok; intro _ _; trivial
      | axInnerNec a p =>
        simp only [beq_iff_eq] at hok; subst hok; intro _; trivial
      | axDiagFwd b p =>
        simp only [beq_iff_eq] at hok; subst hok; exact id
      | axDiagBwd b p =>
        simp only [beq_iff_eq] at hok; subst hok; exact id
      | axHenkinFwd b =>
        simp only [beq_iff_eq] at hok; subst hok; intro _; trivial
      | axHenkinBwd b =>
        simp only [beq_iff_eq] at hok; subst hok; intro _; trivial
      | mp i j =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hi, hj⟩, hm⟩ := hok
        have ih1 := ih i hi (by omega)
        have ih2 := ih j hj (by omega)
        cases hpi : π[i]? with
        | none => rw [hpi] at hm; cases hm
        | some p1 =>
          cases hpj : π[j]? with
          | none => rw [hpi, hpj] at hm; cases hm
          | some p2 =>
            rw [hpi, hpj] at hm; rw [hpi] at ih1; rw [hpj] at ih2
            simp only [Option.map_some, Option.bind_some, Option.getD_some, beq_iff_eq] at hm
            dsimp only at ih1 ih2
            rw [hm] at ih1; exact ih1 ih2
      | nec a lo hi =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        cases hphi : π[hi]? with
        | none => rw [hphi] at hok; simp at hok
        | some phi =>
          rw [hphi] at hok
          simp only [Option.map_some, Option.getD_some, beq_iff_eq] at hok
          rw [hok.2]; trivial
  have hlast := hall (π.length - 1) (by omega)
  cases hp : π[π.length - 1]? with
  | none => rw [hp] at hconcl; cases hconcl
  | some p =>
    rw [hp] at hconcl hlast
    simp only [Option.map_some, Option.getD_some] at hconcl
    have hpeq : p.1 = DAGSent.imp (DAGSent.box n DAGSent.bot) DAGSent.bot :=
      beq_iff_eq.mp hconcl
    dsimp only at hlast
    rw [hpeq] at hlast
    exact hlast trivial

/-- No sentence is provable in `concreteDAGSystem` at budget `0` (every proof has length `≥ 1`). -/
theorem concreteDAGSystem_not_thmAt_zero (φ : DAGSent) : ¬ concreteDAGSystem.ThmAt 0 φ := by
  rintro ⟨π, hπ⟩
  simp only [dagCheckProof, dagValidProof, Bool.and_eq_true, decide_eq_true_eq] at hπ
  obtain ⟨⟨⟨hlen, _⟩, hcost⟩, _⟩ := hπ
  cases π with
  | nil => simp at hlen
  | cons l rest =>
    have h1 : 1 ≤ l.2.cost := l.2.cost_pos
    simp only [dagProofLen, List.map_cons, List.sum_cons] at hcost
    omega

/-- **Concrete Inhabitation & Phase Transition for `DUPOC` and `CUPOD` in `concreteDAGSystem`:**
Using the concrete Henkin fixed-point family `p k := DAGSent.henkinFix k`:
1. At budget `k = 0`: `DUPOC(0)` vs `DUPOC(0)` returns `(D, D)` and `CUPOD(0)` vs `CUPOD(0)`
   returns `(C, C)`;
2. Above `k_hat`: `DUPOC(k)` vs `DUPOC(k)` flips to `(C, C)` and `CUPOD(k)` vs `CUPOD(k)` flips
   to `(D, D)`. -/
theorem concreteDAG_dupoc_cupod_phase_transition :
    let p : ℕ → DAGSent := fun k => .henkinFix k
    (dupocAction concreteDAGSystem.toSizedProp p 0 = .D ∧
      cupodAction concreteDAGSystem.toSizedProp p 0 = .C) ∧
    ∃ k_hat : ℕ, ∀ k, k_hat ≤ k →
      dupocAction concreteDAGSystem.toSizedProp p k = .C ∧
      cupodAction concreteDAGSystem.toSizedProp p k = .D := by
  intro p
  have h0 : ¬ concreteDAGSystem.ThmAt 0 (p 0) := concreteDAGSystem_not_thmAt_zero (p 0)
  let pf : dagLang.zeroSized.logFam.Sent := dagLang.zeroFam p
  have hspec : (concreteDAGSystem.hilbert atTop Nat.log2).Thm
      (dagLang.zeroSized.logFam.imp (concreteDAGSystem.box _ logBdd_id pf) pf) :=
    concreteDAGSystem.thm_of ((PolyBdd.const 2).add PolyBdd.scale)
      (Eventually.of_forall fun k =>
        dag_single_axiom (just := .axHenkinBwd k)
          (by simp [dagLineOk]; exact beq_iff_eq.mpr rfl)
          (by have := size_le_log2_succ k; simp only [DAGJust.cost]; omega))
  obtain ⟨kD, hkD⟩ := dupoc_self_cooperates concreteDAGSystem pf pf hspec hspec
  obtain ⟨kC, hkC⟩ := cupod_self_defects concreteDAGSystem pf pf hspec hspec
  refine ⟨⟨by simp [dupocAction, h0], by simp [cupodAction, h0]⟩,
    max kD kC, fun k hk => ⟨(hkD k ((le_max_left _ _).trans hk)).1,
      (hkC k ((le_max_right _ _).trans hk)).1⟩⟩

end SOA.Logic.BoundedLob
