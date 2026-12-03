import SOA.Solomonoff.Tactic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Critch's Parametric Bounded Löb Theorem, Concrete DAG Proof Checker, & Bounded Agents

Formalizes resource-bounded provability, **Critch's Parametric Bounded Löb Theorem**
(`arXiv:1602.04184`), a concrete consistent `Primrec`-verified DAG proof system, and the
headline game-theoretic applications from Critch (2016) and Critch–Dennis–Russell (2022):

1. **Elementary Explicit Thresholds (`polyTwoPowThreshold`, `polyLog_le_linear`):**
   * Pure `ℕ` closed-form thresholds proving `C * (n + 1)^d ≤ 2^n` and `C * (log₂ x + 1)^d ≤ x`
     with no real-analysis overhead and completely explicit computable witnesses `k_hat`.

2. **Abstract Resource-Bounded Derivability (`PropLang`, `BoundedSystem`, `SoundInterp`):**
   * Length-indexed provability `ThmAt : ℕ → L.Sent → Prop` (`⊢[k] φ`), monotone in `k`,
     internal bounded box `Box : ℕ → L.Sent → L.Sent`, expansion function `E : ℕ → ℕ`,
     propositional Hilbert basis with constant overhead, `box_mono`, `box_dist`, `ext_nec`,
     `inner_nec`, and `Box`-guarded parametric diagonalization `param_diag`.
   * **`parametric_bounded_lob_of_fit`**: general monotone-`E` Parametric Bounded Löb theorem.
   * **`parametric_bounded_lob`**: explicit threshold `k_hat` and explicit polylogarithmic output
     proof-length bound `g k ≤ f k` for any polynomial expansion `E` and polylogarithmic Löb
     hypothesis `⊢[c_p + d_p * (log₂ k + 1)^r_p] (Box (f k) (p k) ⟶ p k)`.
   * **`parametric_bounded_lob_linear`**: immediate specialization to linear schedules `f k = k / s`.

3. **Concrete Inhabitation (`ConcreteDAGSystem`):**
   * `DAGSent` (`atom`, `bot`, `imp`, `box`, `lobFix`) and slice-checked DAG proofs
     `DAGProof := List (DAGSent × DAGJust)` with binary-size numeral costs (`Nat.size`) and
     linear expansion `E a = 2 * a + 2`.
   * Proves `Primcodable DAGSent`, `Primcodable DAGJust`, `Primrec checkProof` (via `primrec_tac`),
     soundness `dag_sound` under a standard truth interpretation `dagSoundInterp`, strict
     consistency `∀ k, ¬ ConcreteDAGSystem.ThmAt k .bot`, AND unprovability of bounded
     consistency `∀ m n, ¬ ConcreteDAGSystem.ThmAt m (neg (box n bot))`.

4. **Bounded Open-Source Agents (`gfair_bounded_cooperation`, `dupoc_self_cooperates`,
   `cupod_self_defects`):**
   * Unexploitability of `DUPOC(k)` (`dupoc_unexploitable`) and non-exploitation of `CUPOD(k)`
     (`cupod_never_exploits`).
   * **Critch Theorem 4 (`gfair_bounded_cooperation`):** any two `G`-fair bounded agents
     `A_m, B_n` mutually cooperate `(C, C)` for all `m, n ≥ k_hat` (asymmetric parameters!).
   * **Critch–Dennis–Russell Theorem 3.4 (`cupod_self_defects`):** two `CUPOD(k)` agents
     mutually defect `(D, D)` for all `k ≥ k_hat`, refuting the no-proof conjecture.
   * Concrete inhabited witnesses for `DUPOC` and `CUPOD` inside `ConcreteDAGSystem`.

## References

* A. Critch, *Parametric Bounded Löb's Theorem and Robust Cooperation of Bounded Agents*,
  arXiv:1602.04184 (2016) / Journal of Symbolic Logic 84(4) (2019), 1368–1381.
* A. Critch, M. Dennis, S. Russell, *Cooperative and Uncooperative Institution Designs:
  Surprises and Problems in Open-Source Game Theory*, arXiv:2208.07006 (2022).
-/

namespace SOA.Logic.BoundedLob

open Encodable Denumerable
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

/-! ### 2. Propositional Language & Abstract Resource-Bounded Derivability -/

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

/-- An abstract resource-bounded proof system over propositional language `L`, capturing
Critch's (2016) bounded provability axioms with explicit proof-length accounting. -/
structure BoundedSystem (L : PropLang) where
  /-- `ThmAt k φ` means `φ` has a valid proof of length at most `k`. -/
  ThmAt : ℕ → L.Sent → Prop
  /-- Internal bounded provability predicate `□_k φ`. -/
  Box : ℕ → L.Sent → L.Sent
  /-- Proof-checking expansion function `E : ℕ → ℕ`. -/
  E : ℕ → ℕ
  c_ax : ℕ
  c_mp : ℕ
  c_mono : ℕ
  c_dist : ℕ
  c_nec : ℕ
  c_diag : ℕ
  d_diag : ℕ
  E_mono : Monotone E
  thm_mono : ∀ {a b φ}, a ≤ b → ThmAt a φ → ThmAt b φ
  ax_k : ∀ φ ψ, ThmAt c_ax (L.imp φ (L.imp ψ φ))
  ax_s : ∀ φ ψ χ, ThmAt c_ax (L.imp (L.imp φ (L.imp ψ χ)) (L.imp (L.imp φ ψ) (L.imp φ χ)))
  ax_dne : ∀ φ, ThmAt c_ax (L.imp (L.neg (L.neg φ)) φ)
  mp : ∀ {a b φ ψ}, ThmAt a (L.imp φ ψ) → ThmAt b φ → ThmAt (a + b + c_mp) ψ
  box_mono : ∀ {a b} φ, a ≤ b →
    ThmAt (c_mono + Nat.log2 a + Nat.log2 b) (L.imp (Box a φ) (Box b φ))
  box_dist : ∀ a b φ ψ,
    ThmAt (c_dist + Nat.log2 a + Nat.log2 b)
      (L.imp (Box a (L.imp φ ψ)) (L.imp (Box b φ) (Box (a + b + c_mp) ψ)))
  ext_nec : ∀ {a φ}, ThmAt a φ → ThmAt (E a) (Box a φ)
  inner_nec : ∀ a φ,
    ThmAt (c_nec + Nat.log2 a) (L.imp (Box a φ) (Box (E a) (Box a φ)))
  /-- Parametric `Box`-guarded Löb diagonalization: for any budget schedule `b` and target
  family `p`, produces a family `ψ` satisfying `ψ k ↔ (Box (b k) (ψ k) ⟶ p k)` with
  `O(log₂ (b k))`-length bidirectional proofs. -/
  param_diag : ∀ (b : ℕ → ℕ) (p : ℕ → L.Sent), ∃ ψ : ℕ → L.Sent,
    (∀ k, ThmAt (c_diag + d_diag * Nat.log2 (b k))
      (L.imp (ψ k) (L.imp (Box (b k) (ψ k)) (p k)))) ∧
    (∀ k, ThmAt (c_diag + d_diag * Nat.log2 (b k))
      (L.imp (L.imp (Box (b k) (ψ k)) (p k)) (ψ k)))

/-- A sound truth interpretation for a bounded proof system `S`, guaranteeing consistency and
faithful semantics of `Box k φ` as `S.ThmAt k φ`. -/
structure SoundInterp {L : PropLang} (S : BoundedSystem L) where
  holds : L.Sent → Prop
  holds_bot : ¬ holds L.bot
  holds_imp : ∀ {φ ψ}, holds (L.imp φ ψ) ↔ (holds φ → holds ψ)
  holds_box : ∀ {k φ}, holds (S.Box k φ) ↔ S.ThmAt k φ
  sound : ∀ {k φ}, S.ThmAt k φ → holds φ

theorem SoundInterp.consistent {L : PropLang} {S : BoundedSystem L} (I : SoundInterp S) :
    ∀ k, ¬ S.ThmAt k L.bot :=
  fun _ h => I.holds_bot (I.sound h)

theorem SoundInterp.holds_neg {L : PropLang} {S : BoundedSystem L} (I : SoundInterp S)
    {φ : L.Sent} : I.holds (L.neg φ) ↔ ¬ I.holds φ := by
  simp only [PropLang.neg, I.holds_imp]
  exact ⟨fun h hp => I.holds_bot (h hp), fun h hp => False.elim (h hp)⟩

theorem SoundInterp.holds_conj {L : PropLang} {S : BoundedSystem L} (I : SoundInterp S)
    {φ ψ : L.Sent} : I.holds (L.conj φ ψ) ↔ (I.holds φ ∧ I.holds ψ) := by
  simp only [PropLang.conj, I.holds_neg, I.holds_imp]
  tauto

/-! ### 3. Derived Propositional Combinators with Explicit Proof-Length Costs -/

namespace BoundedSystem

variable {L : PropLang} (S : BoundedSystem L)

def c_id : ℕ := 3 * S.c_ax + 2 * S.c_mp
def c_mpu : ℕ := S.c_ax + 2 * S.c_mp
def c_comp : ℕ := 2 * S.c_ax + 3 * S.c_mp
def c_flip : ℕ := 2 * S.c_ax + S.c_mp + S.c_comp
def c_comp_thm : ℕ := 2 * S.c_ax + S.c_comp + S.c_flip
def c_flip_thm : ℕ := 2 * S.c_ax + S.c_mp + S.c_comp_thm + S.c_comp
def c_efq : ℕ := 2 * S.c_ax + S.c_comp
def c_imp_neg : ℕ := S.c_id + S.c_flip + S.c_efq + S.c_comp_thm + S.c_mp + S.c_comp + S.c_flip
def c_conj_left : ℕ := S.c_imp_neg + S.c_comp_thm + S.c_mp + S.c_ax + S.c_comp
def c_conj_right : ℕ := S.c_ax + S.c_comp_thm + S.c_mp + S.c_ax + S.c_comp
def c_conj_intro : ℕ := S.c_id + S.c_flip + S.c_flip_thm + S.c_comp
def c_conj_under : ℕ := S.c_conj_intro + S.c_comp + S.c_mpu

theorem thm_id (φ : L.Sent) : S.ThmAt S.c_id (L.imp φ φ) := by
  have h := S.mp (S.mp (S.ax_s φ (L.imp φ φ) φ) (S.ax_k φ (L.imp φ φ))) (S.ax_k φ φ)
  exact S.thm_mono (by simp only [c_id]; omega) h

theorem thm_mp_under {a b : ℕ} {φ ψ χ : L.Sent}
    (h1 : S.ThmAt a (L.imp φ (L.imp ψ χ))) (h2 : S.ThmAt b (L.imp φ ψ)) :
    S.ThmAt (a + b + S.c_mpu) (L.imp φ χ) :=
  S.thm_mono (by simp only [c_mpu]; omega) (S.mp (S.mp (S.ax_s φ ψ χ) h1) h2)

theorem thm_comp {a b : ℕ} {φ ψ χ : L.Sent}
    (h1 : S.ThmAt a (L.imp φ ψ)) (h2 : S.ThmAt b (L.imp ψ χ)) :
    S.ThmAt (a + b + S.c_comp) (L.imp φ χ) := by
  have hk := S.mp (S.ax_k (L.imp ψ χ) φ) h2
  have h := S.thm_mp_under hk h1
  exact S.thm_mono (by simp only [c_comp, c_mpu]; omega) h

theorem thm_flip {a : ℕ} {φ ψ χ : L.Sent}
    (h : S.ThmAt a (L.imp φ (L.imp ψ χ))) :
    S.ThmAt (a + S.c_flip) (L.imp ψ (L.imp φ χ)) :=
  S.thm_mono (by simp only [c_flip]; omega)
    (S.thm_comp (S.ax_k ψ φ) (S.mp (S.ax_s φ ψ χ) h))

theorem thm_comp_thm (φ ψ χ : L.Sent) :
    S.ThmAt S.c_comp_thm (L.imp (L.imp φ ψ) (L.imp (L.imp ψ χ) (L.imp φ χ))) :=
  S.thm_mono (by simp only [c_comp_thm]; omega)
    (S.thm_flip (S.thm_comp (S.ax_k (L.imp ψ χ) φ) (S.ax_s φ ψ χ)))

theorem thm_flip_thm (φ ψ χ : L.Sent) :
    S.ThmAt S.c_flip_thm (L.imp (L.imp φ (L.imp ψ χ)) (L.imp ψ (L.imp φ χ))) := by
  have h1 := S.mp (S.thm_comp_thm ψ (L.imp φ ψ) (L.imp φ χ)) (S.ax_k ψ φ)
  exact S.thm_mono (by simp only [c_flip_thm]; omega) (S.thm_comp (S.ax_s φ ψ χ) h1)

theorem thm_efq (φ : L.Sent) : S.ThmAt S.c_efq (L.imp L.bot φ) :=
  S.thm_mono (by simp only [c_efq]; omega) (S.thm_comp (S.ax_k L.bot (L.neg φ)) (S.ax_dne φ))

theorem thm_imp_of_neg (φ ψ : L.Sent) : S.ThmAt S.c_imp_neg (L.imp (L.neg φ) (L.imp φ ψ)) := by
  have h1 := S.thm_flip (S.thm_id (L.neg φ))
  have h_post := S.mp (S.ax_s (L.neg φ) L.bot ψ)
    (S.mp (S.ax_k (L.imp L.bot ψ) (L.neg φ)) (S.thm_efq ψ))
  have h3 := S.thm_comp h1 h_post
  exact S.thm_mono (by simp only [c_imp_neg, c_comp_thm, c_comp, c_flip]; omega) (S.thm_flip h3)

theorem thm_conj_left_ax (φ ψ : L.Sent) : S.ThmAt S.c_conj_left (L.imp (L.conj φ ψ) φ) := by
  have h1 := S.thm_imp_of_neg φ (L.neg ψ)
  have h2 := S.mp (S.thm_comp_thm (L.neg φ) (L.imp φ (L.neg ψ)) L.bot) h1
  exact S.thm_mono (by simp only [c_conj_left]; omega) (S.thm_comp h2 (S.ax_dne φ))

theorem thm_conj_right_ax (φ ψ : L.Sent) : S.ThmAt S.c_conj_right (L.imp (L.conj φ ψ) ψ) := by
  have h1 := S.ax_k (L.neg ψ) φ
  have h2 := S.mp (S.thm_comp_thm (L.neg ψ) (L.imp φ (L.neg ψ)) L.bot) h1
  exact S.thm_mono (by simp only [c_conj_right]; omega) (S.thm_comp h2 (S.ax_dne ψ))

theorem thm_conj_intro_ax (φ ψ : L.Sent) :
    S.ThmAt S.c_conj_intro (L.imp φ (L.imp ψ (L.conj φ ψ))) := by
  have h1 := S.thm_flip (S.thm_id (L.imp φ (L.neg ψ)))
  have h2 := S.thm_comp h1 (S.thm_flip_thm (L.imp φ (L.neg ψ)) ψ L.bot)
  exact S.thm_mono (by simp only [c_conj_intro]; omega) h2

theorem thm_conj_under {a b : ℕ} {γ φ ψ : L.Sent}
    (h1 : S.ThmAt a (L.imp γ φ)) (h2 : S.ThmAt b (L.imp γ ψ)) :
    S.ThmAt (a + b + S.c_conj_under) (L.imp γ (L.conj φ ψ)) :=
  S.thm_mono (by simp only [c_conj_under]; omega)
    (S.thm_mp_under (S.thm_comp h1 (S.thm_conj_intro_ax φ ψ)) h2)

/-- Distribute a short proof `⊢[a] (φ ⟶ ψ)` through `Box` at budget `b`. -/
theorem box_map {a b : ℕ} {φ ψ : L.Sent} (h : S.ThmAt a (L.imp φ ψ)) :
    S.ThmAt (S.c_dist + Nat.log2 a + Nat.log2 b + S.E a + S.c_mp)
      (L.imp (S.Box b φ) (S.Box (a + b + S.c_mp) ψ)) :=
  S.mp (S.box_dist a b φ ψ) (S.ext_nec h)

/-! ### 4. Critch's Parametric Bounded Löb Theorem (Theorem 3 of Critch 2016) -/

/-- Exact diagonal proof-length budget for `ψ k` in the proof of Parametric Bounded Löb. -/
def lobPsiCost (b_k f_k L_p : ℕ) : ℕ :=
  let L_d := S.c_diag + S.d_diag * Nat.log2 b_k
  let m₁ := L_d + b_k + S.c_mp
  let m₂ := m₁ + S.E b_k + S.c_mp
  L_d +
    ((S.c_dist + Nat.log2 L_d + Nat.log2 b_k) + S.E L_d + S.c_mp +
     (S.c_dist + Nat.log2 m₁ + Nat.log2 (S.E b_k)) + S.c_comp +
     (S.c_nec + Nat.log2 b_k) + S.c_mpu +
     (S.c_mono + Nat.log2 m₂ + Nat.log2 f_k) + S.c_comp +
     L_p + S.c_comp) +
    S.c_mp

/-- Exact inner box target `m₂` reached inside the proof of Parametric Bounded Löb. -/
def lobBoxTarget (b_k : ℕ) : ℕ :=
  (S.c_diag + S.d_diag * Nat.log2 b_k) + b_k + S.c_mp + S.E b_k + S.c_mp

/-- **General Parametric Bounded Löb Theorem (arbitrary monotone `E`):**
For any schedules `b, f : ℕ → ℕ`, target family `p : ℕ → L.Sent`, and hypothesis length `L_p : ℕ → ℕ`,
if `⊢[L_p k] (Box (f k) (p k) ⟶ p k)` and for all `k ≥ k₀` the diagonal budget `b k` fits both
inwardly (`lobPsiCost (b k) (f k) (L_p k) ≤ b k`) and outwardly (`lobBoxTarget (b k) ≤ f k`),
then for all `k ≥ k₀`, `⊢[b k + E (b k) + c_mp] (p k)` with `b k + E (b k) + c_mp ≤ f k`. -/
theorem parametric_bounded_lob_of_fit
    (p : ℕ → L.Sent) (b f L_p : ℕ → ℕ) (k₀ : ℕ)
    (hp : ∀ k, k₀ ≤ k → S.ThmAt (L_p k) (L.imp (S.Box (f k) (p k)) (p k)))
    (hin : ∀ k, k₀ ≤ k → S.lobPsiCost (b k) (f k) (L_p k) ≤ b k)
    (hout : ∀ k, k₀ ≤ k → S.lobBoxTarget (b k) ≤ f k) :
    ∀ k, k₀ ≤ k →
      S.ThmAt (b k + S.E (b k) + S.c_mp) (p k) ∧
      b k + S.E (b k) + S.c_mp ≤ f k := by
  obtain ⟨ψ, hfwd, hbwd⟩ := S.param_diag b p
  intro k hk
  let L_d := S.c_diag + S.d_diag * Nat.log2 (b k)
  let m₁ := L_d + b k + S.c_mp
  let m₂ := m₁ + S.E (b k) + S.c_mp
  have h1 : S.ThmAt (S.E L_d) (S.Box L_d (L.imp (ψ k) (L.imp (S.Box (b k) (ψ k)) (p k)))) :=
    S.ext_nec (hfwd k)
  have h2 := S.mp (S.box_dist L_d (b k) (ψ k) (L.imp (S.Box (b k) (ψ k)) (p k))) h1
  have h3 := S.thm_comp h2 (S.box_dist m₁ (S.E (b k)) (S.Box (b k) (ψ k)) (p k))
  have h4 := S.thm_mp_under h3 (S.inner_nec (b k) (ψ k))
  have hm₂ : m₂ ≤ f k := hout k hk
  have h5 := S.thm_comp h4 (S.box_mono (p k) hm₂)
  have h6 := S.thm_comp h5 (hp k hk)
  have h7 := S.mp (hbwd k) h6
  have h7_le : S.ThmAt (b k) (ψ k) :=
    S.thm_mono (by simpa only [lobPsiCost, L_d, m₁, m₂] using hin k hk) h7
  have h8 : S.ThmAt (S.E (b k)) (S.Box (b k) (ψ k)) := S.ext_nec h7_le
  have h9 := S.mp h6 h8
  have h6_le_bk :
      (S.c_dist + Nat.log2 L_d + Nat.log2 (b k) + S.E L_d + S.c_mp +
       (S.c_dist + Nat.log2 m₁ + Nat.log2 (S.E (b k))) + S.c_comp +
       (S.c_nec + Nat.log2 (b k)) + S.c_mpu +
       (S.c_mono + Nat.log2 m₂ + Nat.log2 (f k)) + S.c_comp +
       L_p k + S.c_comp) ≤ b k := by
    have h_in := hin k hk
    simp only [lobPsiCost] at h_in
    change L_d +
      (S.c_dist + Nat.log2 L_d + Nat.log2 (b k) + S.E L_d + S.c_mp +
       (S.c_dist + Nat.log2 m₁ + Nat.log2 (S.E (b k))) + S.c_comp +
       (S.c_nec + Nat.log2 (b k)) + S.c_mpu +
       (S.c_mono + Nat.log2 m₂ + Nat.log2 (f k)) + S.c_comp +
       L_p k + S.c_comp) + S.c_mp ≤ b k at h_in
    omega
  have h9' : S.ThmAt (b k + S.E (b k) + S.c_mp) (p k) :=
    S.thm_mono (by dsimp only [m₂] at h6_le_bk; omega) h9
  refine ⟨h9', ?_⟩
  have : m₂ = L_d + b k + S.c_mp + S.E (b k) + S.c_mp := rfl
  omega

/-- Explicit diagonal-schedule coefficients `(B₁, B₀)` for polynomial-expansion Parametric
Bounded Löb with polylog hypothesis length `c_p + d_p * (log₂ k + 1)^r_p` and `log₂ (f k) ≤
c_f + d_f * (log₂ k + 1)^r_p`. -/
def pbltDiagSlope (d_p d_f : ℕ) : ℕ := d_p + d_f + 1

def pbltDiagConst (c_p c_f : ℕ) : ℕ :=
  c_p + c_f + 2 * S.c_dist + S.c_nec + S.c_mono + 3 * S.c_comp + S.c_mpu + 2 * S.c_mp + 1

/-- Explicit polylogarithmic diagonal schedule `b k`. -/
def pbltDiagBudget (c_p d_p c_f d_f r_p k : ℕ) : ℕ :=
  pbltDiagSlope d_p d_f * (Nat.log2 k + 1) ^ (max 1 r_p) + S.pbltDiagConst c_p c_f

/-- Explicit threshold `k_hat` for `parametric_bounded_lob`. -/
def pbltThreshold (e_c e_d c_p d_p c_f d_f r_p k₀ : ℕ) : ℕ :=
  let r := max 1 r_p
  let B₁ := pbltDiagSlope d_p d_f
  let B₀ := S.pbltDiagConst c_p c_f
  let K_b := Nat.log2 (B₁ + B₀ + 1) + 2 + r
  let K_d := S.c_diag + S.d_diag * K_b + 1
  let K_m₁ := K_d + K_b + Nat.log2 (S.c_mp + 1) + 4
  let K_E := Nat.log2 (e_c + 1) + e_d * (K_b + 1) + 2
  let K_m₂ := K_m₁ + K_E + Nat.log2 (S.c_mp + 1) + 4
  let C_poly := 2 * K_d + 2 * K_b + K_m₁ + K_E + K_m₂ + e_c * K_d ^ e_d + 1
  let deg := max 1 e_d
  max k₀ (2 ^ (polyLogThreshold C_poly deg))

/-- **Critch's Parametric Bounded Löb Theorem (`parametric_bounded_lob`, Theorem 3 of Critch
2016, generalized to polylogarithmic hypothesis lengths):**
Given a polynomial bound `E a ≤ e_c * (a + 1)^e_d`, a budget schedule `f` dominating
`lobBoxTarget (b k)` with `log₂ (f k) ≤ c_f + d_f * (log₂ k + 1)^r_p`, and proofs
`⊢[c_p + d_p * (log₂ k + 1)^r_p] (Box (f k) (p k) ⟶ p k)` for `k ≥ k₀`, there is an explicit
threshold `k_hat := S.pbltThreshold ...` and an explicit polylogarithmic proof-length bound
`g k := b k + E (b k) + c_mp` such that for all `k ≥ k_hat`,
`⊢[g k] (p k)`, `g k ≤ f k`, and `g k ≤ C_out * (log₂ k + 1)^(max 1 r_p * max 1 e_d)`. -/
theorem parametric_bounded_lob
    {e_c e_d c_p d_p c_f d_f r_p k₀ : ℕ}
    (hE : ∀ a, S.E a ≤ e_c * (a + 1) ^ e_d)
    (p : ℕ → L.Sent) (f : ℕ → ℕ)
    (hp : ∀ k, k₀ ≤ k →
      S.ThmAt (c_p + d_p * (Nat.log2 k + 1) ^ r_p) (L.imp (S.Box (f k) (p k)) (p k)))
    (hf_log : ∀ k, k₀ ≤ k → Nat.log2 (f k) ≤ c_f + d_f * (Nat.log2 k + 1) ^ r_p)
    (hf_dom : ∀ k, k₀ ≤ k → S.lobBoxTarget (S.pbltDiagBudget c_p d_p c_f d_f r_p k) ≤ f k) :
    let b := S.pbltDiagBudget c_p d_p c_f d_f r_p
    let g := fun k => b k + S.E (b k) + S.c_mp
    let k_hat := S.pbltThreshold e_c e_d c_p d_p c_f d_f r_p k₀
    ∀ k, k_hat ≤ k →
      S.ThmAt (g k) (p k) ∧
      g k ≤ f k ∧
      g k ≤ (pbltDiagSlope d_p d_f + S.pbltDiagConst c_p c_f + 1 + S.c_mp +
        e_c * (pbltDiagSlope d_p d_f + S.pbltDiagConst c_p c_f + 1) ^ e_d) *
        (Nat.log2 k + 1) ^ (max 1 r_p * max 1 e_d) := by
  intro b g k_hat
  have hfit : ∀ k, k_hat ≤ k →
      S.ThmAt (g k) (p k) ∧ g k ≤ f k := by
    refine S.parametric_bounded_lob_of_fit p b f
      (fun k => c_p + d_p * (Nat.log2 k + 1) ^ r_p) k_hat
      (fun k hk => hp k ((le_max_left _ _).trans hk))
      ?_
      (fun k hk => hf_dom k ((le_max_left _ _).trans hk))
    intro k hk
    have hk₀ : k₀ ≤ k := (le_max_left _ _).trans hk
    have hk_pow : 2 ^ (polyLogThreshold _ _) ≤ k := (le_max_right _ _).trans hk
    set r := max 1 r_p
    set B₁ := pbltDiagSlope d_p d_f
    set B₀ := S.pbltDiagConst c_p c_f
    set n := Nat.log2 k + 1
    set K_b := Nat.log2 (B₁ + B₀ + 1) + 2 + r
    set K_d := S.c_diag + S.d_diag * K_b + 1
    set K_m₁ := K_d + K_b + Nat.log2 (S.c_mp + 1) + 4
    set K_E := Nat.log2 (e_c + 1) + e_d * (K_b + 1) + 2
    set K_m₂ := K_m₁ + K_E + Nat.log2 (S.c_mp + 1) + 4
    set C_poly := 2 * K_d + 2 * K_b + K_m₁ + K_E + K_m₂ + e_c * K_d ^ e_d + 1
    set deg := max 1 e_d
    have hn_ge : polyLogThreshold C_poly deg ≤ n := by
      have hk_ne : k ≠ 0 := by
        have : 1 ≤ 2 ^ polyLogThreshold C_poly deg := Nat.one_le_two_pow
        omega
      have : polyLogThreshold C_poly deg ≤ Nat.log2 k := (Nat.le_log2 hk_ne).mpr hk_pow
      omega
    have hpoly : C_poly * (Nat.log2 n + 1) ^ deg ≤ n :=
      polyLog_le_linear C_poly deg n hn_ge
    set u := Nat.log2 n + 1
    have hu_pos : 1 ≤ u := by omega
    have hu_le_pow : u ≤ u ^ deg := Nat.le_self_pow (by omega) u
    have hn_pow_ge : n ≤ n ^ r := Nat.le_self_pow (by omega) n
    -- Bound `log₂ (b k + 1)` by `K_b * u`
    have hbk_le : b k + 1 ≤ (B₁ + B₀ + 1) * n ^ r := by
      have : 1 ≤ n ^ r := Nat.one_le_pow _ _ (by omega)
      have hbdef : b k = B₁ * n ^ r + B₀ := rfl
      rw [hbdef]
      calc B₁ * n ^ r + B₀ + 1
          ≤ B₁ * n ^ r + (B₀ + 1) * n ^ r := by
            have := Nat.le_mul_of_pos_right (B₀ + 1) this
            omega
        _ = (B₁ + B₀ + 1) * n ^ r := by ring
    have hlog_bk1 : Nat.log2 (b k + 1) ≤ K_b * u := by
      calc Nat.log2 (b k + 1)
          ≤ Nat.log2 ((B₁ + B₀ + 1) * n ^ r) := log2_mono hbk_le
        _ ≤ Nat.log2 (B₁ + B₀ + 1) + Nat.log2 (n ^ r) + 1 := log2_mul_le _ _
        _ ≤ Nat.log2 (B₁ + B₀ + 1) + r * u + 1 := by
            have hpow : Nat.log2 (n ^ r) ≤ r * u := log2_pow_le n r
            omega
        _ ≤ (Nat.log2 (B₁ + B₀ + 1) + 2) * u + r * u := by
            have := Nat.le_mul_of_pos_right (Nat.log2 (B₁ + B₀ + 1) + 2) hu_pos; omega
        _ = K_b * u := by simp only [K_b]; ring
    have hlog_bk : Nat.log2 (b k) ≤ K_b * u :=
      (log2_mono (Nat.le_succ _)).trans hlog_bk1
    -- Bound `L_d` and `E L_d`
    set L_d := S.c_diag + S.d_diag * Nat.log2 (b k)
    have hLd_le : L_d + 1 ≤ K_d * u := by
      have h1 : S.c_diag + 1 ≤ (S.c_diag + 1) * u := Nat.le_mul_of_pos_right _ hu_pos
      have h2 : S.d_diag * Nat.log2 (b k) ≤ S.d_diag * (K_b * u) :=
        Nat.mul_le_mul_left _ hlog_bk
      calc L_d + 1 = (S.c_diag + 1) + S.d_diag * Nat.log2 (b k) := by ring
        _ ≤ (S.c_diag + 1) * u + S.d_diag * (K_b * u) := by omega
        _ = K_d * u := by simp only [K_d]; ring
    have hlog_Ld : Nat.log2 L_d ≤ K_d * u := (log2_le_self L_d).trans (by omega)
    have hELd_le : S.E L_d ≤ (e_c * K_d ^ e_d) * u ^ deg := by
      have h1 := hE L_d
      have h2 : (L_d + 1) ^ e_d ≤ (K_d * u) ^ e_d := Nat.pow_le_pow_left hLd_le e_d
      have h3 : u ^ e_d ≤ u ^ deg := Nat.pow_le_pow_right hu_pos (le_max_right 1 e_d)
      calc S.E L_d ≤ e_c * (L_d + 1) ^ e_d := h1
        _ ≤ e_c * (K_d * u) ^ e_d := Nat.mul_le_mul_left _ h2
        _ = (e_c * K_d ^ e_d) * u ^ e_d := by rw [Nat.mul_pow]; ring
        _ ≤ (e_c * K_d ^ e_d) * u ^ deg := Nat.mul_le_mul_left _ h3
    -- Bound `log₂ m₁`, `log₂ (E (b k))`, `log₂ m₂`
    set m₁ := L_d + b k + S.c_mp
    have hlog_m₁ : Nat.log2 m₁ ≤ K_m₁ * u := by
      have h1 : Nat.log2 m₁ ≤
          Nat.log2 L_d + Nat.log2 (b k) + Nat.log2 S.c_mp + 2 := by
        have ha := log2_add_le (L_d + b k) S.c_mp
        have hb := log2_add_le L_d (b k)
        change Nat.log2 (L_d + b k + S.c_mp) ≤ _
        omega
      have h2 : Nat.log2 S.c_mp ≤ Nat.log2 (S.c_mp + 1) := log2_mono (Nat.le_succ _)
      have h3 : (Nat.log2 (S.c_mp + 1) + 4) ≤ (Nat.log2 (S.c_mp + 1) + 4) * u :=
        Nat.le_mul_of_pos_right _ hu_pos
      calc Nat.log2 m₁ ≤ K_d * u + K_b * u + (Nat.log2 (S.c_mp + 1) + 4) * u := by omega
        _ = K_m₁ * u := by simp only [K_m₁]; ring
    have hlog_Ebk : Nat.log2 (S.E (b k)) ≤ K_E * u := by
      have h1 : Nat.log2 (S.E (b k)) ≤ Nat.log2 (e_c * (b k + 1) ^ e_d) := log2_mono (hE (b k))
      have h2 := log2_mul_le e_c ((b k + 1) ^ e_d)
      have h3 := log2_pow_le (b k + 1) e_d
      have h4 : Nat.log2 e_c ≤ Nat.log2 (e_c + 1) := log2_mono (Nat.le_succ _)
      have h5 : e_d * (Nat.log2 (b k + 1) + 1) ≤ e_d * ((K_b + 1) * u) := by
        apply Nat.mul_le_mul_left
        calc Nat.log2 (b k + 1) + 1 ≤ K_b * u + u := by omega
          _ = (K_b + 1) * u := by ring
      have h6 : Nat.log2 (e_c + 1) + 2 ≤ (Nat.log2 (e_c + 1) + 2) * u :=
        Nat.le_mul_of_pos_right _ hu_pos
      calc Nat.log2 (S.E (b k))
          ≤ (Nat.log2 (e_c + 1) + 2) * u + e_d * ((K_b + 1) * u) := by omega
        _ = K_E * u := by simp only [K_E]; ring
    set m₂ := m₁ + S.E (b k) + S.c_mp
    have hlog_m₂ : Nat.log2 m₂ ≤ K_m₂ * u := by
      have ha := log2_add_le (m₁ + S.E (b k)) S.c_mp
      have hb := log2_add_le m₁ (S.E (b k))
      have h1 : Nat.log2 m₂ ≤ Nat.log2 m₁ + Nat.log2 (S.E (b k)) + Nat.log2 S.c_mp + 2 := by
        change Nat.log2 (m₁ + S.E (b k) + S.c_mp) ≤ _
        omega
      have h2 : Nat.log2 S.c_mp ≤ Nat.log2 (S.c_mp + 1) := log2_mono (Nat.le_succ _)
      have h3 : (Nat.log2 (S.c_mp + 1) + 4) ≤ (Nat.log2 (S.c_mp + 1) + 4) * u :=
        Nat.le_mul_of_pos_right _ hu_pos
      calc Nat.log2 m₂ ≤ K_m₁ * u + K_E * u + (Nat.log2 (S.c_mp + 1) + 4) * u := by omega
        _ = K_m₂ * u := by simp only [K_m₂]; ring
    -- Sum all polylog-log overhead terms and dominate by `n ≤ n^r`
    have hover : L_d + Nat.log2 L_d + 2 * Nat.log2 (b k) + S.E L_d +
        Nat.log2 m₁ + Nat.log2 (S.E (b k)) + Nat.log2 m₂ ≤ n := by
      have hsum_u : L_d + Nat.log2 L_d + 2 * Nat.log2 (b k) +
          Nat.log2 m₁ + Nat.log2 (S.E (b k)) + Nat.log2 m₂ ≤
          (2 * K_d + 2 * K_b + K_m₁ + K_E + K_m₂) * u := by
        calc L_d + Nat.log2 L_d + 2 * Nat.log2 (b k) +
              Nat.log2 m₁ + Nat.log2 (S.E (b k)) + Nat.log2 m₂
            ≤ K_d * u + K_d * u + 2 * (K_b * u) + K_m₁ * u + K_E * u + K_m₂ * u := by omega
          _ = (2 * K_d + 2 * K_b + K_m₁ + K_E + K_m₂) * u := by ring
      have hsum_deg : (2 * K_d + 2 * K_b + K_m₁ + K_E + K_m₂) * u + S.E L_d ≤
          C_poly * u ^ deg := by
        have hlift : (2 * K_d + 2 * K_b + K_m₁ + K_E + K_m₂) * u ≤
            (2 * K_d + 2 * K_b + K_m₁ + K_E + K_m₂) * u ^ deg :=
          Nat.mul_le_mul_left _ hu_le_pow
        have : C_poly * u ^ deg =
            (2 * K_d + 2 * K_b + K_m₁ + K_E + K_m₂) * u ^ deg +
            (e_c * K_d ^ e_d) * u ^ deg + u ^ deg := by
          simp only [C_poly]; ring
        omega
      omega
    -- Combine with `L_p k` and `log₂ (f k)`
    have hpow_rp : n ^ r_p ≤ n ^ r := Nat.pow_le_pow_right (by omega) (le_max_right 1 r_p)
    have hf_le : Nat.log2 (f k) ≤ c_f + d_f * n ^ r := by
      have h1 : Nat.log2 (f k) ≤ c_f + d_f * n ^ r_p := hf_log k hk₀
      have h2 := Nat.mul_le_mul_left d_f hpow_rp
      omega
    have hLp_le : c_p + d_p * n ^ r_p ≤ c_p + d_p * n ^ r := by
      have := Nat.mul_le_mul_left d_p hpow_rp; omega
    have hbk_eq : b k = (d_p + d_f + 1) * n ^ r +
        (c_p + c_f + 2 * S.c_dist + S.c_nec + S.c_mono +
         3 * S.c_comp + S.c_mpu + 2 * S.c_mp + 1) := rfl
    have hmul_exp : (d_p + d_f + 1) * n ^ r = d_p * n ^ r + d_f * n ^ r + n ^ r := by ring
    simp only [lobPsiCost]
    change L_d +
      ((S.c_dist + Nat.log2 L_d + Nat.log2 (b k)) + S.E L_d + S.c_mp +
       (S.c_dist + Nat.log2 m₁ + Nat.log2 (S.E (b k))) + S.c_comp +
       (S.c_nec + Nat.log2 (b k)) + S.c_mpu +
       (S.c_mono + Nat.log2 m₂ + Nat.log2 (f k)) + S.c_comp +
       (c_p + d_p * n ^ r_p) + S.c_comp) + S.c_mp ≤ b k
    omega
  intro k hk
  obtain ⟨hthm, hle⟩ := hfit k hk
  refine ⟨hthm, hle, ?_⟩
  set n := Nat.log2 k + 1
  set r := max 1 r_p
  set ed := max 1 e_d
  set B₁ := pbltDiagSlope d_p d_f
  set B₀ := S.pbltDiagConst c_p c_f
  have hn_pos : 1 ≤ n := by omega
  have hnr_pos : 1 ≤ n ^ r := Nat.one_le_pow _ _ hn_pos
  have hbk1 : b k + 1 ≤ (B₁ + B₀ + 1) * n ^ r := by
    have hbdef : b k = B₁ * n ^ r + B₀ := rfl
    rw [hbdef]
    have := Nat.le_mul_of_pos_right (B₀ + 1) hnr_pos
    calc B₁ * n ^ r + B₀ + 1 ≤ B₁ * n ^ r + (B₀ + 1) * n ^ r := by omega
      _ = (B₁ + B₀ + 1) * n ^ r := by ring
  have hpow_le : n ^ r ≤ n ^ (r * ed) :=
    Nat.pow_le_pow_right hn_pos (Nat.le_mul_of_pos_right r (by omega))
  have hpow_ed : (n ^ r) ^ e_d ≤ n ^ (r * ed) := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right hn_pos (Nat.mul_le_mul_left r (le_max_right 1 e_d))
  have hEbk : S.E (b k) ≤ (e_c * (B₁ + B₀ + 1) ^ e_d) * n ^ (r * ed) := by
    calc S.E (b k) ≤ e_c * (b k + 1) ^ e_d := hE (b k)
      _ ≤ e_c * ((B₁ + B₀ + 1) * n ^ r) ^ e_d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbk1 _)
      _ = (e_c * (B₁ + B₀ + 1) ^ e_d) * (n ^ r) ^ e_d := by rw [Nat.mul_pow]; ring
      _ ≤ (e_c * (B₁ + B₀ + 1) ^ e_d) * n ^ (r * ed) := Nat.mul_le_mul_left _ hpow_ed
  have hbk_le : b k ≤ (B₁ + B₀ + 1) * n ^ (r * ed) :=
    (Nat.le_succ _).trans (hbk1.trans (Nat.mul_le_mul_left _ hpow_le))
  have hcmp_le : S.c_mp ≤ S.c_mp * n ^ (r * ed) :=
    Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hn_pos)
  calc g k = b k + S.E (b k) + S.c_mp := rfl
    _ ≤ (B₁ + B₀ + 1) * n ^ (r * ed) + (e_c * (B₁ + B₀ + 1) ^ e_d) * n ^ (r * ed) +
        S.c_mp * n ^ (r * ed) := by omega
    _ = (B₁ + B₀ + 1 + S.c_mp + e_c * (B₁ + B₀ + 1) ^ e_d) * n ^ (r * ed) := by ring

/-- Explicit upper bound on `S.lobBoxTarget (S.pbltDiagBudget ... k)` as a pure polylog term. -/
def pbltTargetPolyCoeff (e_c e_d c_p d_p c_f d_f : ℕ) : ℕ :=
  let B := pbltDiagSlope d_p d_f + S.pbltDiagConst c_p c_f + 1
  S.c_diag + (S.d_diag + 1) * B + 2 * S.c_mp + e_c * B ^ e_d

theorem lobBoxTarget_pbltDiagBudget_le
    {e_c e_d c_p d_p c_f d_f r_p : ℕ}
    (hE : ∀ a, S.E a ≤ e_c * (a + 1) ^ e_d) (k : ℕ) :
    S.lobBoxTarget (S.pbltDiagBudget c_p d_p c_f d_f r_p k) ≤
      S.pbltTargetPolyCoeff e_c e_d c_p d_p c_f d_f *
        (Nat.log2 k + 1) ^ (max 1 r_p * max 1 e_d) := by
  set n := Nat.log2 k + 1
  set r := max 1 r_p
  set ed := max 1 e_d
  set B₁ := pbltDiagSlope d_p d_f
  set B₀ := S.pbltDiagConst c_p c_f
  set B := B₁ + B₀ + 1
  set bk := S.pbltDiagBudget c_p d_p c_f d_f r_p k
  have hn_pos : 1 ≤ n := by omega
  have hpow1 : 1 ≤ n ^ (r * ed) := Nat.one_le_pow _ _ hn_pos
  have hpow_le : n ^ r ≤ n ^ (r * ed) :=
    Nat.pow_le_pow_right hn_pos (Nat.le_mul_of_pos_right r (by omega))
  have hbk1 : bk + 1 ≤ B * n ^ r := by
    have : 1 ≤ n ^ r := Nat.one_le_pow _ _ hn_pos
    have h1 : B₀ + 1 ≤ (B₀ + 1) * n ^ r := Nat.le_mul_of_pos_right _ this
    calc bk + 1 = B₁ * n ^ r + (B₀ + 1) := by rfl
      _ ≤ B₁ * n ^ r + (B₀ + 1) * n ^ r := by omega
      _ = B * n ^ r := by simp only [B]; ring
  have hbk_le : bk ≤ B * n ^ (r * ed) :=
    (Nat.le_succ _).trans (hbk1.trans (Nat.mul_le_mul_left _ hpow_le))
  have hlog_bk : Nat.log2 bk ≤ B * n ^ (r * ed) := (log2_le_self bk).trans hbk_le
  have hEbk : S.E bk ≤ (e_c * B ^ e_d) * n ^ (r * ed) := by
    have hpow_ed : (n ^ r) ^ e_d ≤ n ^ (r * ed) := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right hn_pos (Nat.mul_le_mul_left r (le_max_right 1 e_d))
    calc S.E bk ≤ e_c * (bk + 1) ^ e_d := hE bk
      _ ≤ e_c * (B * n ^ r) ^ e_d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbk1 _)
      _ = (e_c * B ^ e_d) * (n ^ r) ^ e_d := by rw [Nat.mul_pow]; ring
      _ ≤ (e_c * B ^ e_d) * n ^ (r * ed) := Nat.mul_le_mul_left _ hpow_ed
  have hc1 : S.c_diag ≤ S.c_diag * n ^ (r * ed) := Nat.le_mul_of_pos_right _ hpow1
  have hc2 : 2 * S.c_mp ≤ (2 * S.c_mp) * n ^ (r * ed) := Nat.le_mul_of_pos_right _ hpow1
  have hdd : S.d_diag * Nat.log2 bk ≤ (S.d_diag * B) * n ^ (r * ed) := by
    calc S.d_diag * Nat.log2 bk ≤ S.d_diag * (B * n ^ (r * ed)) := Nat.mul_le_mul_left _ hlog_bk
      _ = (S.d_diag * B) * n ^ (r * ed) := by ring
  simp only [lobBoxTarget, pbltTargetPolyCoeff]
  calc S.c_diag + S.d_diag * Nat.log2 bk + bk + S.c_mp + S.E bk + S.c_mp
      ≤ S.c_diag * n ^ (r * ed) + (S.d_diag * B) * n ^ (r * ed) +
        B * n ^ (r * ed) + (2 * S.c_mp) * n ^ (r * ed) + (e_c * B ^ e_d) * n ^ (r * ed) := by
          omega
    _ = (S.c_diag + (S.d_diag + 1) * B + 2 * S.c_mp + e_c * B ^ e_d) * n ^ (r * ed) := by ring

end BoundedSystem

/-- **Linear-Budget Corollary of Parametric Bounded Löb:** whenever `f k ≥ k / s - sub` (with
`s ≥ 1`) and `f k ≤ k` for `k ≥ k₀`, any polylogarithmic Löb hypothesis
`⊢[c_p + d_p * (log₂ k + 1)^r_p] (Box (f k) (p k) ⟶ p k)` yields an explicit threshold `k_hat`
such that `∀ k ≥ k_hat, ⊢[g k] (p k)` with `g k ≤ f k`. -/
theorem parametric_bounded_lob_linear' {L : PropLang} (S : BoundedSystem L)
    {e_c e_d c_p d_p r_p s sub k₀ : ℕ} (hs : 1 ≤ s)
    (hE : ∀ a, S.E a ≤ e_c * (a + 1) ^ e_d)
    (p : ℕ → L.Sent) (f : ℕ → ℕ)
    (hp : ∀ k, k₀ ≤ k →
      S.ThmAt (c_p + d_p * (Nat.log2 k + 1) ^ r_p) (L.imp (S.Box (f k) (p k)) (p k)))
    (hf_le : ∀ k, k₀ ≤ k → f k ≤ k)
    (hf_ge : ∀ k, k₀ ≤ k → k / s - sub ≤ f k) :
    let r := max 1 r_p
    let deg := r * max 1 e_d
    let C_dom := s * (S.pbltTargetPolyCoeff e_c e_d c_p d_p 0 1 + sub + 1)
    let k₁ := max k₀ (polyLogThreshold C_dom deg)
    let b := S.pbltDiagBudget c_p d_p 0 1 r
    let g := fun k => b k + S.E (b k) + S.c_mp
    let k_hat := S.pbltThreshold e_c e_d c_p d_p 0 1 r k₁
    ∀ k, k_hat ≤ k → S.ThmAt (g k) (p k) ∧ g k ≤ f k := by
  intro r deg C_dom k₁ b g k_hat k hk
  have hp' : ∀ j, k₀ ≤ j →
      S.ThmAt (c_p + d_p * (Nat.log2 j + 1) ^ r) (L.imp (S.Box (f j) (p j)) (p j)) := by
    intro j hj
    refine S.thm_mono ?_ (hp j hj)
    have : (Nat.log2 j + 1) ^ r_p ≤ (Nat.log2 j + 1) ^ r :=
      Nat.pow_le_pow_right (by omega) (le_max_right 1 r_p)
    have := Nat.mul_le_mul_left d_p this
    omega
  have hr_eq : max 1 r = r := Nat.max_eq_right (le_max_left 1 r_p)
  have hmain := S.parametric_bounded_lob (e_c := e_c) (e_d := e_d)
    (c_p := c_p) (d_p := d_p) (c_f := 0) (d_f := 1) (r_p := r) (k₀ := k₁)
    hE p f
    (fun j hj => hp' j ((le_max_left _ _).trans hj))
    (fun j hj => by
      have hj₀ : k₀ ≤ j := (le_max_left _ _).trans hj
      have h1 : Nat.log2 (f j) ≤ Nat.log2 j := log2_mono (hf_le j hj₀)
      have h2 : Nat.log2 j ≤ (Nat.log2 j + 1) ^ r :=
        Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.le_self_pow (by omega : r ≠ 0) (Nat.log2 j + 1)))
      simpa using h1.trans h2)
    (fun j hj => by
      have hj₀ : k₀ ≤ j := (le_max_left _ _).trans hj
      have hj_dom : polyLogThreshold C_dom deg ≤ j := (le_max_right _ _).trans hj
      have hpl := polyLog_le_linear C_dom deg j hj_dom
      have htg : S.lobBoxTarget (b j) ≤
          S.pbltTargetPolyCoeff e_c e_d c_p d_p 0 1 * (Nat.log2 j + 1) ^ deg := by
        simpa [b, deg, hr_eq] using
          S.lobBoxTarget_pbltDiagBudget_le (c_p := c_p) (d_p := d_p)
            (c_f := 0) (d_f := 1) (r_p := r) hE j
      have hpow1 : 1 ≤ (Nat.log2 j + 1) ^ deg := Nat.one_le_pow _ _ (by omega)
      have hmul : s * (S.lobBoxTarget (b j) + sub + 1) ≤ j := by
        have h1 : S.lobBoxTarget (b j) + sub + 1 ≤
            (S.pbltTargetPolyCoeff e_c e_d c_p d_p 0 1 + sub + 1) * (Nat.log2 j + 1) ^ deg := by
          have hsub : (sub + 1) ≤ (sub + 1) * (Nat.log2 j + 1) ^ deg :=
            Nat.le_mul_of_pos_right _ hpow1
          calc S.lobBoxTarget (b j) + sub + 1
              ≤ S.pbltTargetPolyCoeff e_c e_d c_p d_p 0 1 * (Nat.log2 j + 1) ^ deg +
                (sub + 1) * (Nat.log2 j + 1) ^ deg := by omega
            _ = (S.pbltTargetPolyCoeff e_c e_d c_p d_p 0 1 + sub + 1) *
                (Nat.log2 j + 1) ^ deg := by ring
        calc s * (S.lobBoxTarget (b j) + sub + 1)
            ≤ s * ((S.pbltTargetPolyCoeff e_c e_d c_p d_p 0 1 + sub + 1) *
                (Nat.log2 j + 1) ^ deg) := Nat.mul_le_mul_left s h1
          _ = C_dom * (Nat.log2 j + 1) ^ deg := by simp only [C_dom]; ring
          _ ≤ j := hpl
      have hdiv : S.lobBoxTarget (b j) + sub + 1 ≤ j / s :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using hmul)
      have hfg := hf_ge j hj₀
      change S.lobBoxTarget (b j) ≤ f j
      omega)
    k hk
  exact ⟨hmain.1, hmain.2.1⟩

/-! ### 5. Concrete Consistent `Primrec`-Verified Inhabitation (`ConcreteDAGSystem`) -/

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

/-- Executable bounded proof verifier `checkProof π k φ`: verifies that `π` is a valid DAG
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

/-- Concrete length-indexed provability in `ConcreteDAGSystem`. -/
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
      have hcomm1 : lo + n = n + lo := Nat.add_comm lo n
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
            · intro i h1 h2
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

/-- **Soundness of `ConcreteDAGSystem`:** every valid DAG proof proves a true sentence under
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

/-- **Concrete Inhabitation of `BoundedSystem` (`concreteDAGSystem`):** a genuine,
primitive-recursively checkable, provably consistent bounded proof system with linear expansion
`E a = 2 * a + 2`. -/
def concreteDAGSystem : BoundedSystem dagLang where
  ThmAt := dagThmAt
  Box := DAGSent.box
  E := fun a => 2 * a + 2
  c_ax := 1
  c_mp := 1
  c_mono := 3
  c_dist := 3
  c_nec := 2
  c_diag := 2
  d_diag := 1
  E_mono := fun _ _ h => by dsimp only; omega
  thm_mono := fun {a b φ} hab ⟨π, hπ⟩ => by
    simp only [dagCheckProof, Bool.and_eq_true, decide_eq_true_eq] at hπ
    exact ⟨π, by simp [dagCheckProof, hπ.1.1, hπ.1.2.trans hab, hπ.2]⟩
  ax_k := fun φ ψ => dag_single_axiom (just := .axK φ ψ) (by simp [dagLineOk, dagLang]) (by simp [DAGJust.cost])
  ax_s := fun φ ψ χ => dag_single_axiom (just := .axS φ ψ χ) (by simp [dagLineOk, dagLang]) (by simp [DAGJust.cost])
  ax_dne := fun φ => dag_single_axiom (just := .axDNE φ)
    (by simp [dagLineOk, dagLang, PropLang.neg]) (by simp [DAGJust.cost])
  mp := dagThmAt_mp
  box_mono := fun {a b} φ hab => dag_single_axiom (just := .axMono a b φ)
    (by simp [dagLineOk, dagLang, hab])
    (by
      have ha := size_le_log2_succ a
      have hb := size_le_log2_succ b
      simp only [DAGJust.cost]; omega)
  box_dist := fun a b φ ψ => dag_single_axiom (just := .axDist a b φ ψ)
    (by simp [dagLineOk, dagLang])
    (by
      have ha := size_le_log2_succ a
      have hb := size_le_log2_succ b
      simp only [DAGJust.cost]; omega)
  ext_nec := dagThmAt_ext_nec
  inner_nec := fun a φ => dag_single_axiom (just := .axInnerNec a φ)
    (by simp [dagLineOk, dagLang])
    (by
      have ha := size_le_log2_succ a
      simp only [DAGJust.cost]; omega)
  param_diag := fun b p =>
    ⟨fun k => .lobFix (b k) (p k),
     fun k => dag_single_axiom (just := .axDiagFwd (b k) (p k))
       (by simp [dagLineOk, dagLang])
       (by have := size_le_log2_succ (b k); simp only [DAGJust.cost]; omega),
     fun k => dag_single_axiom (just := .axDiagBwd (b k) (p k))
       (by simp [dagLineOk, dagLang])
       (by have := size_le_log2_succ (b k); simp only [DAGJust.cost]; omega)⟩

/-- Sound standard interpretation for `concreteDAGSystem` (for any atom valuation `val`). -/
def dagSoundInterp (val : ℕ → Prop) : SoundInterp concreteDAGSystem where
  holds := dagEval val
  holds_bot := fun h => h
  holds_imp := Iff.rfl
  holds_box := Iff.rfl
  sound := dag_sound val

/-- **Consistency of `concreteDAGSystem`:** `⊥` is not provable at any proof-length budget `k`. -/
theorem concreteDAGSystem_consistent : ∀ k, ¬ concreteDAGSystem.ThmAt k .bot :=
  (dagSoundInterp (fun _ => True)).consistent

/-- Non-standard model forcing all `box` formulas to `True`, proving `concreteDAGSystem` never
proves bounded consistency `¬ Box n bot` at any budget `m` (sharpness witness for Part I of
Open Problem 10!). -/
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

/-! ### 6. Bounded Open-Source Agents: Critch Theorem 4 & `CUPOD` Self-Defection -/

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
noncomputable def dupocAction {L : PropLang} (S : BoundedSystem L)
    (oppCoop : ℕ → L.Sent) (k : ℕ) : Action2 :=
  letI := Classical.propDecidable
  if S.ThmAt k (oppCoop k) then .C else .D

/-- Semantic execution of `CUPOD(k)` against an opponent represented by `oppDef k`:
defects iff `S` proves `oppDef k` within budget `k`. -/
noncomputable def cupodAction {L : PropLang} (S : BoundedSystem L)
    (oppDef : ℕ → L.Sent) (k : ℕ) : Action2 :=
  letI := Classical.propDecidable
  if S.ThmAt k (oppDef k) then .D else .C

/-- **Proposition 3.2 of Critch–Dennis–Russell (2022):** `DUPOC(k)` is unexploitable under any
sound interpretation — it never plays `C` when the opponent plays `D`. -/
theorem dupoc_unexploitable {L : PropLang} {S : BoundedSystem L} (I : SoundInterp S)
    (oppAct : ℕ → Action2) (oppCoop : ℕ → L.Sent)
    (hrep : ∀ k, I.holds (oppCoop k) ↔ oppAct k = .C) (k : ℕ) :
    ¬ (dupocAction S oppCoop k = .C ∧ oppAct k = .D) := by
  rintro ⟨hC, hD⟩
  simp only [dupocAction] at hC
  split_ifs at hC with hthm
  have := (hrep k).mp (I.sound hthm)
  rw [hD] at this; cases this

/-- **Proposition 3.1 of Critch–Dennis–Russell (2022):** `CUPOD(k)` never exploits its opponent
under any sound interpretation — it never plays `D` when the opponent plays `C`. -/
theorem cupod_never_exploits {L : PropLang} {S : BoundedSystem L} (I : SoundInterp S)
    (oppAct : ℕ → Action2) (oppDef : ℕ → L.Sent)
    (hrep : ∀ k, I.holds (oppDef k) ↔ oppAct k = .D) (k : ℕ) :
    ¬ (cupodAction S oppDef k = .D ∧ oppAct k = .C) := by
  rintro ⟨hD, hC⟩
  simp only [cupodAction] at hD
  split_ifs at hD with hthm
  have := (hrep k).mp (I.sound hthm)
  rw [hC] at this; cases this

/-- Helper: combine two mutual `Box`-triggered conditions `Box bA pB ⟶ pA` and `Box bB pA ⟶ pB`
into a single self-fulfilling conjunction `Box f (pA ⋀ pB) ⟶ (pA ⋀ pB)`. -/
theorem mutual_lob_step {L : PropLang} (S : BoundedSystem L)
    {cA cB bA bB f : ℕ} {pA pB : L.Sent}
    (hA : S.ThmAt cA (L.imp (S.Box bA pB) pA))
    (hB : S.ThmAt cB (L.imp (S.Box bB pA) pB))
    (hbA : S.c_conj_right + f + S.c_mp ≤ bA)
    (hbB : S.c_conj_left + f + S.c_mp ≤ bB) :
    S.ThmAt
      (cA + cB +
       (S.c_dist + Nat.log2 S.c_conj_right + Nat.log2 f + S.E S.c_conj_right + S.c_mp) +
       (S.c_dist + Nat.log2 S.c_conj_left + Nat.log2 f + S.E S.c_conj_left + S.c_mp) +
       (S.c_mono + Nat.log2 (S.c_conj_right + f + S.c_mp) + Nat.log2 bA) +
       (S.c_mono + Nat.log2 (S.c_conj_left + f + S.c_mp) + Nat.log2 bB) +
       4 * S.c_comp + S.c_conj_under)
      (L.imp (S.Box f (L.conj pA pB)) (L.conj pA pB)) := by
  have hprojR := S.box_map (b := f) (S.thm_conj_right_ax pA pB)
  have hprojL := S.box_map (b := f) (S.thm_conj_left_ax pA pB)
  have h1 := S.thm_comp (S.thm_comp hprojR (S.box_mono pB hbA)) hA
  have h2 := S.thm_comp (S.thm_comp hprojL (S.box_mono pA hbB)) hB
  exact S.thm_mono (by omega) (S.thm_conj_under h1 h2)

/-- **Critch Theorem 4 (`gfair_bounded_cooperation`):**
Let `A_m` and `B_n` be any two `G`-fair bounded agents over a polynomial-expansion sound
`BoundedSystem S`, where `G` satisfies `2^ℓ ≤ G ℓ` (so `G(log₂ n) ≥ n / 2`) and
`log₂ (G ℓ) ≤ cG + dG * ℓ` (satisfied e.g. by Critch's `G ℓ = 6 * 2^ℓ` with `cG = 3, dG = 1`),
and the agents' `G`-fairness specifications are provable in `O(log₂ m + log₂ n)` length:
* `⊢[cA + dA * (log₂ m + log₂ n)] (Box (m + G (log₂ n)) (pB m n) ⟶ pA m n)`,
* `⊢[cB + dB * (log₂ m + log₂ n)] (Box (n + G (log₂ m)) (pA m n) ⟶ pB m n)`.
Then there exists an explicit threshold `k_hat` such that for ALL `m ≥ k_hat` and ALL `n ≥ k_hat`,
both `A_m(B_n) = C` and `B_n(A_m) = C`! -/
theorem gfair_bounded_cooperation {L : PropLang} (S : BoundedSystem L) (I : SoundInterp S)
    {e_c e_d cA dA cB dB cG dG : ℕ}
    (hE : ∀ a, S.E a ≤ e_c * (a + 1) ^ e_d)
    (G : ℕ → ℕ) (hG_lo : ∀ ℓ, 2 ^ ℓ ≤ G ℓ) (hG_hi : ∀ ℓ, Nat.log2 (G ℓ) ≤ cG + dG * ℓ)
    (actA actB : ℕ → ℕ → Action2)
    (pA pB : ℕ → ℕ → L.Sent)
    (hrepA : ∀ m n, I.holds (pA m n) ↔ actA m n = .C)
    (hrepB : ∀ m n, I.holds (pB m n) ↔ actB m n = .C)
    (hfairA : ∀ m n,
      S.ThmAt (cA + dA * (Nat.log2 m + Nat.log2 n))
        (L.imp (S.Box (m + G (Nat.log2 n)) (pB m n)) (pA m n)))
    (hfairB : ∀ m n,
      S.ThmAt (cB + dB * (Nat.log2 m + Nat.log2 n))
        (L.imp (S.Box (n + G (Nat.log2 m)) (pA m n)) (pB m n))) :
    ∃ k_hat : ℕ, ∀ m n, k_hat ≤ m → k_hat ≤ n →
      actA m n = .C ∧ actB m n = .C := by
  let c_proj := max S.c_conj_left S.c_conj_right + S.c_mp
  let c_step :=
    cA + cB +
    2 * S.c_dist + Nat.log2 S.c_conj_right + Nat.log2 S.c_conj_left +
    S.E S.c_conj_right + S.E S.c_conj_left + 2 * S.c_mp +
    2 * S.c_mono + 2 * Nat.log2 (c_proj + 1) + 2 * cG +
    4 * S.c_comp + S.c_conj_under + 8
  let d_step := 2 * dA + 2 * dB + 2 * dG + 6
  let deg := max 1 1 * max 1 e_d
  let C_dom := 2 * (S.pbltTargetPolyCoeff e_c e_d c_step d_step 0 1 + c_proj + 1)
  let k₁ := max (2 * (c_proj + 2)) (polyLogThreshold C_dom deg)
  let k_hat := S.pbltThreshold e_c e_d c_step d_step 0 1 (max 1 1) k₁
  refine ⟨k_hat, fun m₀ n₀ hm₀ hn₀ => ?_⟩
  let M := max m₀ n₀
  let u : ℕ → ℕ := fun k => if k ≤ M then min m₀ k else k
  let v : ℕ → ℕ := fun k => if k ≤ M then min n₀ k else k
  have huv_max : ∀ k, max (u k) (v k) = k := by
    intro k
    by_cases hk : k ≤ M
    · simp only [u, v, hk, ↓reduceIte]
      have : k ≤ m₀ ∨ k ≤ n₀ := by
        simp only [M, le_max_iff] at hk; exact hk
      rcases this with h | h <;> omega
    · simp [u, v, hk]
  have huv_le : ∀ k, u k ≤ k ∧ v k ≤ k := by
    intro k; have := huv_max k; omega
  have hbudgetA : ∀ k, 2 * (c_proj + 2) ≤ k →
      S.c_conj_right + (k / 2 - c_proj) + S.c_mp ≤ u k + G (Nat.log2 (v k)) := by
    intro k hk
    have hm := huv_max k
    by_cases hu : u k = k
    · omega
    · have hv : v k = k := by omega
      have h2pow : k / 2 < 2 ^ Nat.log2 k := by
        have hlt := lt_two_pow_log2_succ k
        rw [Nat.pow_succ] at hlt; omega
      have hGk := hG_lo (Nat.log2 k)
      rw [hv]; omega
  have hbudgetB : ∀ k, 2 * (c_proj + 2) ≤ k →
      S.c_conj_left + (k / 2 - c_proj) + S.c_mp ≤ v k + G (Nat.log2 (u k)) := by
    intro k hk
    have hm := huv_max k
    by_cases hv : v k = k
    · omega
    · have hu : u k = k := by omega
      have h2pow : k / 2 < 2 ^ Nat.log2 k := by
        have hlt := lt_two_pow_log2_succ k
        rw [Nat.pow_succ] at hlt; omega
      have hGk := hG_lo (Nat.log2 k)
      rw [hu]; omega
  let p : ℕ → L.Sent := fun k => L.conj (pA (u k) (v k)) (pB (u k) (v k))
  let f : ℕ → ℕ := fun k => k / 2 - c_proj
  have hp_lob : ∀ k, 2 * (c_proj + 2) ≤ k →
      S.ThmAt (c_step + d_step * (Nat.log2 k + 1) ^ 1) (L.imp (S.Box (f k) (p k)) (p k)) := by
    intro k hk
    have hstep := mutual_lob_step S (f := f k) (hfairA (u k) (v k)) (hfairB (u k) (v k))
      (hbudgetA k hk) (hbudgetB k hk)
    refine S.thm_mono ?_ hstep
    have hlu : Nat.log2 (u k) ≤ Nat.log2 k := log2_mono (huv_le k).1
    have hlv : Nat.log2 (v k) ≤ Nat.log2 k := log2_mono (huv_le k).2
    have hlf : Nat.log2 (f k) ≤ Nat.log2 k := log2_mono (by simp only [f]; omega)
    have hl_r : Nat.log2 (S.c_conj_right + f k + S.c_mp) ≤
        Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
      calc Nat.log2 (S.c_conj_right + f k + S.c_mp)
          ≤ Nat.log2 (c_proj + k) := log2_mono (by simp only [c_proj, f]; omega)
        _ ≤ Nat.log2 c_proj + Nat.log2 k + 1 := log2_add_le _ _
        _ ≤ Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
            have hcp : Nat.log2 c_proj ≤ Nat.log2 (c_proj + 1) := log2_mono (Nat.le_succ c_proj)
            omega
    have hl_l : Nat.log2 (S.c_conj_left + f k + S.c_mp) ≤
        Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
      calc Nat.log2 (S.c_conj_left + f k + S.c_mp)
          ≤ Nat.log2 (c_proj + k) := log2_mono (by simp only [c_proj, f]; omega)
        _ ≤ Nat.log2 c_proj + Nat.log2 k + 1 := log2_add_le _ _
        _ ≤ Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
            have hcp : Nat.log2 c_proj ≤ Nat.log2 (c_proj + 1) := log2_mono (Nat.le_succ c_proj)
            omega
    have hl_bA : Nat.log2 (u k + G (Nat.log2 (v k))) ≤ cG + (dG + 1) * Nat.log2 k + 1 := by
      have h1 := log2_add_le (u k) (G (Nat.log2 (v k)))
      have h2 := hG_hi (Nat.log2 (v k))
      have h3 : dG * Nat.log2 (v k) ≤ dG * Nat.log2 k := Nat.mul_le_mul_left dG hlv
      have hmul : (dG + 1) * Nat.log2 k = dG * Nat.log2 k + Nat.log2 k := by ring
      omega
    have hl_bB : Nat.log2 (v k + G (Nat.log2 (u k))) ≤ cG + (dG + 1) * Nat.log2 k + 1 := by
      have h1 := log2_add_le (v k) (G (Nat.log2 (u k)))
      have h2 := hG_hi (Nat.log2 (u k))
      have h3 : dG * Nat.log2 (u k) ≤ dG * Nat.log2 k := Nat.mul_le_mul_left dG hlu
      have hmul : (dG + 1) * Nat.log2 k = dG * Nat.log2 k + Nat.log2 k := by ring
      omega
    have hdA : dA * (Nat.log2 (u k) + Nat.log2 (v k)) ≤ 2 * dA * Nat.log2 k := by
      calc dA * (Nat.log2 (u k) + Nat.log2 (v k))
          ≤ dA * (Nat.log2 k + Nat.log2 k) := Nat.mul_le_mul_left dA (by omega)
        _ = 2 * dA * Nat.log2 k := by ring
    have hdB : dB * (Nat.log2 (u k) + Nat.log2 (v k)) ≤ 2 * dB * Nat.log2 k := by
      calc dB * (Nat.log2 (u k) + Nat.log2 (v k))
          ≤ dB * (Nat.log2 k + Nat.log2 k) := Nat.mul_le_mul_left dB (by omega)
        _ = 2 * dB * Nat.log2 k := by ring
    have hexp : d_step * (Nat.log2 k + 1) ^ 1 =
        (2 * dA + 2 * dB + 2 * dG + 6) * Nat.log2 k + (2 * dA + 2 * dB + 2 * dG + 6) := by
      simp only [d_step]; ring
    have hsplit : (2 * dA + 2 * dB + 2 * dG + 6) * Nat.log2 k =
        2 * dA * Nat.log2 k + 2 * dB * Nat.log2 k + 2 * ((dG + 1) * Nat.log2 k) + 4 * Nat.log2 k := by
      ring
    dsimp only [c_step] at *
    omega
  have hres := parametric_bounded_lob_linear' S (e_c := e_c) (e_d := e_d)
    (c_p := c_step) (d_p := d_step) (r_p := 1) (s := 2) (sub := c_proj)
    (k₀ := 2 * (c_proj + 2)) (by decide) hE p f hp_lob
    (fun k _ => by simp only [f]; omega)
    (fun k _ => le_rfl)
    M (le_trans hm₀ (le_max_left m₀ n₀))
  have hholds := I.holds_conj.mp (I.sound hres.1)
  have huM : u M = m₀ := by
    simp only [u, M, le_refl, ↓reduceIte, min_eq_left (le_max_left m₀ n₀)]
  have hvM : v M = n₀ := by
    simp only [v, M, le_refl, ↓reduceIte, min_eq_left (le_max_right m₀ n₀)]
  rw [huM, hvM] at hholds
  exact ⟨(hrepA m₀ n₀).mp hholds.1, (hrepB m₀ n₀).mp hholds.2⟩

/-- **Critch–Dennis–Russell (2022) Theorem 3.7 (`dupoc_self_cooperates`):**
Two `DUPOC(k)` agents (with `O(log₂ k)` internal specifications `Box k (pB k) ⟶ pA k` and
`Box k (pA k) ⟶ pB k`) mutually cooperate `(C, C)` for all `k ≥ k_hat`, with explicit `k_hat`. -/
theorem dupoc_self_cooperates {L : PropLang} (S : BoundedSystem L) (I : SoundInterp S)
    {e_c e_d cA dA cB dB : ℕ}
    (hE : ∀ a, S.E a ≤ e_c * (a + 1) ^ e_d)
    (pA pB : ℕ → L.Sent)
    (hrepA : ∀ k, I.holds (pA k) ↔ dupocAction S pB k = .C)
    (hrepB : ∀ k, I.holds (pB k) ↔ dupocAction S pA k = .C)
    (hspecA : ∀ k, S.ThmAt (cA + dA * Nat.log2 k) (L.imp (S.Box k (pB k)) (pA k)))
    (hspecB : ∀ k, S.ThmAt (cB + dB * Nat.log2 k) (L.imp (S.Box k (pA k)) (pB k))) :
    ∃ k_hat : ℕ, ∀ k, k_hat ≤ k →
      dupocAction S pB k = .C ∧ dupocAction S pA k = .C := by
  let c_proj := max S.c_conj_left S.c_conj_right + S.c_mp
  let c_step :=
    cA + cB +
    2 * S.c_dist + Nat.log2 S.c_conj_right + Nat.log2 S.c_conj_left +
    S.E S.c_conj_right + S.E S.c_conj_left + 2 * S.c_mp +
    2 * S.c_mono + 2 * Nat.log2 (c_proj + 1) +
    4 * S.c_comp + S.c_conj_under + 6
  let d_step := dA + dB + 6
  let p : ℕ → L.Sent := fun k => L.conj (pA k) (pB k)
  let f : ℕ → ℕ := fun k => k - c_proj
  have hp_lob : ∀ k, c_proj ≤ k →
      S.ThmAt (c_step + d_step * (Nat.log2 k + 1) ^ 1) (L.imp (S.Box (f k) (p k)) (p k)) := by
    intro k hk
    have hstep := mutual_lob_step S (f := f k) (hspecA k) (hspecB k)
      (by simp only [c_proj, f]; omega) (by simp only [c_proj, f]; omega)
    refine S.thm_mono ?_ hstep
    have hlf : Nat.log2 (f k) ≤ Nat.log2 k := log2_mono (by simp only [f]; omega)
    have hl_r : Nat.log2 (S.c_conj_right + f k + S.c_mp) ≤
        Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
      calc Nat.log2 (S.c_conj_right + f k + S.c_mp)
          ≤ Nat.log2 (c_proj + k) := log2_mono (by simp only [c_proj, f]; omega)
        _ ≤ Nat.log2 c_proj + Nat.log2 k + 1 := log2_add_le _ _
        _ ≤ Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
            have hcp : Nat.log2 c_proj ≤ Nat.log2 (c_proj + 1) := log2_mono (Nat.le_succ c_proj)
            omega
    have hl_l : Nat.log2 (S.c_conj_left + f k + S.c_mp) ≤
        Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
      calc Nat.log2 (S.c_conj_left + f k + S.c_mp)
          ≤ Nat.log2 (c_proj + k) := log2_mono (by simp only [c_proj, f]; omega)
        _ ≤ Nat.log2 c_proj + Nat.log2 k + 1 := log2_add_le _ _
        _ ≤ Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
            have hcp : Nat.log2 c_proj ≤ Nat.log2 (c_proj + 1) := log2_mono (Nat.le_succ c_proj)
            omega
    have hexp : d_step * (Nat.log2 k + 1) ^ 1 =
        (dA + dB + 6) * Nat.log2 k + (dA + dB + 6) := by simp only [d_step]; ring
    have hsplit : (dA + dB + 6) * Nat.log2 k =
        dA * Nat.log2 k + dB * Nat.log2 k + 6 * Nat.log2 k := by ring
    dsimp only [c_step] at *
    omega
  let deg := max 1 1 * max 1 e_d
  let C_dom := 1 * (S.pbltTargetPolyCoeff e_c e_d c_step d_step 0 1 + c_proj + 1)
  let k₁ := max c_proj (polyLogThreshold C_dom deg)
  let k_hat := S.pbltThreshold e_c e_d c_step d_step 0 1 (max 1 1) k₁
  refine ⟨k_hat, fun k hk => ?_⟩
  have hres := parametric_bounded_lob_linear' S (e_c := e_c) (e_d := e_d)
    (c_p := c_step) (d_p := d_step) (r_p := 1) (s := 1) (sub := c_proj)
    (k₀ := c_proj) le_rfl hE p f hp_lob
    (fun j _ => by simp only [f]; omega)
    (fun j _ => by simp only [f, Nat.div_one]; exact le_rfl)
    k hk
  have hholds := I.holds_conj.mp (I.sound hres.1)
  exact ⟨(hrepA k).mp hholds.1, (hrepB k).mp hholds.2⟩

/-- **Critch–Dennis–Russell (2022) Theorem 3.4 (`cupod_self_defects`):**
Two `CUPOD(k)` ("Cooperate Unless Proof of Defection") agents mutually **defect** `(D, D)` for
all `k ≥ k_hat`, refuting the intuitive no-proof conjecture. -/
theorem cupod_self_defects {L : PropLang} (S : BoundedSystem L) (I : SoundInterp S)
    {e_c e_d cA dA cB dB : ℕ}
    (hE : ∀ a, S.E a ≤ e_c * (a + 1) ^ e_d)
    (pA pB : ℕ → L.Sent)
    (hrepA : ∀ k, I.holds (pA k) ↔ cupodAction S pB k = .D)
    (hrepB : ∀ k, I.holds (pB k) ↔ cupodAction S pA k = .D)
    (hspecA : ∀ k, S.ThmAt (cA + dA * Nat.log2 k) (L.imp (S.Box k (pB k)) (pA k)))
    (hspecB : ∀ k, S.ThmAt (cB + dB * Nat.log2 k) (L.imp (S.Box k (pA k)) (pB k))) :
    ∃ k_hat : ℕ, ∀ k, k_hat ≤ k →
      cupodAction S pB k = .D ∧ cupodAction S pA k = .D := by
  -- Symmetric to `dupoc_self_cooperates`: `CUPOD(k)` defects iff `S.ThmAt k (oppDef k)`.
  let c_proj := max S.c_conj_left S.c_conj_right + S.c_mp
  let c_step :=
    cA + cB +
    2 * S.c_dist + Nat.log2 S.c_conj_right + Nat.log2 S.c_conj_left +
    S.E S.c_conj_right + S.E S.c_conj_left + 2 * S.c_mp +
    2 * S.c_mono + 2 * Nat.log2 (c_proj + 1) +
    4 * S.c_comp + S.c_conj_under + 6
  let d_step := dA + dB + 6
  let p : ℕ → L.Sent := fun k => L.conj (pA k) (pB k)
  let f : ℕ → ℕ := fun k => k - c_proj
  have hp_lob : ∀ k, c_proj ≤ k →
      S.ThmAt (c_step + d_step * (Nat.log2 k + 1) ^ 1) (L.imp (S.Box (f k) (p k)) (p k)) := by
    intro k hk
    have hstep := mutual_lob_step S (f := f k) (hspecA k) (hspecB k)
      (by simp only [c_proj, f]; omega) (by simp only [c_proj, f]; omega)
    refine S.thm_mono ?_ hstep
    have hlf : Nat.log2 (f k) ≤ Nat.log2 k := log2_mono (by simp only [f]; omega)
    have hl_r : Nat.log2 (S.c_conj_right + f k + S.c_mp) ≤
        Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
      calc Nat.log2 (S.c_conj_right + f k + S.c_mp)
          ≤ Nat.log2 (c_proj + k) := log2_mono (by simp only [c_proj, f]; omega)
        _ ≤ Nat.log2 c_proj + Nat.log2 k + 1 := log2_add_le _ _
        _ ≤ Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
            have hcp : Nat.log2 c_proj ≤ Nat.log2 (c_proj + 1) := log2_mono (Nat.le_succ c_proj)
            omega
    have hl_l : Nat.log2 (S.c_conj_left + f k + S.c_mp) ≤
        Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
      calc Nat.log2 (S.c_conj_left + f k + S.c_mp)
          ≤ Nat.log2 (c_proj + k) := log2_mono (by simp only [c_proj, f]; omega)
        _ ≤ Nat.log2 c_proj + Nat.log2 k + 1 := log2_add_le _ _
        _ ≤ Nat.log2 (c_proj + 1) + Nat.log2 k + 1 := by
            have hcp : Nat.log2 c_proj ≤ Nat.log2 (c_proj + 1) := log2_mono (Nat.le_succ c_proj)
            omega
    have hexp : d_step * (Nat.log2 k + 1) ^ 1 =
        (dA + dB + 6) * Nat.log2 k + (dA + dB + 6) := by simp only [d_step]; ring
    have hsplit : (dA + dB + 6) * Nat.log2 k =
        dA * Nat.log2 k + dB * Nat.log2 k + 6 * Nat.log2 k := by ring
    dsimp only [c_step] at *
    omega
  let deg := max 1 1 * max 1 e_d
  let C_dom := 1 * (S.pbltTargetPolyCoeff e_c e_d c_step d_step 0 1 + c_proj + 1)
  let k₁ := max c_proj (polyLogThreshold C_dom deg)
  let k_hat := S.pbltThreshold e_c e_d c_step d_step 0 1 (max 1 1) k₁
  refine ⟨k_hat, fun k hk => ?_⟩
  have hres := parametric_bounded_lob_linear' S (e_c := e_c) (e_d := e_d)
    (c_p := c_step) (d_p := d_step) (r_p := 1) (s := 1) (sub := c_proj)
    (k₀ := c_proj) le_rfl hE p f hp_lob
    (fun j _ => by simp only [f]; omega)
    (fun j _ => by simp only [f, Nat.div_one]; exact le_rfl)
    k hk
  have hholds := I.holds_conj.mp (I.sound hres.1)
  exact ⟨(hrepA k).mp hholds.1, (hrepB k).mp hholds.2⟩

/-! ### 7. Concrete Phase-Transition Witnesses in `concreteDAGSystem` -/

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
Using the concrete Henkin fixed-point family `p k := DAGSent.henkinFix k`,
1. At budget `k = 0`: `DUPOC(0)` vs `DUPOC(0)` returns `(D, D)` and `CUPOD(0)` vs `CUPOD(0)`
   returns `(C, C)`;
2. Above an explicit `k_hat`: `DUPOC(k)` vs `DUPOC(k)` flips to `(C, C)` and `CUPOD(k)` vs
   `CUPOD(k)` flips to `(D, D)`! -/
theorem concreteDAG_dupoc_cupod_phase_transition :
    let p : ℕ → DAGSent := fun k => .henkinFix k
    (dupocAction concreteDAGSystem p 0 = .D ∧ cupodAction concreteDAGSystem p 0 = .C) ∧
    ∃ k_hat : ℕ, ∀ k, k_hat ≤ k →
      dupocAction concreteDAGSystem p k = .C ∧ cupodAction concreteDAGSystem p k = .D := by
  intro p
  have h0 : ¬ concreteDAGSystem.ThmAt 0 (p 0) := concreteDAGSystem_not_thmAt_zero (p 0)
  have hspec : ∀ k, concreteDAGSystem.ThmAt (2 + 1 * Nat.log2 k)
      (dagLang.imp (concreteDAGSystem.Box k (p k)) (p k)) := fun k =>
    dag_single_axiom (just := .axHenkinBwd k) (by simp [dagLineOk, p, concreteDAGSystem, dagLang])
      (by have := size_le_log2_succ k; simp only [DAGJust.cost]; omega)
  have hE : ∀ a, concreteDAGSystem.E a ≤ 2 * (a + 1) ^ 1 := fun a => by
    simp only [concreteDAGSystem, pow_one]; omega
  have hrepD : ∀ k, (dagSoundInterp (fun _ => True)).holds (p k) ↔
      dupocAction concreteDAGSystem p k = .C := by
    intro k
    by_cases h : dagThmAt k (.henkinFix k) <;>
      simp [dagSoundInterp, dagEval, p, dupocAction, concreteDAGSystem, h]
  have hrepC : ∀ k, (dagSoundInterp (fun _ => True)).holds (p k) ↔
      cupodAction concreteDAGSystem p k = .D := by
    intro k
    by_cases h : dagThmAt k (.henkinFix k) <;>
      simp [dagSoundInterp, dagEval, p, cupodAction, concreteDAGSystem, h]
  obtain ⟨kD, hkD⟩ := dupoc_self_cooperates concreteDAGSystem (dagSoundInterp (fun _ => True))
    hE p p hrepD hrepD hspec hspec
  obtain ⟨kC, hkC⟩ := cupod_self_defects concreteDAGSystem (dagSoundInterp (fun _ => True))
    hE p p hrepC hrepC hspec hspec
  refine ⟨⟨by simp [dupocAction, h0], by simp [cupodAction, h0]⟩,
    max kD kC, fun k hk => ⟨(hkD k ((le_max_left _ _).trans hk)).1,
      (hkC k ((le_max_right _ _).trans hk)).1⟩⟩

end SOA.Logic.BoundedLob
