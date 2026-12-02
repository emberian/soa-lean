import SOA.Quantum.Instrument
import SOA.Bell.HiddenVariable

set_option autoImplicit false

/-!
# Extended Wigner's Friend: Local Friendliness and Noncontextual Friendliness No-Go Theorems

Formalisation of the Extended Wigner's Friend Scenario (EWFS), the **Local Friendliness (LF)**
hierarchy and quantum no-go theorem (Bong et al. 2020; Walleghem & Catani 2026, Theorems 1 & 3),
and the single-friend **Noncontextual Friendliness (NF)** no-go theorem (Walleghem & Catani 2026,
Theorem 2), built on `SOA.Quantum.Instrument`, `SOA.Bell.Fine`, and `SOA.Bell.HiddenVariable`.

## Main definitions and results

* `LFModel x₀ y₀ p` and `LocalFriendliness x₀ y₀ p`: the conjunction of **Absoluteness of Observed
  Events (AOE)** (joint distributions `P(a, b, c, d | x, y)` reproducing empirical `p(a, b | x, y)`
  with `a = c` when `x = x₀` and `b = d` when `y = y₀`) and **Local Agency** (Alice's triple
  `(a, c, d)` is independent of `y`, and Bob's triple `(b, c, d)` is independent of `x`).
* **Hierarchy theorems**:
  * `isBellLocal_implies_localFriendliness` and `isLocal_implies_localFriendliness22`: every
    Bell-local hidden-variable model (`IsBellLocal` / `SOA.Bell.IsLocal`) satisfies Local
    Friendliness.
  * `LFModel.subtable_isGlobalJoint` and `localFriendliness_subtable_chsh_le_two`: for any external
    settings `(x₁, y₁)`, `J(a₀, a₁, b₀, b₁) := P(a₁, b₁, a₀, b₀ | x₁, y₁)` is a Fine global joint
    distribution (`SOA.Bell.IsGlobalJoint`) for the `(2, 2)` subtable `{x₀, x₁} × {y₀, y₁}`, forcing
    all eight CHSH bounds `≤ 2` (`localFriendliness22_iff_isLocal` in `(2, 2)`).
  * **`strict_hierarchy_localFriendliness`** (Bong et al. 2020; Haddara & Cavalcanti 2025): in the
    `(3, 3)` scenario (`Fin 3 × Fin 3`), there exists a quantum-realisable correlation satisfying
    `LocalFriendliness` while violating `IsBellLocal` (`∃ p, LocalFriendliness 0 0 p ∧ ¬ IsBellLocal p`),
    and even in `(2, 2)` an `LFModel` need not factorise `(a, b)` given `(c, d)`
    (`exists_lfModel22_not_factorisable`).
* **Explicit 4-qubit unitary Wigner's-friend violation (`quantum_violates_localFriendliness`)**:
  internal friends Charlie and Debbie measure entangled spins `(R, S)` into memories `(C, D)` via
  unitary `CNOT` (`|s, 0⟩ ↦ |s, s⟩`); superobservers Alice and Bob either read `(C, D)` (`x = 0`,
  `y = 0`) or reverse `CNOTᴴ` (`x = 1`, `y = 1`) and measure in the `X` basis, achieving
  `chsh = 2√2 > 2` and refuting `LocalFriendliness22`.
* **Single-friend Noncontextual Friendliness no-go theorem (`quantum_violates_noncontextualFriendliness`,
  Walleghem & Catani 2026, Theorem 2)**: with a *single* internal observer Charlie on `S ⊗ C`
  (`ℂ² ⊗ ℂ²`), `AOE + NoncontextualAgency` glues via Fine's Proposition (1) (`SOA.Bell.glue`) into a
  global joint distribution obeying `|chsh| ≤ 2` (`noncontextualFriendliness_chsh_le_two`), whereas
  an explicit 2-qubit unitary `CNOT` prepare-and-measure protocol satisfies exact operational
  equivalence (`nfQuantumProb_operational_equiv`) yet achieves `chsh = 2√2`, refuting
  `NoncontextualFriendliness`.

## References

* K.-W. Bong, A. Utreras-Alarcón, F. Ghafari, Y.-C. Liang, N. Tischler, E. G. Cavalcanti,
  G. J. Pryde, H. M. Wiseman, *A strong no-go theorem on the Wigner's friend paradox*, Nat. Phys.
  16 (2020) 1199–1205.
* L. Walleghem, L. Catani, *An extended Wigner's friend no-go theorem inspired by generalized
  contextuality*, arXiv:2502.02461v2 (2026), Theorems 1, 2, 3 and Appendices A & B.
* M. Haddara, E. G. Cavalcanti, *Local friendliness polytopes in multipartite scenarios*, Phys.
  Rev. A 111 (2025) 012206.
-/

namespace SOA.Quantum

open Matrix MeasureTheory Finset
open scoped ComplexOrder MatrixOrder Kronecker

/-! ### Extended Wigner's Friend Scenario and Local Friendliness -/

/-- Empirical correlation table `p x y a b = ℘(a, b | x, y)` for superobserver settings `X, Y` and
binary outcomes `Bool`. For `X = Y = Bool`, this is `SOA.Bell.Table`. -/
abbrev EWFSTable (X Y : Type*) := X → Y → Bool → Bool → ℝ

/-- A Local Friendliness ontological/AOE witness for an empirical table `p : EWFSTable X Y` with
friend-query settings `x₀ : X` (Alice asks Charlie) and `y₀ : Y` (Bob asks Debbie). -/
structure LFModel {X Y : Type*} (x₀ : X) (y₀ : Y) (p : EWFSTable X Y) where
  /-- Theoretical 4-outcome joint distribution `P x y a b c d = p(a, b, c, d | x, y)` posited by
  Absoluteness of Observed Events (AOE). -/
  P : X → Y → Bool → Bool → Bool → Bool → ℝ
  nonneg : ∀ x y a b c d, 0 ≤ P x y a b c d
  sum_one : ∀ x y, ∑ a, ∑ b, ∑ c, ∑ d, P x y a b c d = 1
  /-- Empirical marginal `℘(a, b | x, y) = ∑_{c, d} P(a, b, c, d | x, y)`. -/
  marg_ab : ∀ x y a b, ∑ c, ∑ d, P x y a b c d = p x y a b
  /-- AOE tracking on Alice's wing: when `x = x₀`, Alice's outcome equals Charlie's (`a = c`). -/
  track_left : ∀ y a b c d, a ≠ c → P x₀ y a b c d = 0
  /-- AOE tracking on Bob's wing: when `y = y₀`, Bob's outcome equals Debbie's (`b = d`). -/
  track_right : ∀ x a b c d, b ≠ d → P x y₀ a b c d = 0
  /-- Local Agency for Bob's setting `y`: `(a, c, d)` lies outside the future light cone of `y`,
  so `p(a, c, d | x, y) = p(a, c, d | x, y')` (encoding both `p(c, d | x, y) = p(c, d | x)` and
  `p(a | c, d, x, y) = p(a | c, d, x)`). -/
  agency_alice : ∀ x y y' a c d, ∑ b, P x y a b c d = ∑ b, P x y' a b c d
  /-- Local Agency for Alice's setting `x`: `(b, c, d)` lies outside the future light cone of `x`,
  so `p(b, c, d | x, y) = p(b, c, d | x', y)` (encoding both `p(c, d | x, y) = p(c, d | y)` and
  `p(b | c, d, x, y) = p(b | c, d, y)`). -/
  agency_bob : ∀ x x' y b c d, ∑ a, P x y a b c d = ∑ a, P x' y a b c d

/-- **Local Friendliness (`LocalFriendliness x₀ y₀ p`)**: the empirical behaviour `p` admits a
model satisfying Absoluteness of Observed Events and Local Agency. -/
def LocalFriendliness {X Y : Type*} (x₀ : X) (y₀ : Y) (p : EWFSTable X Y) : Prop :=
  Nonempty (LFModel x₀ y₀ p)

/-- Local Friendliness in the canonical `(2, 2)` scenario (`false` = ask friend, `true` = undo and
measure). -/
abbrev LocalFriendliness22 (p : SOA.Bell.Table) : Prop :=
  LocalFriendliness false false p

namespace LFModel

variable {X Y : Type*} {x₀ : X} {y₀ : Y} {p : EWFSTable X Y} (M : LFModel x₀ y₀ p)

/-- **Setting independence of the friends' joint distribution**:
`p(c, d | x, y) = p(c, d | x', y')` for all settings `x, x' : X` and `y, y' : Y`. -/
theorem marg_cd_indep (x x' : X) (y y' : Y) (c d : Bool) :
    (∑ a, ∑ b, M.P x y a b c d) = ∑ a, ∑ b, M.P x' y' a b c d := by
  calc ∑ a, ∑ b, M.P x y a b c d
      = ∑ a, ∑ b, M.P x y' a b c d := Finset.sum_congr rfl fun a _ => M.agency_alice x y y' a c d
    _ = ∑ b, ∑ a, M.P x y' a b c d := Finset.sum_comm
    _ = ∑ b, ∑ a, M.P x' y' a b c d := Finset.sum_congr rfl fun b _ => M.agency_bob x x' y' b c d
    _ = ∑ a, ∑ b, M.P x' y' a b c d := Finset.sum_comm

/-- Conditional probability form of Alice-side Local Agency: `P(a | c, d, x, y) = P(a | c, d, x, y')`. -/
theorem cond_alice_indep (x : X) (y y' : Y) (a c d : Bool) :
    (∑ b, M.P x y a b c d) / (∑ a', ∑ b, M.P x y a' b c d) =
      (∑ b, M.P x y' a b c d) / (∑ a', ∑ b, M.P x y' a' b c d) := by
  rw [M.agency_alice x y y' a c d, M.marg_cd_indep x x y y' c d]

/-- Conditional probability form of Bob-side Local Agency: `P(b | c, d, x, y) = P(b | c, d, x', y)`. -/
theorem cond_bob_indep (x x' : X) (y : Y) (b c d : Bool) :
    (∑ a, M.P x y a b c d) / (∑ a, ∑ b', M.P x y a b' c d) =
      (∑ a, M.P x' y a b c d) / (∑ a, ∑ b', M.P x' y a b' c d) := by
  rw [M.agency_bob x x' y b c d, M.marg_cd_indep x x' y y c d]

/-- Restricting an `EWFSTable X Y` to a pair of Alice settings `(x₀, x₁)` and Bob settings
`(y₀, y₁)` gives a `(2, 2)` `SOA.Bell.Table`. -/
def subtable (p : EWFSTable X Y) (x₀ x₁ : X) (y₀ y₁ : Y) : SOA.Bell.Table :=
  fun bx by_ a b => p (cond bx x₁ x₀) (cond by_ y₁ y₀) a b

theorem subtable_isBehaviour (M : LFModel x₀ y₀ p) (x₁ : X) (y₁ : Y) :
    SOA.Bell.IsBehaviour (subtable p x₀ x₁ y₀ y₁) := by
  refine ⟨fun bx by_ a b => ?_, fun bx by_ => ?_⟩
  · rw [subtable, ← M.marg_ab]
    exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => M.nonneg _ _ _ _ _ _
  · simp only [subtable, ← M.marg_ab, M.sum_one]

/-- **Walleghem & Catani (2026), Appendix A, eqs. (A2)–(A5)**: for any superobserver settings
`(x₁, y₁)`, `J(a₀, a₁, b₀, b₁) := P(a₁, b₁, a₀, b₀ | x₁, y₁)` is a Fine global joint distribution
(`SOA.Bell.IsGlobalJoint`) for `subtable p x₀ x₁ y₀ y₁`. -/
theorem subtable_isGlobalJoint (M : LFModel x₀ y₀ p) (x₁ : X) (y₁ : Y) :
    SOA.Bell.IsGlobalJoint (subtable p x₀ x₁ y₀ y₁) (fun a₀ a₁ b₀ b₁ => M.P x₁ y₁ a₁ b₁ a₀ b₀) := by
  refine ⟨fun a₀ a₁ b₀ b₁ => M.nonneg x₁ y₁ a₁ b₁ a₀ b₀, ?_⟩
  funext bx by_ a b
  cases bx <;> cases by_
  · -- (false, false): (x₀, y₀), eq. (A2)
    rw [SOA.Bell.jointMarg_ff, subtable, Bool.cond_false, Bool.cond_false, ← M.marg_ab x₀ y₀ a b]
    calc ∑ c, ∑ d, M.P x₀ y₀ a b c d
        = M.P x₀ y₀ a b a b := by
          rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
          · intro d _ hdb; exact M.track_right x₀ a b a d (Ne.symm hdb)
          · intro hb; exact absurd (Finset.mem_univ b) hb
          · intro c _ hca
            exact Finset.sum_eq_zero fun d _ => M.track_left y₀ a b c d (Ne.symm hca)
          · intro ha; exact absurd (Finset.mem_univ a) ha
      _ = ∑ a₁, ∑ b₁, M.P x₀ y₀ a₁ b₁ a b := by
          symm
          rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
          · intro b₁ _ hb₁; exact M.track_right x₀ a b₁ a b hb₁
          · intro hb; exact absurd (Finset.mem_univ b) hb
          · intro a₁ _ ha₁
            exact Finset.sum_eq_zero fun b₁ _ => M.track_left y₀ a₁ b₁ a b ha₁
          · intro ha; exact absurd (Finset.mem_univ a) ha
      _ = ∑ a₁, ∑ b₁, M.P x₁ y₁ a₁ b₁ a b := M.marg_cd_indep x₀ x₁ y₀ y₁ a b
  · -- (false, true): (x₀, y₁), eq. (A3)
    rw [SOA.Bell.jointMarg_ft, subtable, Bool.cond_false, Bool.cond_true, ← M.marg_ab x₀ y₁ a b]
    calc ∑ c, ∑ d, M.P x₀ y₁ a b c d
        = ∑ d, ∑ c, M.P x₀ y₁ a b c d := Finset.sum_comm
      _ = ∑ d, M.P x₀ y₁ a b a d := Finset.sum_congr rfl fun d _ => by
          rw [Finset.sum_eq_single a]
          · intro c _ hca; exact M.track_left y₁ a b c d (Ne.symm hca)
          · intro ha; exact absurd (Finset.mem_univ a) ha
      _ = ∑ d, ∑ a₁, M.P x₀ y₁ a₁ b a d := Finset.sum_congr rfl fun d _ => by
          symm
          rw [Finset.sum_eq_single a]
          · intro a₁ _ ha₁; exact M.track_left y₁ a₁ b a d ha₁
          · intro ha; exact absurd (Finset.mem_univ a) ha
      _ = ∑ d, ∑ a₁, M.P x₁ y₁ a₁ b a d :=
          Finset.sum_congr rfl fun d _ => M.agency_bob x₀ x₁ y₁ b a d
      _ = ∑ a₁, ∑ b₀, M.P x₁ y₁ a₁ b a b₀ := Finset.sum_comm
  · -- (true, false): (x₁, y₀), eq. (A4)
    rw [SOA.Bell.jointMarg_tf, subtable, Bool.cond_true, Bool.cond_false, ← M.marg_ab x₁ y₀ a b]
    calc ∑ c, ∑ d, M.P x₁ y₀ a b c d
        = ∑ c, M.P x₁ y₀ a b c b := Finset.sum_congr rfl fun c _ => by
          rw [Finset.sum_eq_single b]
          · intro d _ hdb; exact M.track_right x₁ a b c d (Ne.symm hdb)
          · intro hb; exact absurd (Finset.mem_univ b) hb
      _ = ∑ c, ∑ b₁, M.P x₁ y₀ a b₁ c b := Finset.sum_congr rfl fun c _ => by
          symm
          rw [Finset.sum_eq_single b]
          · intro b₁ _ hb₁; exact M.track_right x₁ a b₁ c b hb₁
          · intro hb; exact absurd (Finset.mem_univ b) hb
      _ = ∑ c, ∑ b₁, M.P x₁ y₁ a b₁ c b :=
          Finset.sum_congr rfl fun c _ => M.agency_alice x₁ y₀ y₁ a c b
  · -- (true, true): (x₁, y₁), eq. (A5)
    rw [SOA.Bell.jointMarg_tt, subtable, Bool.cond_true, Bool.cond_true, ← M.marg_ab x₁ y₁ a b]

end LFModel

/-- **Local Friendliness CHSH facet bound**: in any Extended Wigner's Friend scenario, every `(2, 2)`
subtable pairing `(x₀, y₀)` with external settings `(x₁, y₁)` satisfies all eight CHSH inequalities
`|chsh| ≤ 2`. -/
theorem localFriendliness_subtable_chsh_le_two {X Y : Type*} {x₀ : X} {y₀ : Y}
    {p : EWFSTable X Y} (hLF : LocalFriendliness x₀ y₀ p) (x₁ : X) (y₁ : Y) (u v : Bool) :
    |SOA.Bell.chsh (LFModel.subtable p x₀ x₁ y₀ y₁) u v| ≤ 2 := by
  obtain ⟨M⟩ := hLF
  have hb := M.subtable_isBehaviour x₁ y₁
  have hJ := M.subtable_isGlobalJoint x₁ y₁
  have hns : SOA.Bell.NoSignalling (LFModel.subtable p x₀ x₁ y₀ y₁) :=
    hJ.2 ▸ SOA.Bell.noSignalling_jointMarg _
  exact (SOA.Bell.exists_isGlobalJoint_iff_chsh hb hns).1 ⟨_, hJ⟩ u v

/-- In the `(2, 2)` scenario, `LocalFriendliness22 p` implies all eight CHSH bounds `|chsh p u v| ≤ 2`. -/
theorem localFriendliness22_chsh_le_two {p : SOA.Bell.Table} (hLF : LocalFriendliness22 p)
    (u v : Bool) : |SOA.Bell.chsh p u v| ≤ 2 := by
  have hsub : LFModel.subtable p false true false true = p := by
    funext x y a b; cases x <;> cases y <;> rfl
  simpa [hsub] using localFriendliness_subtable_chsh_le_two hLF true true u v

/-! ### Bell Locality vs Local Friendliness: Strict Hierarchy -/

/-- Multi-setting Bell-local (factorisable, measurement-independent) hidden-variable behaviour on
arbitrary setting alphabets `X, Y`. -/
def IsBellLocal {X Y : Type*} (p : EWFSTable X Y) : Prop :=
  ∃ (Λ : Type) (_ : MeasurableSpace Λ) (μ : Measure Λ)
    (ρ : Λ → ℝ) (A : X → Λ → Bool → ℝ) (B : Y → Λ → Bool → ℝ),
    (∀ l, 0 ≤ ρ l) ∧ Integrable ρ μ ∧ (∫ l, ρ l ∂μ = 1) ∧
    (∀ x l a, 0 ≤ A x l a) ∧ (∀ x l, ∑ a, A x l a = 1) ∧
    (∀ x a, Measurable fun l => A x l a) ∧
    (∀ y l b, 0 ≤ B y l b) ∧ (∀ y l, ∑ b, B y l b = 1) ∧
    (∀ y b, Measurable fun l => B y l b) ∧
    ∀ x y a b, p x y a b = ∫ l, ρ l * (A x l a * B y l b) ∂μ

/-- **Bell Locality implies Local Friendliness (`IsBellLocal p → LocalFriendliness x₀ y₀ p`)** for
every setting pair `(X, Y)` and every choice of friend settings `(x₀, y₀)`. -/
theorem isBellLocal_implies_localFriendliness {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (x₀ : X) (y₀ : Y) {p : EWFSTable X Y} (hL : IsBellLocal p) :
    LocalFriendliness x₀ y₀ p := by
  obtain ⟨Λ, _, μ, ρ, A, B, hρ0, hρi, hρ1, hA0, hA1, hAm, hB0, hB1, hBm, hp⟩ := hL
  let rA : X → Λ → Bool → Bool → ℝ := fun x l a c =>
    if x = x₀ then (if a = c then A x₀ l c else 0) else A x₀ l c * A x l a
  let rB : Y → Λ → Bool → Bool → ℝ := fun y l b d =>
    if y = y₀ then (if b = d then B y₀ l d else 0) else B y₀ l d * B y l b
  have hrA0 : ∀ x l a c, 0 ≤ rA x l a c := fun x l a c => by
    dsimp only [rA]; split_ifs <;> positivity [hA0 x₀ l c, hA0 x l a]
  have hrB0 : ∀ y l b d, 0 ≤ rB y l b d := fun y l b d => by
    dsimp only [rB]; split_ifs <;> positivity [hB0 y₀ l d, hB0 y l b]
  have hrA_le : ∀ x l a c, rA x l a c ≤ 1 := fun x l a c => by
    have hle : ∀ x' a', A x' l a' ≤ 1 := fun x' a' => by
      rw [← hA1 x' l]
      exact Finset.single_le_sum (fun b' _ => hA0 x' l b') (Finset.mem_univ a')
    dsimp only [rA]
    split_ifs
    · exact hle x₀ c
    · linarith
    · nlinarith [hle x₀ c, hA0 x l a, hle x a]
  have hrB_le : ∀ y l b d, rB y l b d ≤ 1 := fun y l b d => by
    have hle : ∀ y' b', B y' l b' ≤ 1 := fun y' b' => by
      rw [← hB1 y' l]
      exact Finset.single_le_sum (fun a' _ => hB0 y' l a') (Finset.mem_univ b')
    dsimp only [rB]
    split_ifs
    · exact hle y₀ d
    · linarith
    · nlinarith [hle y₀ d, hB0 y l b, hle y b]
  have hrA_meas : ∀ x a c, Measurable fun l => rA x l a c := fun x a c => by
    dsimp only [rA]
    split_ifs
    · exact hAm x₀ c
    · exact measurable_const
    · exact (hAm x₀ c).mul (hAm x a)
  have hrB_meas : ∀ y b d, Measurable fun l => rB y l b d := fun y b d => by
    dsimp only [rB]
    split_ifs
    · exact hBm y₀ d
    · exact measurable_const
    · exact (hBm y₀ d).mul (hBm y b)
  have hint : ∀ x y a b c d, Integrable (fun l => ρ l * (rA x l a c * rB y l b d)) μ :=
    fun x y a b c d => hρi.mul_bdd (c := 1)
      ((hrA_meas x a c).mul (hrB_meas y b d)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun l => by
        rw [Real.norm_eq_abs, abs_le]
        have h0 : 0 ≤ rA x l a c * rB y l b d := mul_nonneg (hrA0 x l a c) (hrB0 y l b d)
        exact ⟨by linarith, by nlinarith [hrA_le x l a c, hrB0 y l b d, hrB_le y l b d]⟩)
  have hsum_c : ∀ x l a, ∑ c, rA x l a c = A x l a := fun x l a => by
    dsimp only [rA]
    split_ifs with hx
    · subst hx
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [Ne.symm hca]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · rw [← Finset.sum_mul, hA1 x₀ l, one_mul]
  have hsum_d : ∀ y l b, ∑ d, rB y l b d = B y l b := fun y l b => by
    dsimp only [rB]
    split_ifs with hy
    · subst hy
      rw [Finset.sum_eq_single b]
      · simp
      · intro d _ hdb; simp [Ne.symm hdb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · rw [← Finset.sum_mul, hB1 y₀ l, one_mul]
  have hsum_a : ∀ x l c, ∑ a, rA x l a c = A x₀ l c := fun x l c => by
    dsimp only [rA]
    split_ifs with hx
    · rw [Finset.sum_eq_single c]
      · simp
      · intro a _ hac; simp [hac]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · rw [← Finset.mul_sum, hA1 x l, mul_one]
  have hsum_b : ∀ y l d, ∑ b, rB y l b d = B y₀ l d := fun y l d => by
    dsimp only [rB]
    split_ifs with hy
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hbd; simp [hbd]
      · intro hd; exact absurd (Finset.mem_univ d) hd
    · rw [← Finset.mul_sum, hB1 y l, mul_one]
  refine ⟨{
    P := fun x y a b c d => ∫ l, ρ l * (rA x l a c * rB y l b d) ∂μ
    nonneg := fun x y a b c d => integral_nonneg fun l =>
      mul_nonneg (hρ0 l) (mul_nonneg (hrA0 x l a c) (hrB0 y l b d))
    sum_one := fun x y => by
      have h1 : ∀ a b, ∑ c, ∑ d, ∫ l, ρ l * (rA x l a c * rB y l b d) ∂μ =
          ∫ l, ρ l * (A x l a * B y l b) ∂μ := fun a b => by
        rw [← SOA.Bell.integral_sum_sum (hint x y a b)]
        congr 1; funext l
        simp only [← Finset.mul_sum, ← Finset.sum_mul, hsum_c, hsum_d]
      simp_rw [h1]
      have hAB : ∀ a b, Integrable (fun l => ρ l * (A x l a * B y l b)) μ := fun a b => by
        have heq : (fun l => ρ l * (A x l a * B y l b)) =
            fun l => ∑ c, ∑ d, ρ l * (rA x l a c * rB y l b d) := by
          funext l; simp only [← Finset.mul_sum, ← Finset.sum_mul, hsum_c, hsum_d]
        rw [heq]
        exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hint x y a b c d
      rw [← SOA.Bell.integral_sum_sum hAB, ← hρ1]
      congr 1; funext l
      simp only [← Finset.mul_sum, hA1 x l, hB1 y l, mul_one]
    marg_ab := fun x y a b => by
      rw [← SOA.Bell.integral_sum_sum (hint x y a b), hp x y a b]
      congr 1; funext l
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hsum_c, hsum_d]
    track_left := fun y a b c d hac => by
      have : (fun l => ρ l * (rA x₀ l a c * rB y l b d)) = 0 := by
        funext l; simp [rA, hac]
      simp [this]
    track_right := fun x a b c d hbd => by
      have : (fun l => ρ l * (rA x l a c * rB y₀ l b d)) = 0 := by
        funext l; simp [rB, hbd]
      simp [this]
    agency_alice := fun x y y' a c d => by
      rw [← integral_finsetSum _ fun b _ => hint x y a b c d,
        ← integral_finsetSum _ fun b _ => hint x y' a b c d]
      congr 1; funext l
      simp only [← Finset.mul_sum, hsum_b]
    agency_bob := fun x x' y b c d => by
      rw [← integral_finsetSum _ fun a _ => hint x y a b c d,
        ← integral_finsetSum _ fun a _ => hint x' y a b c d]
      congr 1; funext l
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hsum_a]
  }⟩

/-- **`SOA.Bell.IsLocal p` implies `LocalFriendliness22 p`** (and in `(2, 2)` they are equivalent!). -/
theorem isLocal_implies_localFriendliness22 {p : SOA.Bell.Table} (hL : SOA.Bell.IsLocal p) :
    LocalFriendliness22 p := by
  obtain ⟨Λ, _, μ, M, ⟨A, B, hA0, hA1, hB0, hB1, hAB⟩, hmi, rfl⟩ := hL
  refine isBellLocal_implies_localFriendliness false false
    ⟨Λ, inferInstance, μ, M.dens false false, A, B,
      M.dens_nonneg false false, M.dens_integrable false false, M.dens_total false false,
      hA0, hA1, fun x a => ?_,
      hB0, hB1, fun y b => ?_, fun x y a b => ?_⟩
  · -- Note: Measurable fun l => A x l a: sum over b of M.resp x false l a b is A x l a!
    have heq : (fun l => A x l a) = fun l => ∑ b, M.resp x false l a b := by
      funext l; simp only [hAB, ← Finset.mul_sum, hB1 false l, mul_one]
    rw [heq]
    exact Finset.measurable_sum _ fun b _ => M.resp_measurable x false a b
  · have heq : (fun l => B y l b) = fun l => ∑ a, M.resp false y l a b := by
      funext l; simp only [hAB, ← Finset.sum_mul, hA1 false l, one_mul]
    rw [heq]
    exact Finset.measurable_sum _ fun a _ => M.resp_measurable false y a b
  · simp only [SOA.Bell.HVModel.prob, hAB]
    refine integral_congr_ae ?_
    filter_upwards [hmi x y false false] with l hl
    rw [hl]

/-- **Exact `(2, 2)` equivalence (`LocalFriendliness22 p ↔ SOA.Bell.IsLocal p`)**: with only two
settings per wing, `J(a₀, a₁, b₀, b₁) = P(a₁, b₁, a₀, b₀ | 1, 1)` is a global joint distribution,
so the `(2, 2)` LF polytope coincides with the CHSH polytope (Walleghem & Catani 2026, App. B,
p. 11). -/
theorem localFriendliness22_iff_isLocal {p : SOA.Bell.Table} :
    LocalFriendliness22 p ↔ SOA.Bell.IsLocal p := by
  refine ⟨fun ⟨M⟩ => ?_, isLocal_implies_localFriendliness22⟩
  have hsub : LFModel.subtable p false true false true = p := by
    funext x y a b; cases x <;> cases y <;> rfl
  have hb : SOA.Bell.IsBehaviour p := hsub ▸ M.subtable_isBehaviour true true
  have hJg := M.subtable_isGlobalJoint true true
  rw [hsub] at hJg
  obtain ⟨hJ0, hJp⟩ := hJg
  have hJ1 : ∑ a₀, ∑ a₁, ∑ b₀, ∑ b₁, M.P true true a₁ b₁ a₀ b₀ = 1 := by
    have ht := hb.2 false false
    simp_rw [hJp, SOA.Bell.jointMarg_ff] at ht
    simp only [Fintype.sum_bool] at ht ⊢
    linarith
  exact ⟨SOA.Bell.Pattern, inferInstance, Measure.count, SOA.Bell.HVModel.ofJoint _ hJ0 hJ1,
    SOA.Bell.HVModel.ofJoint_factorisable hJ0 hJ1,
    SOA.Bell.HVModel.ofJoint_measIndependent hJ0 hJ1,
    (SOA.Bell.HVModel.ofJoint_prob hJ0 hJ1).trans hJp.symm⟩

/-- Restricting a multi-setting `IsBellLocal` behaviour to any `(2, 2)` subtable produces a
`SOA.Bell.IsLocal` behaviour (hence obeying `|chsh| ≤ 2`). -/
theorem isBellLocal_subtable_chsh_le_two {X Y : Type*} {p : EWFSTable X Y} (hL : IsBellLocal p)
    (x₀ x₁ : X) (y₀ y₁ : Y) (u v : Bool) :
    |SOA.Bell.chsh (LFModel.subtable p x₀ x₁ y₀ y₁) u v| ≤ 2 := by
  obtain ⟨Λ, _, μ, ρ, A, B, hρ0, hρi, hρ1, hA0, hA1, hAm, hB0, hB1, hBm, hp⟩ := hL
  let M : SOA.Bell.HVModel Λ μ := {
    dens := fun _ _ => ρ
    dens_nonneg := fun _ _ => hρ0
    dens_integrable := fun _ _ => hρi
    dens_total := fun _ _ => hρ1
    resp := fun bx by_ l a b => A (cond bx x₁ x₀) l a * B (cond by_ y₁ y₀) l b
    resp_nonneg := fun bx by_ l a b => mul_nonneg (hA0 _ l a) (hB0 _ l b)
    resp_total := fun bx by_ l => by simp only [← Finset.mul_sum, hA1, hB1, mul_one]
    resp_measurable := fun bx by_ a b => (hAm _ a).mul (hBm _ b)
  }
  have hf : M.Factorisable :=
    ⟨fun bx l a => A (cond bx x₁ x₀) l a, fun by_ l b => B (cond by_ y₁ y₀) l b,
      fun _ l a => hA0 _ l a, fun _ l => hA1 _ l, fun _ l b => hB0 _ l b, fun _ l => hB1 _ l,
      fun _ _ _ _ _ => rfl⟩
  have hmi : M.MeasIndependent := fun _ _ _ _ => Filter.EventuallyEq.rfl
  have hprob : M.prob = LFModel.subtable p x₀ x₁ y₀ y₁ := by
    funext bx by_ a b
    exact (hp (cond bx x₁ x₀) (cond by_ y₁ y₀) a b).symm
  simpa [hprob] using M.abs_chsh_le_two hf hmi u v

/-! #### Real-observable lifting helpers for qubit POVMs -/

section RealObservableLift

lemma map_ofReal_kronecker {m n : Type*} (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    A.map Complex.ofRealHom ⊗ₖ B.map Complex.ofRealHom =
      (A ⊗ₖ B).map Complex.ofRealHom := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

lemma map_ofReal_one (n : Type*) [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofRealHom = (1 : Matrix n n ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma map_ofReal_conjTranspose {m n : Type*} (A : Matrix m n ℝ) :
    (A.map Complex.ofRealHom)ᴴ = Aᵀ.map Complex.ofRealHom := by
  ext i j
  simp [conjTranspose_apply, transpose_apply]

lemma trace_re_map_ofReal {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    (A.map Complex.ofRealHom).trace.re = A.trace := by
  simp [Matrix.trace, ← Complex.ofReal_sum]

lemma pureState_mat_ofReal {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ)
    (hv : ∑ i, Complex.normSq (v i : ℂ) = 1) :
    (DensityOp.pureState (fun i => (v i : ℂ)) hv).mat =
      (vecMulVec v v).map Complex.ofRealHom := by
  ext i j
  unfold DensityOp.pureState
  simp [vecMulVec_apply]

/-- Lift any real self-adjoint involution `X : Matrix n n ℝ` (`star X = X`, `X * X = 1`) to a
complex projective binary `POVM n Bool` via spectral projections `P_±(X) = (1 ± X)/2`. -/
noncomputable def povmOfRealInvolution {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (hsa : star X = X) (hsq : X * X = 1) : POVM n Bool where
  effect b := (SOA.Bell.specProj (SOA.Bell.sgn b) X).map Complex.ofRealHom
  posSemidef b := by
    let P := SOA.Bell.specProj (SOA.Bell.sgn b) X
    have hPs : star P = P := SOA.Bell.star_specProj hsa (SOA.Bell.sgn b)
    have hEh : (P.map Complex.ofRealHom)ᴴ = P.map Complex.ofRealHom := by
      ext i j
      have hij := congrFun (congrFun hPs i) j
      simp only [Matrix.star_apply, star_trivial] at hij
      simp [conjTranspose_apply, hij]
    have hEi : P.map Complex.ofRealHom * P.map Complex.ofRealHom = P.map Complex.ofRealHom := by
      rw [← Matrix.map_mul, SOA.Bell.specProj_mul_self hsq b]
    have hpos := posSemidef_conjTranspose_mul_self (P.map Complex.ofRealHom)
    rwa [hEh, hEi] at hpos
  sum_eq_one := by
    rw [← map_ofReal_one n]
    have hsum := SOA.Bell.sum_specProj X
    ext i j
    have hij := congrFun (congrFun hsum i) j
    simp only [Fintype.sum_bool, Matrix.add_apply] at hij
    simp only [Fintype.sum_bool, Matrix.add_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      ← Complex.ofReal_add]
    exact congrArg Complex.ofReal hij

lemma povmObs_povmOfRealInvolution {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (hsa : star X = X) (hsq : X * X = 1) :
    povmObs (povmOfRealInvolution X hsa hsq) = X.map Complex.ofRealHom := by
  have hobs := SOA.Bell.sum_sgn_smul_specProj X
  ext i j
  have hij := congrFun (congrFun hobs i) j
  simp only [Fintype.sum_bool, SOA.Bell.sgn_true, SOA.Bell.sgn_false, one_smul, neg_one_smul,
    Matrix.add_apply, Matrix.neg_apply] at hij
  simp only [povmObs, povmOfRealInvolution, SOA.Bell.sgn_true, SOA.Bell.sgn_false,
    Matrix.sub_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, ← Complex.ofReal_sub]
  exact congrArg Complex.ofReal (by linarith)

/-- Single-qubit computational (`Z`) basis binary POVM (`true ↦ |0⟩⟨0|`, `false ↦ |1⟩⟨1|`). -/
noncomputable def zQubitPOVM : POVM (Fin 2) Bool :=
  povmOfRealInvolution SOA.Bell.pauliZ SOA.Bell.star_pauliZ SOA.Bell.pauliZ_sq

/-- Single-qubit Hadamard (`X`) basis binary POVM (`true ↦ |+⟩⟨+|`, `false ↦ |-⟩⟨-|`). -/
noncomputable def xQubitPOVM : POVM (Fin 2) Bool :=
  povmOfRealInvolution SOA.Bell.pauliX SOA.Bell.star_pauliX SOA.Bell.pauliX_sq

/-- Single-qubit rotated binary POVMs `(Z ± X)/√2` (`y = false ↦ obsB0`, `y = true ↦ obsB1`). -/
noncomputable def rotQubitPOVM (y : Bool) : POVM (Fin 2) Bool :=
  if y then povmOfRealInvolution SOA.Bell.obsB1 SOA.Bell.star_obsB1 SOA.Bell.obsB1_sq
  else povmOfRealInvolution SOA.Bell.obsB0 SOA.Bell.star_obsB0 SOA.Bell.obsB0_sq

lemma povmObs_zQubitPOVM : povmObs zQubitPOVM = SOA.Bell.pauliZ.map Complex.ofRealHom :=
  povmObs_povmOfRealInvolution _ _ _

lemma povmObs_xQubitPOVM : povmObs xQubitPOVM = SOA.Bell.pauliX.map Complex.ofRealHom :=
  povmObs_povmOfRealInvolution _ _ _

lemma povmObs_rotQubitPOVM (y : Bool) :
    povmObs (rotQubitPOVM y) =
      (if y then SOA.Bell.obsB1 else SOA.Bell.obsB0).map Complex.ofRealHom := by
  cases y <;> simp [rotQubitPOVM, povmObs_povmOfRealInvolution]

/-- Fair-coin binary POVM `E(b) = (1/2) I` on a qubit. -/
noncomputable def coinQubitPOVM : POVM (Fin 2) Bool where
  effect _ := ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofRealHom
  posSemidef _ := by
    have heq : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofRealHom =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]
    rw [heq]
    exact PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  sum_eq_one := by
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Real vector of the maximally entangled two-qubit state `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`. -/
noncomputable def phiPlusVecReal : Fin 2 × Fin 2 → ℝ
  | (0, 0) => 1 / Real.sqrt 2
  | (0, 1) => 0
  | (1, 0) => 0
  | (1, 1) => 1 / Real.sqrt 2

/-- Maximally entangled two-qubit state `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` as a complex vector. -/
noncomputable def phiPlusVec : Fin 2 × Fin 2 → ℂ :=
  fun p => (phiPlusVecReal p : ℂ)

lemma phiPlusVec_norm : ∑ p : Fin 2 × Fin 2, Complex.normSq (phiPlusVec p) = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, phiPlusVec, phiPlusVecReal,
    Complex.normSq_ofReal]
  field_simp
  linarith

noncomputable def phiPlusDensity : DensityOp (Fin 2 × Fin 2) :=
  DensityOp.pureState phiPlusVec phiPlusVec_norm

/-- Real density matrix of `|Φ⁺⟩⟨Φ⁺|` (free of `√2`). -/
noncomputable def phiPlusMatReal : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 / 2 else 0

lemma phiPlusDensity_mat_eq_map :
    phiPlusDensity.mat = phiPlusMatReal.map Complex.ofRealHom := by
  have hpure : phiPlusDensity.mat =
      (vecMulVec phiPlusVecReal phiPlusVecReal).map Complex.ofRealHom := by
    unfold phiPlusDensity phiPlusVec
    exact pureState_mat_ofReal _ _
  rw [hpure]
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [vecMulVec_apply, phiPlusVecReal, phiPlusMatReal, hsq]

lemma trace_phiPlusMatReal_kronecker (σ τ : Matrix (Fin 2) (Fin 2) ℝ) :
    (phiPlusMatReal * (σ ⊗ₖ τ)).trace = SOA.Bell.phiPlus (σ ⊗ₖ τ) := by
  simp only [SOA.Bell.phiPlus_kron, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, phiPlusMatReal, Matrix.kronecker_apply,
    Fin.isValue, one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]
  ring

end RealObservableLift

/-- **Strict Hierarchy Theorem in `(3, 3)` (Bong et al. 2020; Walleghem & Catani 2026, p. 11)**:
in the `(3, 3)` Extended Wigner's Friend scenario (`Fin 3 × Fin 3`, where `0` asks the friend and
`1, 2` undo the friend and measure two external observables), there exists an explicitly
quantum-realised correlation (`ρ : DensityOp (Fin 2 × Fin 2)` and local qubit POVMs `EA, EB`, with
uniform `1/2` marginals at every setting) that satisfies `LocalFriendliness 0 0 p` while violating
`IsBellLocal p`. -/
theorem strict_hierarchy_localFriendliness :
    ∃ (p : EWFSTable (Fin 3) (Fin 3)) (ρ : DensityOp (Fin 2 × Fin 2))
      (EA EB : Fin 3 → POVM (Fin 2) Bool),
      (∀ x y a b, p x y a b = bornProb ρ ((EA x).kronecker (EB y)) (a, b)) ∧
      LocalFriendliness 0 0 p ∧ ¬ IsBellLocal p := by
  let EA : Fin 3 → POVM (Fin 2) Bool := fun x =>
    if x = 0 then coinQubitPOVM else if x = 1 then zQubitPOVM else xQubitPOVM
  let EB : Fin 3 → POVM (Fin 2) Bool := fun y =>
    if y = 0 then coinQubitPOVM else rotQubitPOVM (y == 2)
  let EA_real : Fin 3 → Bool → Matrix (Fin 2) (Fin 2) ℝ := fun x a =>
    if x = 0 then (1 / 2 : ℝ) • 1
    else SOA.Bell.specProj (SOA.Bell.sgn a) (if x = 1 then SOA.Bell.pauliZ else SOA.Bell.pauliX)
  let EB_real : Fin 3 → Bool → Matrix (Fin 2) (Fin 2) ℝ := fun y b =>
    if y = 0 then (1 / 2 : ℝ) • 1
    else SOA.Bell.specProj (SOA.Bell.sgn b) (if y = 2 then SOA.Bell.obsB1 else SOA.Bell.obsB0)
  have hEA_map : ∀ x a, (EA x) a = (EA_real x a).map Complex.ofRealHom := by
    intro x a; fin_cases x <;> rfl
  have hEB_map : ∀ y b, (EB y) b = (EB_real y b).map Complex.ofRealHom := by
    intro y b; fin_cases y <;> rfl
  let p : EWFSTable (Fin 3) (Fin 3) := fun x y a b =>
    bornProb phiPlusDensity ((EA x).kronecker (EB y)) (a, b)
  have hp_real : ∀ x y a b,
      p x y a b =
        (EA_real x a 0 0 * EB_real y b 0 0 + EA_real x a 0 1 * EB_real y b 0 1 +
          EA_real x a 1 0 * EB_real y b 1 0 + EA_real x a 1 1 * EB_real y b 1 1) / 2 := by
    intro x y a b
    dsimp only [p, bornProb, POVM.kronecker]
    rw [hEA_map, hEB_map, phiPlusDensity_mat_eq_map, map_ofReal_kronecker, ← Matrix.map_mul,
      trace_re_map_ofReal, trace_phiPlusMatReal_kronecker, SOA.Bell.phiPlus_kron]
  have hp_zero_left : ∀ y a b, p 0 y a b = 1 / 4 := by
    intro y a b
    rw [hp_real]
    fin_cases y <;>
      simp [EA_real, EB_real, SOA.Bell.specProj, SOA.Bell.obsB0, SOA.Bell.obsB1] <;>
      ring
  have hp_zero_right : ∀ x a b, p x 0 a b = 1 / 4 := by
    intro x a b
    rw [hp_real]
    fin_cases x <;>
      simp [EA_real, EB_real, SOA.Bell.specProj, SOA.Bell.pauliZ, SOA.Bell.pauliX] <;>
      ring
  have hp_margA : ∀ x y a, ∑ b, p x y a b = 1 / 2 := by
    intro x y a
    have hns : ∑ b, p x y a b = ∑ b, p x 0 a b := by
      simp only [p, bornProb, POVM.kronecker, ← Complex.re_sum, ← Matrix.trace_sum,
        ← Finset.mul_sum, ← kronecker_sum, (EB y).sum_eq_one, (EB 0).sum_eq_one]
    rw [hns]
    simp [hp_zero_right]; ring
  have hp_margB : ∀ x y b, ∑ a, p x y a b = 1 / 2 := by
    intro x y b
    have hns : ∑ a, p x y a b = ∑ a, p 0 y a b := by
      simp only [p, bornProb, POVM.kronecker, ← Complex.re_sum, ← Matrix.trace_sum,
        ← Finset.mul_sum, ← sum_kronecker, (EA x).sum_eq_one, (EA 0).sum_eq_one]
    rw [hns]
    simp [hp_zero_left]; ring
  refine ⟨p, phiPlusDensity, EA, EB, fun _ _ _ _ => rfl, ⟨{
    P := fun x y a b c d =>
      if x = 0 then
        if y = 0 then (if a = c ∧ b = d then 1 / 4 else 0)
        else (if a = c then 1 / 8 else 0)
      else
        if y = 0 then (if b = d then 1 / 8 else 0)
        else (1 / 4 : ℝ) * p x y a b
    nonneg := fun x y a b c d => by
      have hp0 : 0 ≤ p x y a b := bornProb_nonneg _ _ _
      split_ifs <;> linarith
    sum_one := fun x y => by
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · subst hx hy; simp only [Fintype.sum_bool]; norm_num
      · subst hx; simp only [hy, ↓reduceIte, Fintype.sum_bool]; norm_num
      · subst hy; simp only [hx, ↓reduceIte, Fintype.sum_bool]; norm_num
      · simp only [hx, hy, ↓reduceIte]
        have hcd : ∀ a b, (∑ c : Bool, ∑ d : Bool, (1 / 4 : ℝ) * p x y a b) = p x y a b :=
          fun a b => by simp only [Fintype.sum_bool]; ring
        simp_rw [hcd]
        simpa [p, Fintype.sum_prod_type] using sum_bornProb phiPlusDensity ((EA x).kronecker (EB y))
    marg_ab := fun x y a b => by
      by_cases hx : x = 0
      · subst hx
        rw [hp_zero_left y a b]
        by_cases hy : y = 0
        · subst hy; cases a <;> cases b <;> simp only [Fintype.sum_bool] <;> norm_num
        · cases a <;> simp only [hy, ↓reduceIte, Fintype.sum_bool] <;> norm_num
      · by_cases hy : y = 0
        · subst hy
          rw [hp_zero_right x a b]
          cases b <;> simp only [hx, ↓reduceIte, Fintype.sum_bool] <;> norm_num
        · simp only [hx, hy, ↓reduceIte, Fintype.sum_bool]; ring
    track_left := fun y a b c d hac => by split_ifs <;> simp_all
    track_right := fun x a b c d hbd => by split_ifs <;> simp_all
    agency_alice := fun x y y' a c d => by
      by_cases hx : x = 0
      · subst hx
        have hval : ∀ z : Fin 3, (∑ b : Bool,
            if z = 0 then (if a = c ∧ b = d then (1 / 4 : ℝ) else 0)
            else (if a = c then 1 / 8 else 0)) = if a = c then 1 / 4 else 0 := by
          intro z
          by_cases hz : z = 0
          · subst hz; cases a <;> cases c <;> cases d <;> simp only [Fintype.sum_bool] <;> norm_num
          · cases a <;> cases c <;> simp only [hz, ↓reduceIte, Fintype.sum_bool] <;> norm_num
        simp only [↓reduceIte]; rw [hval y, hval y']
      · have hval : ∀ z : Fin 3, (∑ b : Bool,
            if z = 0 then (if b = d then (1 / 8 : ℝ) else 0)
            else (1 / 4 : ℝ) * p x z a b) = 1 / 8 := by
          intro z
          by_cases hz : z = 0
          · subst hz; cases d <;> simp only [↓reduceIte, Fintype.sum_bool] <;> norm_num
          · simp only [hz, ↓reduceIte, ← Finset.mul_sum, hp_margA x z a]; norm_num
        simp only [hx, ↓reduceIte]; rw [hval y, hval y']
    agency_bob := fun x x' y b c d => by
      by_cases hy : y = 0
      · subst hy
        have hval : ∀ z : Fin 3, (∑ a : Bool,
            if z = 0 then (if a = c ∧ b = d then (1 / 4 : ℝ) else 0)
            else (if b = d then 1 / 8 else 0)) = if b = d then 1 / 4 else 0 := by
          intro z
          by_cases hz : z = 0
          · subst hz; cases b <;> cases c <;> cases d <;> simp only [Fintype.sum_bool] <;> norm_num
          · cases b <;> cases d <;> simp only [hz, ↓reduceIte, Fintype.sum_bool] <;> norm_num
        simp only [↓reduceIte]; rw [hval x, hval x']
      · have hval : ∀ z : Fin 3, (∑ a : Bool,
            if z = 0 then (if a = c then (1 / 8 : ℝ) else 0)
            else (1 / 4 : ℝ) * p z y a b) = 1 / 8 := by
          intro z
          by_cases hz : z = 0
          · subst hz; cases c <;> simp only [↓reduceIte, Fintype.sum_bool] <;> norm_num
          · simp only [hz, ↓reduceIte, ← Finset.mul_sum, hp_margB z y b]; norm_num
        simp only [hy, ↓reduceIte]; rw [hval x, hval x']
  }⟩, fun hBell => ?_⟩
  have hbound := le_of_abs_le (isBellLocal_subtable_chsh_le_two hBell 1 2 1 2 true true)
  have hsub_eq : LFModel.subtable p 1 2 1 2 =
      bipartitePOVMProb phiPlusDensity (fun bx => EA (cond bx 2 1)) (fun by_ => EB (cond by_ 2 1)) :=
    rfl
  have hcorr_eq : ∀ bx by_ : Bool,
      SOA.Bell.corr (LFModel.subtable p 1 2 1 2) bx by_ =
        SOA.Bell.corr SOA.Bell.twoQubit.prob bx by_ := by
    intro bx by_
    rw [hsub_eq, corr_bipartitePOVMProb, SOA.Bell.QuantumModel.corr_prob]
    have hEA : povmObs (EA (cond bx 2 1)) =
        (if bx then SOA.Bell.pauliX else SOA.Bell.pauliZ).map Complex.ofRealHom := by
      cases bx <;> simp [EA, povmObs_zQubitPOVM, povmObs_xQubitPOVM]
    have hEB : povmObs (EB (cond by_ 2 1)) =
        (if by_ then SOA.Bell.obsB1 else SOA.Bell.obsB0).map Complex.ofRealHom := by
      cases by_ <;> simp [EB, povmObs_rotQubitPOVM]
    rw [hEA, hEB, phiPlusDensity_mat_eq_map, map_ofReal_kronecker, ← Matrix.map_mul,
      trace_re_map_ofReal, trace_phiPlusMatReal_kronecker]
    simp only [SOA.Bell.twoQubit, SOA.Bell.qA, SOA.Bell.qB, ← mul_kronecker_mul, one_mul, mul_one]
  have hchsh : SOA.Bell.chsh (LFModel.subtable p 1 2 1 2) true true = 2 * Real.sqrt 2 := by
    unfold SOA.Bell.chsh
    simp_rw [hcorr_eq]
    exact SOA.Bell.tsirelson_attained
  rw [hchsh] at hbound
  have : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- Model-level separation in `(2, 2)`: an `LFModel` need *not* satisfy outcome factorisability
`P(a, b | c, d, 1, 1) = P(a | c, d, 1) · P(b | c, d, 1)` given the friends' outcomes `(c, d)`. -/
def LFModel.FactorisableGivenFriends {p : SOA.Bell.Table} (M : LFModel false false p) : Prop :=
  ∀ a b c d, M.P true true a b c d * (∑ a', ∑ b', M.P true true a' b' c d) =
    (∑ b', M.P true true a b' c d) * (∑ a', M.P true true a' b c d)

theorem exists_lfModel22_not_factorisable :
    ∃ (p : SOA.Bell.Table) (M : LFModel false false p), ¬ M.FactorisableGivenFriends := by
  let p : SOA.Bell.Table := fun x y a b =>
    match x, y with
    | false, false => if a = true ∧ b = true then 1 else 0
    | false, true => if a = true then 1 / 2 else 0
    | true, false => if b = true then 1 / 2 else 0
    | true, true => if a = b then 1 / 2 else 0
  let M : LFModel false false p := {
    P := fun x y a b c d => if c = true ∧ d = true then p x y a b else 0
    nonneg := fun x y a b c d => by cases x <;> cases y <;> dsimp only [p] <;> split_ifs <;> norm_num
    sum_one := fun x y => by cases x <;> cases y <;> simp only [Fintype.sum_bool, p] <;> norm_num
    marg_ab := fun x y a b => by simp only [Fintype.sum_bool]; norm_num
    track_left := fun y a b c d hac => by cases y <;> dsimp only [p] <;> split_ifs <;> simp_all
    track_right := fun x a b c d hbd => by cases x <;> dsimp only [p] <;> split_ifs <;> simp_all
    agency_alice := fun x y y' a c d => by
      cases x <;> cases y <;> cases y' <;> cases a <;> cases c <;> cases d <;>
        simp only [Fintype.sum_bool, p] <;> norm_num
    agency_bob := fun x x' y b c d => by
      cases x <;> cases x' <;> cases y <;> cases b <;> cases c <;> cases d <;>
        simp only [Fintype.sum_bool, p] <;> norm_num
  }
  refine ⟨p, M, fun hfac => ?_⟩
  have h := hfac true true true true
  simp only [M, p, Fintype.sum_bool] at h
  norm_num at h

/-! ### Explicit 4-Qubit Unitary Wigner's-Friend Model Violating Local Friendliness -/

section FourQubitEWFS

/-- One laboratory's Hilbert space index: system qubit `Fin 2` × friend's memory qubit `Fin 2`. -/
abbrev Lab := Fin 2 × Fin 2

/-- Real `CNOT` matrix `|s⟩|m⟩ ↦ |s⟩|m ⊕ s⟩` on a friend's laboratory. -/
def cnotLabReal : Matrix Lab Lab ℝ :=
  fun p q => if p.1 = q.1 ∧ p.2 = q.2 + q.1 then 1 else 0

/-- Unitary `CNOT` measurement interaction `|s⟩|m⟩ ↦ |s⟩|m ⊕ s⟩` on a friend's laboratory:
when memory starts in `|0⟩`, `|s⟩|0⟩ ↦ |s⟩|s⟩`. -/
def cnotLab : Matrix Lab Lab ℂ :=
  cnotLabReal.map Complex.ofRealHom

lemma cnotLabReal_transpose : cnotLabRealᵀ = cnotLabReal := by
  ext ⟨s₁, m₁⟩ ⟨s₂, m₂⟩
  fin_cases s₁ <;> fin_cases m₁ <;> fin_cases s₂ <;> fin_cases m₂ <;> simp [cnotLabReal]

lemma cnotLabReal_mul_self : cnotLabReal * cnotLabReal = 1 := by
  ext ⟨s₁, m₁⟩ ⟨s₂, m₂⟩
  fin_cases s₁ <;> fin_cases m₁ <;> fin_cases s₂ <;> fin_cases m₂ <;>
    simp [cnotLabReal, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem cnotLab_conjTranspose : cnotLabᴴ = cnotLab := by
  rw [cnotLab, map_ofReal_conjTranspose, cnotLabReal_transpose]

theorem cnotLab_mul_self : cnotLab * cnotLab = 1 := by
  rw [cnotLab, ← Matrix.map_mul, cnotLabReal_mul_self, map_ofReal_one]

theorem cnotLab_unitary : cnotLab * cnotLabᴴ = 1 := by
  rw [cnotLab_conjTranspose]; exact cnotLab_mul_self

/-- Superobserver's binary POVM on a friend's laboratory `Lab = System × Memory`:
* `u = false` (`0`): ask the friend by measuring Memory in the computational basis `I_S ⊗ Z_M`.
* `u = true` (`1`): reverse the friend's measurement via `cnotLabᴴ` and measure System in the `X`
  basis (`cnotLab * (X_S ⊗ I_M) * cnotLabᴴ`). -/
noncomputable def superobserverPOVM (u : Bool) : POVM Lab Bool where
  effect a :=
    if u then cnotLab * (xQubitPOVM a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * cnotLabᴴ
    else (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ zQubitPOVM a
  posSemidef a := by
    cases u
    · exact PosSemidef.one.kronecker (zQubitPOVM.posSemidef a)
    · exact ((xQubitPOVM.posSemidef a).kronecker PosSemidef.one).mul_mul_conjTranspose_same cnotLab
  sum_eq_one := by
    cases u
    · simp only [Bool.false_eq_true, ↓reduceIte, ← kronecker_sum, zQubitPOVM.sum_eq_one,
        one_kronecker_one]
    · simp only [↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, ← sum_kronecker,
        xQubitPOVM.sum_eq_one, one_kronecker_one, mul_one, cnotLab_unitary]

/-- Normalisation constant `√(8 + 4√2)` of the optimal `(Z, X)` entangled two-spin state. -/
noncomputable def ewfsSpinNorm : ℝ := Real.sqrt (8 + 4 * Real.sqrt 2)

/-- Real vector of the entangled two-spin state `ψ_RS` attaining `⟨ZZ⟩ = ⟨ZX⟩ = ⟨XZ⟩ = -⟨XX⟩ = 1/√2`. -/
noncomputable def ewfsSpinVecReal : Fin 2 × Fin 2 → ℝ
  | (0, 0) => (1 + Real.sqrt 2) / ewfsSpinNorm
  | (0, 1) => 1 / ewfsSpinNorm
  | (1, 0) => 1 / ewfsSpinNorm
  | (1, 1) => -(1 + Real.sqrt 2) / ewfsSpinNorm

/-- Entangled two-spin state vector `ψ_RS` lifted to `ℂ`. -/
noncomputable def ewfsSpinVec : Fin 2 × Fin 2 → ℂ :=
  fun p => (ewfsSpinVecReal p : ℂ)

lemma ewfsSpinNorm_pos : 0 < ewfsSpinNorm := by
  unfold ewfsSpinNorm; positivity

lemma ewfsSpinNorm_sq : ewfsSpinNorm * ewfsSpinNorm = 8 + 4 * Real.sqrt 2 :=
  Real.mul_self_sqrt (by positivity)

lemma ewfsSpinVec_norm : ∑ p : Fin 2 × Fin 2, Complex.normSq (ewfsSpinVec p) = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hN0 : ewfsSpinNorm ≠ 0 := ewfsSpinNorm_pos.ne'
  have hN2 := ewfsSpinNorm_sq
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ewfsSpinVec, ewfsSpinVecReal,
    Complex.normSq_ofReal]
  field_simp
  nlinarith

/-- Initial 4-qubit vector `ψ_RS ⊗ |0⟩_C ⊗ |0⟩_D` before Charlie and Debbie measure. -/
noncomputable def ewfsInitVec : Lab × Lab → ℂ :=
  fun pq => if pq.1.2 = 0 ∧ pq.2.2 = 0 then ewfsSpinVec (pq.1.1, pq.2.1) else 0

lemma ewfsInitVec_norm : ∑ pq : Lab × Lab, Complex.normSq (ewfsInitVec pq) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ r : Fin 2, ∑ c : Fin 2, ∑ s : Fin 2, ∑ d : Fin 2,
      Complex.normSq (ewfsInitVec ((r, c), (s, d))) =
      ∑ s : Fin 2, Complex.normSq (ewfsSpinVec (r, s)) := fun r => by
    simp [Fin.sum_univ_two, ewfsInitVec]
  simp_rw [hinner]
  exact (Fintype.sum_prod_type
    (fun p : Fin 2 × Fin 2 => Complex.normSq (ewfsSpinVec p))).symm.trans ewfsSpinVec_norm

/-- Joint unitary `U_C ⊗ U_D = cnotLab ⊗ₖ cnotLab` modelling Charlie's and Debbie's lab
measurements. -/
def friendsUnitary : Matrix (Lab × Lab) (Lab × Lab) ℂ :=
  cnotLab ⊗ₖ cnotLab

lemma friendsUnitary_unitary : friendsUnitary * friendsUnitaryᴴ = 1 := by
  rw [friendsUnitary, conjTranspose_kronecker, ← mul_kronecker_mul, cnotLab_unitary,
    one_kronecker_one]

/-- The 4-qubit post-measurement lab state `(U_C ⊗ U_D) |ψ_init⟩⟨ψ_init| (U_C ⊗ U_D)ᴴ`. -/
noncomputable def ewfsLabState : DensityOp (Lab × Lab) :=
  (DensityOp.pureState ewfsInitVec ewfsInitVec_norm).conjUnitary
    friendsUnitary friendsUnitary_unitary

/-- **Empirical behaviour of the 4-qubit Extended Wigner's Friend experiment.** -/
noncomputable def ewfsQuantumProb : SOA.Bell.Table :=
  bipartitePOVMProb ewfsLabState superobserverPOVM superobserverPOVM

/-- **Unitary reversal and memory-readout reduction**: on a qubit initialized with memory `|0⟩` and
evolved by `cnotLab`:
* measuring Memory in `Z` (`u = false`) acts on the initial system qubit as `Z`;
* reversing `cnotLabᴴ` and measuring System in `X` (`u = true`) acts on the initial system qubit as `X`. -/
lemma cnotLab_heisenberg_block (u : Bool) (r₁ r₂ : Fin 2) :
    (cnotLabᴴ * povmObs (superobserverPOVM u) * cnotLab) (r₁, 0) (r₂, 0) =
      povmObs (if u then xQubitPOVM else zQubitPOVM) r₁ r₂ := by
  cases u
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpovm : povmObs (superobserverPOVM false) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ povmObs zQubitPOVM := by
      simp only [povmObs, superobserverPOVM, Bool.false_eq_true, ↓reduceIte, ← kronecker_sub]
    rw [hpovm, cnotLab_conjTranspose, povmObs_zQubitPOVM, ← map_ofReal_one (Fin 2),
      map_ofReal_kronecker, cnotLab, ← Matrix.map_mul, ← Matrix.map_mul]
    fin_cases r₁ <;> fin_cases r₂ <;>
      simp [cnotLabReal, SOA.Bell.pauliZ, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  · simp only [↓reduceIte]
    have hpovm : povmObs (superobserverPOVM true) =
        cnotLab * (povmObs xQubitPOVM ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * cnotLabᴴ := by
      simp only [povmObs, superobserverPOVM, ↓reduceIte]
      rw [sub_kronecker, Matrix.mul_sub, Matrix.sub_mul]
    have hcalc :
        cnotLabᴴ * (cnotLab * (povmObs xQubitPOVM ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * cnotLabᴴ) *
          cnotLab =
        (cnotLab * cnotLab) * (povmObs xQubitPOVM ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          (cnotLab * cnotLab) := by
      rw [cnotLab_conjTranspose]; noncomm_ring
    rw [hpovm, hcalc, cnotLab_mul_self, one_mul, mul_one]
    simp

theorem corr_ewfsQuantumProb_eq_spin (x y : Bool) :
    SOA.Bell.corr ewfsQuantumProb x y =
      (Matrix.trace ((DensityOp.pureState ewfsSpinVec ewfsSpinVec_norm).mat *
        (povmObs (if x then xQubitPOVM else zQubitPOVM) ⊗ₖ
          povmObs (if y then xQubitPOVM else zQubitPOVM)))).re := by
  rw [ewfsQuantumProb, corr_bipartitePOVMProb, ewfsLabState, DensityOp.conjUnitary_mat]
  have hcyc : (friendsUnitary * (DensityOp.pureState ewfsInitVec ewfsInitVec_norm).mat *
      friendsUnitaryᴴ * (povmObs (superobserverPOVM x) ⊗ₖ povmObs (superobserverPOVM y))).trace =
      ((DensityOp.pureState ewfsInitVec ewfsInitVec_norm).mat *
        (friendsUnitaryᴴ *
          (povmObs (superobserverPOVM x) ⊗ₖ povmObs (superobserverPOVM y)) *
          friendsUnitary)).trace := by
    calc (friendsUnitary * (DensityOp.pureState ewfsInitVec ewfsInitVec_norm).mat *
        friendsUnitaryᴴ * (povmObs (superobserverPOVM x) ⊗ₖ povmObs (superobserverPOVM y))).trace
        = (friendsUnitary * ((DensityOp.pureState ewfsInitVec ewfsInitVec_norm).mat *
            friendsUnitaryᴴ *
            (povmObs (superobserverPOVM x) ⊗ₖ povmObs (superobserverPOVM y)))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (((DensityOp.pureState ewfsInitVec ewfsInitVec_norm).mat * friendsUnitaryᴴ *
            (povmObs (superobserverPOVM x) ⊗ₖ povmObs (superobserverPOVM y))) *
            friendsUnitary).trace := Matrix.trace_mul_comm friendsUnitary _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hcyc]
  have hfr : friendsUnitaryᴴ *
      (povmObs (superobserverPOVM x) ⊗ₖ povmObs (superobserverPOVM y)) * friendsUnitary =
      (cnotLabᴴ * povmObs (superobserverPOVM x) * cnotLab) ⊗ₖ
        (cnotLabᴴ * povmObs (superobserverPOVM y) * cnotLab) := by
    rw [friendsUnitary, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
  rw [hfr]
  have hbx : ∀ r₁ r₂,
      (cnotLabᴴ * povmObs (superobserverPOVM x) * cnotLab) (r₁, 0) (r₂, 0) =
        povmObs (if x then xQubitPOVM else zQubitPOVM) r₁ r₂ :=
    cnotLab_heisenberg_block x
  have hby : ∀ s₁ s₂,
      (cnotLabᴴ * povmObs (superobserverPOVM y) * cnotLab) (s₁, 0) (s₂, 0) =
        povmObs (if y then xQubitPOVM else zQubitPOVM) s₁ s₂ :=
    cnotLab_heisenberg_block y
  generalize cnotLabᴴ * povmObs (superobserverPOVM x) * cnotLab = Mx at hbx ⊢
  generalize cnotLabᴴ * povmObs (superobserverPOVM y) * cnotLab = My at hby ⊢
  generalize povmObs (if x then xQubitPOVM else zQubitPOVM) = Ox at hbx ⊢
  generalize povmObs (if y then xQubitPOVM else zQubitPOVM) = Oy at hby ⊢
  refine congrArg Complex.re ?_
  have htrL : ((DensityOp.pureState ewfsInitVec ewfsInitVec_norm).mat * (Mx ⊗ₖ My)).trace =
      ∑ r : Fin 2, ∑ c : Fin 2, ∑ s : Fin 2, ∑ d : Fin 2,
        ∑ r' : Fin 2, ∑ c' : Fin 2, ∑ s' : Fin 2, ∑ d' : Fin 2,
          ewfsInitVec ((r, c), (s, d)) * star (ewfsInitVec ((r', c'), (s', d'))) *
            (Mx (r', c') (r, c) * My (s', d') (s, d)) := by
    unfold DensityOp.pureState
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      vecMulVec_apply, Pi.star_apply, Matrix.kronecker_apply]
  have htrR : ((DensityOp.pureState ewfsSpinVec ewfsSpinVec_norm).mat * (Ox ⊗ₖ Oy)).trace =
      ∑ r : Fin 2, ∑ s : Fin 2, ∑ r' : Fin 2, ∑ s' : Fin 2,
        ewfsSpinVec (r, s) * star (ewfsSpinVec (r', s')) * (Ox r' r * Oy s' s) := by
    unfold DensityOp.pureState
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      vecMulVec_apply, Pi.star_apply, Matrix.kronecker_apply]
  rw [htrL, htrR]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single 0]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single 0]
    · refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.sum_eq_single 0]
      · refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.sum_eq_single 0]
        · simp [ewfsInitVec, hbx, hby]
        · intro d' _ hd'; simp [ewfsInitVec, hd']
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      · intro c' _ hc'
        refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun d' _ => ?_
        simp [ewfsInitVec, hc']
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    · intro d _ hd
      refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun c' _ =>
        Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun d' _ => ?_
      simp [ewfsInitVec, hd]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  · intro c _ hc
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun d _ =>
      Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun c' _ =>
        Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun d' _ => ?_
    simp [ewfsInitVec, hc]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

lemma corr_ewfsQuantumProb_val (x y : Bool) :
    SOA.Bell.corr ewfsQuantumProb x y = (if x && y then -1 else 1) / Real.sqrt 2 := by
  rw [corr_ewfsQuantumProb_eq_spin]
  have hobs : ∀ u : Bool, povmObs (if u then xQubitPOVM else zQubitPOVM) =
      (if u then SOA.Bell.pauliX else SOA.Bell.pauliZ).map Complex.ofRealHom := by
    intro u; cases u <;> simp [povmObs_zQubitPOVM, povmObs_xQubitPOVM]
  have hspin : (DensityOp.pureState ewfsSpinVec ewfsSpinVec_norm).mat =
      (vecMulVec ewfsSpinVecReal ewfsSpinVecReal).map Complex.ofRealHom := by
    unfold ewfsSpinVec; exact pureState_mat_ofReal _ _
  rw [hobs x, hobs y, hspin, map_ofReal_kronecker, ← Matrix.map_mul,
    trace_re_map_ofReal]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have hN0 : ewfsSpinNorm ≠ 0 := ewfsSpinNorm_pos.ne'
  have hN2 : ewfsSpinNorm ^ 2 = 8 + 4 * Real.sqrt 2 := by rw [sq]; exact ewfsSpinNorm_sq
  cases x <;> cases y <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_self, Bool.and_false, Bool.false_and,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, Matrix.kronecker_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, ewfsSpinVecReal, SOA.Bell.pauliZ, SOA.Bell.pauliX,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp <;> nlinarith [hs, hN2]

/-- **The 4-qubit unitary Wigner's-friend protocol attains Tsirelson's maximum `2√2`.** -/
theorem chsh_ewfsQuantumProb : SOA.Bell.chsh ewfsQuantumProb true true = 2 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  simp only [SOA.Bell.chsh, SOA.Bell.chshSign, corr_ewfsQuantumProb_val, Fintype.sum_bool]
  norm_num
  field_simp
  linarith

/-- **The Local Friendliness No-Go Theorem (Bong et al. 2020; Walleghem & Catani 2026, Thms 1 & 3)**:
the empirical correlations `ewfsQuantumProb` of the 4-qubit unitary Wigner's-friend protocol violate
`LocalFriendliness22` (and yet obey the POVM Tsirelson bound `2√2`). -/
theorem quantum_violates_localFriendliness :
    SOA.Bell.IsBehaviour ewfsQuantumProb ∧ SOA.Bell.NoSignalling ewfsQuantumProb ∧
      SOA.Bell.chsh ewfsQuantumProb true true = 2 * Real.sqrt 2 ∧
      ¬ LocalFriendliness22 ewfsQuantumProb := by
  refine ⟨bipartitePOVMProb_isBehaviour _ _ _, bipartitePOVMProb_noSignalling _ _ _,
    chsh_ewfsQuantumProb, fun hLF => ?_⟩
  have hle := le_of_abs_le (localFriendliness22_chsh_le_two hLF true true)
  rw [chsh_ewfsQuantumProb] at hle
  have : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

end FourQubitEWFS

/-! ### Single-Friend Noncontextual Friendliness No-Go Theorem (`2502.02461`, Theorem 2) -/

section NoncontextualFriendliness

/-- Single-friend **Noncontextual Friendliness** model (`2502.02461`, §IV, Theorem 2):
Alice prepares `a : Bool` on qubit `S`, internal observer Charlie measures `c : Bool` unitarily on
`S ⊗ C`; for `x = false` Alice reports `c`, for `x = true` Alice reverses `U_Cᴴ` and reports `a`,
and Bob measures `y : Bool` on `S` obtaining `b : Bool`. -/
structure NFModel (p : SOA.Bell.Table) where
  /-- AOE 3-variable joint distribution `Q x y a c b = P(a, c, b | x, y)`. -/
  Q : Bool → Bool → Bool → Bool → Bool → ℝ
  nonneg : ∀ x y a c b, 0 ≤ Q x y a c b
  sum_one : ∀ x y, ∑ a, ∑ c, ∑ b, Q x y a c b = 1
  /-- At `x = false`, empirical pair is `(c, b)`. -/
  emp_false : ∀ y c b, ∑ a, Q false y a c b = p false y c b
  /-- At `x = true`, empirical pair is `(a, b)`. -/
  emp_true : ∀ y a b, ∑ c, Q true y a c b = p true y a b
  /-- No-superdeterminism: `(a, c)` lies in the causal past of `(x, y)`. -/
  no_superdet : ∀ x y x' y' a c, ∑ b, Q x y a c b = ∑ b, Q x' y' a c b
  /-- Noncontextual Agency (`2502.02461`, Eq. 5): operational equivalence of `x = false` and
  `x = true` lifts to `P(c, b | x = false, y) = P(c, b | x = true, y)`. -/
  nc_agency : ∀ y c b, ∑ a, Q false y a c b = ∑ a, Q true y a c b

/-- **Noncontextual Friendliness (`NoncontextualFriendliness p`)**: `p` admits a single-friend
model satisfying AOE and Noncontextual Agency. -/
def NoncontextualFriendliness (p : SOA.Bell.Table) : Prop :=
  Nonempty (NFModel p)

/-- **Gluing theorem for single-friend Noncontextual Friendliness**: via Fine's Proposition (1)
(`SOA.Bell.glue`), `Q(a, c, b | 1, 0)` and `Q(a, c, b | 1, 1)` glue along their common `(c, a)`
marginal to yield a global joint distribution `SOA.Bell.IsGlobalJoint p J`. -/
theorem noncontextualFriendliness_isGlobalJoint {p : SOA.Bell.Table} (M : NFModel p) :
    ∃ J, SOA.Bell.IsGlobalJoint p J ∧ SOA.Bell.IsBehaviour p := by
  let T₀ : Bool → Bool → Bool → ℝ := fun b₀ c a => M.Q true false a c b₀
  let T₁ : Bool → Bool → Bool → ℝ := fun b₁ c a => M.Q true true a c b₁
  let R : Bool → Bool → ℝ := fun c a => ∑ b, M.Q true false a c b
  let J : Bool → Bool → Bool → Bool → ℝ := fun c a b₀ b₁ => SOA.Bell.glue T₀ T₁ R b₀ b₁ c a
  have hT₀ : ∀ b₀ c a, 0 ≤ T₀ b₀ c a := fun b₀ c a => M.nonneg true false a c b₀
  have hT₁ : ∀ b₁ c a, 0 ≤ T₁ b₁ c a := fun b₁ c a => M.nonneg true true a c b₁
  have hR : ∀ c a, 0 ≤ R c a := fun c a => Finset.sum_nonneg fun b _ => M.nonneg true false a c b
  have hTR₀ : ∀ c a, ∑ b₀, T₀ b₀ c a = R c a := fun _ _ => rfl
  have hTR₁ : ∀ c a, ∑ b₁, T₁ b₁ c a = R c a := fun c a => M.no_superdet true true true false a c
  have hJ_nonneg : ∀ c a b₀ b₁, 0 ≤ J c a b₀ b₁ :=
    fun c a b₀ b₁ => SOA.Bell.glue_nonneg hT₀ hT₁ hR b₀ b₁ c a
  have hJ_marg : p = SOA.Bell.jointMarg J := by
    funext x y u v
    cases x <;> cases y
    · rw [SOA.Bell.jointMarg_ff]
      have h1 : ∀ a, ∑ b₁, J u a v b₁ = T₀ v u a :=
        fun a => SOA.Bell.glue_marg_left hT₀ hTR₀ hTR₁ v u a
      simp_rw [h1, T₀, ← M.nc_agency false u v, M.emp_false false u v]
    · rw [SOA.Bell.jointMarg_ft]
      have h1 : ∀ a, ∑ b₀, J u a b₀ v = T₁ v u a :=
        fun a => SOA.Bell.glue_marg_right hT₁ hTR₀ hTR₁ v u a
      simp_rw [h1, T₁, ← M.nc_agency true u v, M.emp_false true u v]
    · rw [SOA.Bell.jointMarg_tf]
      have h1 : ∀ c, ∑ b₁, J c u v b₁ = T₀ v c u :=
        fun c => SOA.Bell.glue_marg_left hT₀ hTR₀ hTR₁ v c u
      simp_rw [h1, T₀, M.emp_true false u v]
    · rw [SOA.Bell.jointMarg_tt]
      have h1 : ∀ c, ∑ b₀, J c u b₀ v = T₁ v c u :=
        fun c => SOA.Bell.glue_marg_right hT₁ hTR₀ hTR₁ v c u
      simp_rw [h1, T₁, M.emp_true true u v]
  have hb : SOA.Bell.IsBehaviour p := by
    refine ⟨fun x y u v => ?_, fun x y => ?_⟩
    · rw [hJ_marg]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs
          exacts [hJ_nonneg _ _ _ _, le_rfl]
    · cases x
      · simp only [← M.emp_false y]
        conv_lhs => enter [2, outA]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact M.sum_one false y
      · simp only [← M.emp_true y]
        conv_lhs => enter [2, outA]; rw [Finset.sum_comm]
        exact M.sum_one true y
  exact ⟨J, ⟨hJ_nonneg, hJ_marg⟩, hb⟩

/-- **Single-friend Noncontextual Friendliness implies all eight CHSH inequalities `|chsh| ≤ 2`.** -/
theorem noncontextualFriendliness_chsh_le_two {p : SOA.Bell.Table}
    (hNF : NoncontextualFriendliness p) (u v : Bool) : |SOA.Bell.chsh p u v| ≤ 2 := by
  obtain ⟨M⟩ := hNF
  obtain ⟨J, hJ, hb⟩ := noncontextualFriendliness_isGlobalJoint M
  have hns : SOA.Bell.NoSignalling p := hJ.2 ▸ SOA.Bell.noSignalling_jointMarg J
  exact (SOA.Bell.exists_isGlobalJoint_iff_chsh hb hns).1 ⟨J, hJ⟩ u v

/-- Real vector of initial pure state `|±⟩_S ⊗ |0⟩_C` on `Lab = S × C` for Alice's preparation
`a : Bool`. -/
noncomputable def nfPrepVecReal (a : Bool) : Lab → ℝ :=
  fun sc => if sc.2 = 0 then
    (if sc.1 = 0 then 1 / Real.sqrt 2 else SOA.Bell.sgn a / Real.sqrt 2)
  else 0

/-- Initial pure state `|±⟩_S ⊗ |0⟩_C` on the 2-qubit lab `Lab = S × C` lifted to `ℂ`. -/
noncomputable def nfPrepVec (a : Bool) : Lab → ℂ :=
  fun sc => (nfPrepVecReal a sc : ℂ)

lemma nfPrepVec_norm (a : Bool) : ∑ sc : Lab, Complex.normSq (nfPrepVec a sc) = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, nfPrepVec, nfPrepVecReal, Fin.isValue,
    ↓reduceIte, one_ne_zero, Complex.normSq_ofReal]
  cases a <;> simp [SOA.Bell.sgn] <;> field_simp <;> linarith

/-- State of `S ⊗ C` after Charlie's unitary `cnotLab` measurement on preparation `a`. -/
noncomputable def nfPostCharlie (a : Bool) : DensityOp Lab :=
  (DensityOp.pureState (nfPrepVec a) (nfPrepVec_norm a)).conjUnitary cnotLab cnotLab_unitary

/-- **Empirical behaviour of the 2-qubit single-friend Noncontextual Friendliness protocol**:
Alice prepares `a ∈ {false, true}` uniformly (`1/2` each), Charlie applies `cnotLab` on `S ⊗ C`:
* `x = false`: Alice reads Charlie's memory `C` (`zQubitPOVM outA`) while Bob measures `S` with
  `rotQubitPOVM y` (`rotQubitPOVM y b ⊗ₖ zQubitPOVM outA`).
* `x = true`: Alice undoes `cnotLabᴴ` on `S ⊗ C`, reports her preparation `outA = a`, and Bob
  measures `S` with `rotQubitPOVM y` (`cnotLab * (rotQubitPOVM y b ⊗ₖ 1) * cnotLabᴴ` on `a = outA`). -/
noncomputable def nfQuantumProb : SOA.Bell.Table := fun x y outA b =>
  if x then
    (1 / 2 : ℝ) * bornProb (nfPostCharlie outA)
      ⟨fun b' => cnotLab * (rotQubitPOVM y b' ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * cnotLabᴴ,
       fun b' => (((rotQubitPOVM y).posSemidef b').kronecker PosSemidef.one).mul_mul_conjTranspose_same cnotLab,
       by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, ← sum_kronecker,
          (rotQubitPOVM y).sum_eq_one, one_kronecker_one, mul_one, cnotLab_unitary]⟩ b
  else
    ∑ a : Bool, (1 / 2 : ℝ) *
      bornProb (nfPostCharlie a) ((rotQubitPOVM y).kronecker zQubitPOVM) (b, outA)

theorem nfQuantumProb_isBehaviour : SOA.Bell.IsBehaviour nfQuantumProb := by
  refine ⟨fun x y outA b => ?_, fun x y => ?_⟩
  · cases x
    · simp only [nfQuantumProb, Bool.false_eq_true, ↓reduceIte]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (by norm_num) (bornProb_nonneg _ _ _)
    · simp only [nfQuantumProb, ↓reduceIte]
      exact mul_nonneg (by norm_num) (bornProb_nonneg _ _ _)
  · cases x
    · simp only [nfQuantumProb, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_comm]
      conv_lhs => enter [2, b]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      have h1 : ∀ a : Bool, ∑ b : Bool, ∑ outA : Bool,
          (1 / 2 : ℝ) * bornProb (nfPostCharlie a) ((rotQubitPOVM y).kronecker zQubitPOVM) (b, outA) =
          1 / 2 := fun a => by
        simp only [← Finset.mul_sum, ← Fintype.sum_prod_type, sum_bornProb, mul_one]
      simp_rw [h1, Fintype.sum_bool]; norm_num
    · simp only [nfQuantumProb, ↓reduceIte, ← Finset.mul_sum, sum_bornProb, mul_one,
        Fintype.sum_bool]
      norm_num

/-- Real post-measurement density matrix `( |00⟩ ± |11⟩ ) ( ⟨00| ± ⟨11| ) / 2` (free of `√2`). -/
noncomputable def nfPostMatReal (a : Bool) : Matrix Lab Lab ℝ :=
  fun p q =>
    if p.1 = p.2 ∧ q.1 = q.2 then
      (1 / 2 : ℝ) * (if p.1 = 0 then 1 else SOA.Bell.sgn a) *
        (if q.1 = 0 then 1 else SOA.Bell.sgn a)
    else 0

private lemma nfPostCharlie_mat_eq (a : Bool) :
    (nfPostCharlie a).mat = (nfPostMatReal a).map Complex.ofRealHom := by
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hreal : cnotLabReal * vecMulVec (nfPrepVecReal a) (nfPrepVecReal a) * cnotLabReal =
      nfPostMatReal a := by
    ext ⟨s₁, m₁⟩ ⟨s₂, m₂⟩
    cases a <;> fin_cases s₁ <;> fin_cases m₁ <;> fin_cases s₂ <;> fin_cases m₂ <;>
      simp [cnotLabReal, nfPrepVecReal, nfPostMatReal, SOA.Bell.sgn, vecMulVec_apply,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, neg_div, one_div] <;>
      nlinarith [hsq]
  have hpure : (DensityOp.pureState (nfPrepVec a) (nfPrepVec_norm a)).mat =
      (vecMulVec (nfPrepVecReal a) (nfPrepVecReal a)).map Complex.ofRealHom := by
    unfold nfPrepVec; exact pureState_mat_ofReal _ _
  rw [nfPostCharlie, DensityOp.conjUnitary_mat, hpure,
    cnotLab_conjTranspose, cnotLab, ← Matrix.map_mul, ← Matrix.map_mul, hreal]

lemma nfQuantumProb_false_eq (y outA b : Bool) :
    nfQuantumProb false y outA b =
      (1 / 4 : ℝ) * (1 + SOA.Bell.sgn outA * SOA.Bell.sgn b / Real.sqrt 2) := by
  have hrot : rotQubitPOVM y b =
      (SOA.Bell.specProj (SOA.Bell.sgn b) (if y then SOA.Bell.obsB1 else SOA.Bell.obsB0)).map
        Complex.ofRealHom := by
    cases y <;> rfl
  have hz : zQubitPOVM outA =
      (SOA.Bell.specProj (SOA.Bell.sgn outA) SOA.Bell.pauliZ).map Complex.ofRealHom := rfl
  simp only [nfQuantumProb, Bool.false_eq_true, ↓reduceIte, bornProb, POVM.kronecker,
    nfPostCharlie_mat_eq, hrot, hz, map_ofReal_kronecker, ← Matrix.map_mul, trace_re_map_ofReal]
  simp only [Fintype.sum_bool, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, nfPostMatReal, Matrix.kronecker_apply,
    Fin.isValue, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]
  cases y <;> cases outA <;> cases b <;>
    simp [SOA.Bell.specProj, SOA.Bell.obsB0, SOA.Bell.obsB1, SOA.Bell.pauliZ, SOA.Bell.sgn] <;>
    ring

lemma nfQuantumProb_true_eq (y outA b : Bool) :
    nfQuantumProb true y outA b =
      (1 / 4 : ℝ) *
        (1 + (if y then -1 else 1) * SOA.Bell.sgn outA * SOA.Bell.sgn b / Real.sqrt 2) := by
  have hrot : rotQubitPOVM y b =
      (SOA.Bell.specProj (SOA.Bell.sgn b) (if y then SOA.Bell.obsB1 else SOA.Bell.obsB0)).map
        Complex.ofRealHom := by
    cases y <;> rfl
  simp only [nfQuantumProb, ↓reduceIte, bornProb, nfPostCharlie, DensityOp.conjUnitary_mat]
  have hcancel :
      cnotLab * (DensityOp.pureState (nfPrepVec outA) (nfPrepVec_norm outA)).mat * cnotLabᴴ *
        (cnotLab * (rotQubitPOVM y b ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * cnotLabᴴ) =
      cnotLab * ((DensityOp.pureState (nfPrepVec outA) (nfPrepVec_norm outA)).mat *
        (cnotLab * cnotLab) * (rotQubitPOVM y b ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) * cnotLabᴴ := by
    rw [cnotLab_conjTranspose]; noncomm_ring
  have htr :
      (cnotLab * (DensityOp.pureState (nfPrepVec outA) (nfPrepVec_norm outA)).mat * cnotLabᴴ *
        (cnotLab * (rotQubitPOVM y b ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * cnotLabᴴ)).trace =
      ((DensityOp.pureState (nfPrepVec outA) (nfPrepVec_norm outA)).mat *
        (rotQubitPOVM y b ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace := by
    rw [hcancel, cnotLab_mul_self, mul_one, Matrix.trace_mul_comm (cnotLab * _) cnotLabᴴ,
      ← Matrix.mul_assoc, cnotLab_conjTranspose, cnotLab_mul_self, one_mul]
  have hpure : (DensityOp.pureState (nfPrepVec outA) (nfPrepVec_norm outA)).mat =
      (vecMulVec (nfPrepVecReal outA) (nfPrepVecReal outA)).map Complex.ofRealHom := by
    unfold nfPrepVec; exact pureState_mat_ofReal _ _
  rw [htr, hpure, hrot, ← map_ofReal_one (Fin 2), map_ofReal_kronecker,
    ← Matrix.map_mul, trace_re_map_ofReal]
  have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 = (2⁻¹ : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hsq3 : ((Real.sqrt 2)⁻¹) ^ 3 = (2⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ := by
    calc ((Real.sqrt 2)⁻¹) ^ 3 = ((Real.sqrt 2)⁻¹) ^ 2 * (Real.sqrt 2)⁻¹ := by ring
      _ = (2⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ := by rw [hsq2]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, vecMulVec_apply, nfPrepVecReal, Matrix.kronecker_apply, Matrix.one_apply,
    Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte]
  cases y <;> cases outA <;> cases b <;>
    (simp [SOA.Bell.specProj, SOA.Bell.obsB0, SOA.Bell.obsB1, SOA.Bell.sgn, div_eq_mul_inv];
     generalize (Real.sqrt 2)⁻¹ = s at hsq2 hsq3 ⊢;
     ring_nf;
     simp only [hsq2, hsq3];
     ring)

/-- **Exact Operational Equivalence (`℘(b | x = 0, y) = ℘(b | x = 1, y) = 1/2`)**: Bob's marginal
statistics are completely independent of whether superobserver Alice reads Charlie's memory
(`x = false`) or reverses `cnotLabᴴ` (`x = true`), verifying the operational premise of
Noncontextual Agency (`2502.02461`, eq. B1). -/
theorem nfQuantumProb_operational_equiv (y b : Bool) :
    ∑ outA, nfQuantumProb false y outA b = 1 / 2 ∧
      ∑ outA, nfQuantumProb true y outA b = 1 / 2 := by
  constructor
  · simp only [Fintype.sum_bool, nfQuantumProb_false_eq, SOA.Bell.sgn_true, SOA.Bell.sgn_false]
    ring
  · simp only [Fintype.sum_bool, nfQuantumProb_true_eq, SOA.Bell.sgn_true, SOA.Bell.sgn_false]
    ring

/-- **The 2-qubit single-friend protocol attains `chsh = 2√2`.** -/
theorem chsh_nfQuantumProb : SOA.Bell.chsh nfQuantumProb true true = 2 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have hcorr_f : ∀ y : Bool, SOA.Bell.corr nfQuantumProb false y = 1 / Real.sqrt 2 := fun y => by
    simp only [SOA.Bell.corr, Fintype.sum_bool, nfQuantumProb_false_eq, SOA.Bell.sgn_true,
      SOA.Bell.sgn_false]
    ring
  have hcorr_t : ∀ y : Bool,
      SOA.Bell.corr nfQuantumProb true y = (if y then -1 else 1) / Real.sqrt 2 := fun y => by
    cases y <;>
      simp only [SOA.Bell.corr, Fintype.sum_bool, nfQuantumProb_true_eq, SOA.Bell.sgn_true,
        SOA.Bell.sgn_false, ↓reduceIte, Bool.false_eq_true] <;>
      ring
  simp only [SOA.Bell.chsh, SOA.Bell.chshSign, Fintype.sum_bool, hcorr_f, hcorr_t]
  norm_num
  field_simp
  linarith

/-- **Single-Friend Noncontextual Friendliness No-Go Theorem (Walleghem & Catani 2026, Theorem 2)**:
with a *single* internal observer Charlie on `ℂ² ⊗ ℂ²`, quantum mechanics satisfies exact
operational equivalence of `x = 0` and `x = 1` yet achieves `chsh = 2√2 > 2`, refuting
`NoncontextualFriendliness`. -/
theorem quantum_violates_noncontextualFriendliness :
    SOA.Bell.IsBehaviour nfQuantumProb ∧
      (∀ y b, ∑ outA, nfQuantumProb false y outA b = ∑ outA, nfQuantumProb true y outA b) ∧
      SOA.Bell.chsh nfQuantumProb true true = 2 * Real.sqrt 2 ∧
      ¬ NoncontextualFriendliness nfQuantumProb := by
  refine ⟨nfQuantumProb_isBehaviour,
    fun y b => by obtain ⟨h0, h1⟩ := nfQuantumProb_operational_equiv y b; linarith,
    chsh_nfQuantumProb, fun hNF => ?_⟩
  have hle := le_of_abs_le (noncontextualFriendliness_chsh_le_two hNF true true)
  rw [chsh_nfQuantumProb] at hle
  have : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

end NoncontextualFriendliness

end SOA.Quantum

#print axioms SOA.Quantum.LFModel.subtable_isGlobalJoint
#print axioms SOA.Quantum.localFriendliness_subtable_chsh_le_two
#print axioms SOA.Quantum.isBellLocal_implies_localFriendliness
#print axioms SOA.Quantum.localFriendliness22_iff_isLocal
#print axioms SOA.Quantum.strict_hierarchy_localFriendliness
#print axioms SOA.Quantum.exists_lfModel22_not_factorisable
#print axioms SOA.Quantum.chsh_ewfsQuantumProb
#print axioms SOA.Quantum.quantum_violates_localFriendliness
#print axioms SOA.Quantum.noncontextualFriendliness_chsh_le_two
#print axioms SOA.Quantum.nfQuantumProb_operational_equiv
#print axioms SOA.Quantum.quantum_violates_noncontextualFriendliness
