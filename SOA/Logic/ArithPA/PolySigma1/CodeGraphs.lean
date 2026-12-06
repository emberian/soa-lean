import SOA.Logic.ArithPA.PolySigma1.BnumCode

set_option autoImplicit false

/-!
# `Σ₁` graphs of the numeral coder and the base-32 scanner

`bnumCodeSemi` and `base32Semi` are explicit `∃ c d L, Δ₀` Gödel-`β` trace verifiers. In every model
of `𝗜𝚺₁` they define the internal functions `bnumCodeV`, `bnumPowV` (code and length power of a
binary numeral) and `base32DualV`, `base32PowV` (dual code and length power of a token string).
Both are computable terms with `sigRank ≤ 1` and `piRank ≤ 2`.

The file also collects the helpers they are built from: rank bounds for connectives and
substitution, evaluation lemmas, `forallBeta`, and Gödel-`β` table constructions.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ### 1. Model helpers (`crt_beta_of_rel`, `crt_beta_listV`, `wrapParams`, `forallBeta`) -/

section ArithHelpers

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

lemma bpRanks_wrapParams3 {θ : ArithmeticSemisentence 3}
    (h : sigRank θ ≤ 1 ∧ piRank θ ≤ 2) :
    sigRank (wrapParams3 θ) ≤ 1 ∧ piRank (wrapParams3 θ) ≤ 2 := by
  have heq1 : bpRanks (“#2 = #3” : ArithmeticSemisentence 6) = (0, 0) := rfl
  have heq2 : bpRanks (“#1 = #4” : ArithmeticSemisentence 6) = (0, 0) := rfl
  have heq3 : bpRanks (“#0 = #5” : ArithmeticSemisentence 6) = (0, 0) := rfl
  simp only [wrapParams3, sigRank, piRank] at h ⊢
  change (bpRanks (∃¹ (∃¹ (∃¹ ((“#2 = #3” : ArithmeticSemisentence 6) ⋏
    (“#1 = #4” : ArithmeticSemisentence 6) ⋏
    (“#0 = #5” : ArithmeticSemisentence 6) ⋏
    (Rew.subst ![#2, #1, #0] ▹ θ)))))).1 ≤ 1 ∧
    (bpRanks (∃¹ (∃¹ (∃¹ ((“#2 = #3” : ArithmeticSemisentence 6) ⋏
    (“#1 = #4” : ArithmeticSemisentence 6) ⋏
    (“#0 = #5” : ArithmeticSemisentence 6) ⋏
    (Rew.subst ![#2, #1, #0] ▹ θ)))))).2 ≤ 2
  dsimp only [bpRanks]
  simp only [heq1, heq2, heq3, bpRanks_rew]
  split_ifs <;> omega

lemma bpRanks_exs_le {ξ : Type*} {n : ℕ} {φ : ArithmeticSemiformula ξ (n + 1)} {k : ℕ}
    (hk : 1 ≤ k) (h : sigRank φ ≤ k) :
    sigRank (∃¹ φ) ≤ k ∧ piRank (∃¹ φ) ≤ k + 1 := by
  simp only [sigRank, piRank] at h ⊢
  dsimp only [bpRanks]
  split_ifs <;> omega

lemma bpRanks_all_le {ξ : Type*} {n : ℕ} {φ : ArithmeticSemiformula ξ (n + 1)} {k : ℕ}
    (hk : 1 ≤ k) (h : piRank φ ≤ k) :
    sigRank (∀¹ φ) ≤ k + 1 ∧ piRank (∀¹ φ) ≤ k := by
  simp only [sigRank, piRank] at h ⊢
  dsimp only [bpRanks]
  split_ifs <;> omega

lemma bpRanks_and_le {ξ : Type*} {n : ℕ} {φ ψ : ArithmeticSemiformula ξ n} {s p : ℕ}
    (h1 : sigRank φ ≤ s ∧ piRank φ ≤ p) (h2 : sigRank ψ ≤ s ∧ piRank ψ ≤ p) :
    sigRank (φ ⋏ ψ) ≤ s ∧ piRank (φ ⋏ ψ) ≤ p := by
  simp only [sigRank, piRank, bpRanks] at h1 h2 ⊢
  omega

lemma bpRanks_or_le {ξ : Type*} {n : ℕ} {φ ψ : ArithmeticSemiformula ξ n} {s p : ℕ}
    (h1 : sigRank φ ≤ s ∧ piRank φ ≤ p) (h2 : sigRank ψ ≤ s ∧ piRank ψ ≤ p) :
    sigRank (φ ⋎ ψ) ≤ s ∧ piRank (φ ⋎ ψ) ≤ p := by
  simp only [sigRank, piRank, bpRanks] at h1 h2 ⊢
  omega

lemma bpRanks_imp_le {ξ : Type*} {n : ℕ} {φ ψ : ArithmeticSemiformula ξ n} {s p : ℕ}
    (h1 : piRank φ ≤ s ∧ sigRank φ ≤ p) (h2 : sigRank ψ ≤ s ∧ piRank ψ ≤ p) :
    sigRank (φ 🡒 ψ) ≤ s ∧ piRank (φ 🡒 ψ) ≤ p := by
  change sigRank (∼φ ⋎ ψ) ≤ s ∧ piRank (∼φ ⋎ ψ) ≤ p
  refine bpRanks_or_le ?_ h2
  simpa [sigRank, piRank, bpRanks_neg] using h1

/-- Pure `Δ₀` relational formula checking `BetaRel c d idx u`. -/
def betaRelD0 {m : ℕ} (c d idx u : ArithTerm m) : SmallD0 m :=
  let c' := Rew.bShift c
  let d' := Rew.bShift d
  let idx' := Rew.bShift idx
  let u' := Rew.bShift u
  let modTerm := tAdd tOne (tMul (tAdd idx' tOne) d')
  .bex (tAdd c tOne) (.and (.eq c' (tAdd (tMul #0 modTerm) u')) (.lt u' modTerm))

lemma eval_betaRelD0 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    {m : ℕ} (c d idx u : ArithTerm m) (e : Fin m → V) :
    V ⊧/e (betaRelD0 c d idx u).toForm ↔
      BetaRel (c.valb e) (d.valb e) (idx.valb e) (u.valb e) := by
  simp only [betaRelD0, SmallD0.eval_bex, SmallD0.eval_and, SmallD0.eval_eq, SmallD0.eval_lt,
    tAdd_valb, tMul_valb, tOne_valb, valb_bShift, valb_bvar, Matrix.cons_val_zero,
    lt_succ_iff_le, BetaRel]

/-- Universal Gödel-`β` binding: `∀ u < c + 1, BetaRel c d idx u → body(u)`.
Equivalent to `body(beta c d idx)` in `𝗜𝚺₀`, while preserving `piRank ≤ k` (for `k ≥ 1`)! -/
def forallBeta {n : ℕ} (c d idx : ArithTerm n) (body : ArithmeticSemisentence (n + 1)) :
    ArithmeticSemisentence n :=
  let c' := Rew.bShift c
  let d' := Rew.bShift d
  let idx' := Rew.bShift idx
  ∀¹ ((.nrel (arity := 2) Language.ORing.Rel.lt ![#0, tAdd c' tOne]) ⋎
    ((∼ (betaRelD0 c' d' idx' #0).toForm) ⋎ body))

lemma eval_forallBeta {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    {n : ℕ} (c d idx : ArithTerm n) (body : ArithmeticSemisentence (n + 1)) (e : Fin n → V) :
    V ⊧/e (forallBeta c d idx body) ↔
      V ⊧/(beta (c.valb e) (d.valb e) (idx.valb e) :> e) body := by
  simp only [forallBeta, Semiformula.Evalb, Semiformula.eval_all,
    LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg]
  change (∀ u : V, (¬ u < (tAdd (Rew.bShift c) tOne).valb (u :> e)) ∨
      (¬ V ⊧/(u :> e) (betaRelD0 (Rew.bShift c) (Rew.bShift d) (Rew.bShift idx) #0).toForm) ∨
      V ⊧/(u :> e) body) ↔ _
  simp only [eval_betaRelD0, tAdd_valb, tOne_valb, valb_bShift, valb_bvar,
    Matrix.cons_val_zero, lt_succ_iff_le]
  constructor
  · intro h
    have hrel : BetaRel (c.valb e) (d.valb e) (idx.valb e)
        (beta (c.valb e) (d.valb e) (idx.valb e)) :=
      (BetaRel_iff_eq_beta _ _ _ _).mpr rfl
    have hle : beta (c.valb e) (d.valb e) (idx.valb e) ≤ c.valb e := by
      rcases hrel with ⟨q, _, heq, _⟩
      conv_rhs => rw [heq]
      exact le_add_self
    rcases h (beta (c.valb e) (d.valb e) (idx.valb e)) with h1 | h2 | h3
    · exact absurd hle h1
    · exact absurd hrel h2
    · exact h3
  · intro hbody u
    by_cases hrel : BetaRel (c.valb e) (d.valb e) (idx.valb e) u
    · right; right
      have hu : u = beta (c.valb e) (d.valb e) (idx.valb e) :=
        (BetaRel_iff_eq_beta _ _ _ _).mp hrel
      rwa [hu]
    · right; left; exact hrel

lemma bpRanks_forallBeta {n : ℕ} (c d idx : ArithTerm n)
    {body : ArithmeticSemisentence (n + 1)} {k : ℕ} (hk : 1 ≤ k) (h : piRank body ≤ k) :
    sigRank (forallBeta c d idx body) ≤ k + 1 ∧ piRank (forallBeta c d idx body) ≤ k := by
  have hd : bpRanks (∼ (betaRelD0 (Rew.bShift c) (Rew.bShift d) (Rew.bShift idx) #0).toForm) =
      (0, 0) := by
    rw [bpRanks_neg, (bpRanks_zero_iff_isDelta0 _).mpr (SmallD0.isDelta0_toForm _)]
  refine bpRanks_all_le hk ?_
  simp only [piRank, bpRanks, hd] at h ⊢
  omega

/-- Generic `crt_beta_exists` packaging for any total bounded `Σ₁`-definable relation in `𝗜𝚺₁`. -/
lemma crt_beta_of_rel {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {L M : V} {R : V → V → Prop}
    (hR : 𝚺ᴬ₁-Relation R)
    (htot : ∀ i < L, ∃ y, R i y)
    (hbd : ∀ i < L, ∀ y, R i y → y ≤ M) :
    ∃ c d : V,
      (∀ i < L, R i (beta c d i)) ∧
      ‖d‖ ≤ L * ‖L‖ + ‖M‖ + 3 ∧
      ‖c‖ ≤ L * (‖L‖ + ‖d‖ + 3) + 1 := by
  obtain ⟨s, hs, hlh, hmem⟩ := sigmaOne_skolem_seq hR (l := L) htot
  have hzn : ∀ i < L, R i (znth s i) := fun i hi =>
    hmem i (znth s i) (hs.znth (by rw [hlh]; exact hi))
  have hbound : ∀ i < L, znth s i ≤ M := fun i hi => hbd i hi (znth s i) (hzn i hi)
  obtain ⟨c, d, hbeta, hlen_d, hlen_c⟩ := crt_beta_exists hs hlh hbound
  refine ⟨c, d, fun i hi => ?_, hlen_d, hlen_c⟩
  rw [hbeta i hi]
  exact hzn i hi

/-- Pack any concrete finite `List V` into a Gödel-`β` pair `(c, d)` in any model of `𝗜𝚺₁`. -/
lemma crt_beta_listV {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (xs : List V) :
    ∃ c d : V, ∀ (i : ℕ) (hi : i < xs.length), beta c d (i : V) = xs[i] := by
  let v : Fin xs.length → V := fun i => xs[i]
  let s : V := vecToSeq v
  have hs : Seq s := vecToSeq_seq v
  have hlh : lh s = (xs.length : V) := by simp [s]
  have hbound : ∀ idx < (xs.length : V), znth s idx ≤ s := fun idx hidx =>
    le_of_lt (lt_of_mem_rng (hs.znth (by rw [hlh]; exact hidx)))
  obtain ⟨c, d, hbeta, _, _⟩ := crt_beta_exists hs hlh hbound
  refine ⟨c, d, fun i hi => ?_⟩
  have hltV : (i : V) < (xs.length : V) := by exact_mod_cast hi
  have hmem : pair (i : V) xs[i] ∈ s := by
    simpa [s, v] using mem_vectoSeq (V := V) v ⟨i, hi⟩
  have hzn : znth s (i : V) = xs[i] := hs.znth_eq_of_mem hmem
  exact (hbeta (i : V) hltV).trans hzn

/-- Prepend three elements `(x₀, x₁, x₂)` to an existing Gödel-`β` sequence of length `3 * (L + 1)`
in any model `V` of `𝗜𝚺₁`. -/
lemma crt_beta_prepend3 {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (c₀ d₀ L x₀ x₁ x₂ : V) :
    ∃ c d : V,
      beta c d 0 = x₀ ∧ beta c d 1 = x₁ ∧ beta c d 2 = x₂ ∧
      ∀ idx < 3 * (L + 1), beta c d (idx + 3) = beta c₀ d₀ idx := by
  let R : V → V → Prop := fun idx y =>
    (idx = 0 ∧ y = x₀) ∨ (idx = 1 ∧ y = x₁) ∨ (idx = 2 ∧ y = x₂) ∨
    (3 ≤ idx ∧ y = beta c₀ d₀ (idx - 3))
  have hR : 𝚺ᴬ₁-Relation R := by
    unfold R; definability
  set M : V := x₀ + x₁ + x₂ + c₀
  have htot : ∀ idx < 3 * (L + 1) + 3, ∃ y, R idx y := by
    intro idx _
    by_cases h0 : idx = 0
    · exact ⟨x₀, Or.inl ⟨h0, rfl⟩⟩
    · by_cases h1 : idx = 1
      · exact ⟨x₁, Or.inr (Or.inl ⟨h1, rfl⟩)⟩
      · by_cases h2 : idx = 2
        · exact ⟨x₂, Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩))⟩
        · have h3 : (3 : V) ≤ idx := by
            have hge1 : (1 : V) ≤ idx := pos_iff_one_le.mp (pos_iff_ne_zero.mpr h0)
            have hge2 : (2 : V) ≤ idx := by
              rcases lt_or_eq_of_le hge1 with hgt | heq
              · rw [← one_add_one_eq_two]; exact lt_iff_succ_le.mp hgt
              · exact absurd heq.symm h1
            rcases lt_or_eq_of_le hge2 with hgt | heq
            · rw [← two_add_one_eq_three]; exact lt_iff_succ_le.mp hgt
            · exact absurd heq.symm h2
          exact ⟨beta c₀ d₀ (idx - 3), Or.inr (Or.inr (Or.inr ⟨h3, rfl⟩))⟩
  have hbd : ∀ idx < 3 * (L + 1) + 3, ∀ y, R idx y → y ≤ M := by
    intro idx _ y hy
    rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact le_trans le_self_add (le_trans le_self_add le_self_add)
    · exact le_trans le_add_self (le_trans le_self_add le_self_add)
    · exact le_trans le_add_self le_self_add
    · have hble : beta c₀ d₀ (idx - 3) ≤ c₀ := by
        have hrel := (BetaRel_iff_eq_beta c₀ d₀ (idx - 3) _).mpr rfl
        rcases hrel with ⟨q, _, heq, _⟩
        conv_rhs => rw [heq]
        exact le_add_self
      exact le_trans hble le_add_self
  obtain ⟨c, d, hbeta, _, _⟩ := crt_beta_of_rel hR htot hbd
  refine ⟨c, d, ?_, ?_, ?_, ?_⟩
  · have h := hbeta 0 (lt_of_lt_of_le (by norm_num : (0 : V) < 3) le_add_self)
    rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
  · have h := hbeta 1 (lt_of_lt_of_le (by norm_num : (1 : V) < 3) le_add_self)
    rcases h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h (by norm_num)
    · exact h
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
  · have h := hbeta 2 (lt_of_lt_of_le (by norm_num : (2 : V) < 3) le_add_self)
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact h
    · exact absurd h (by norm_num)
  · intro idx hidx
    have hlt : idx + 3 < 3 * (L + 1) + 3 := by simpa using hidx
    have h := hbeta (idx + 3) hlt
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : V) < 3) le_add_self))
    · exact absurd h (ne_of_gt (lt_of_lt_of_le (by norm_num : (1 : V) < 3) le_add_self))
    · exact absurd h (ne_of_gt (lt_of_lt_of_le (by norm_num : (2 : V) < 3) le_add_self))
    · simpa using h

end ArithHelpers

/-! ### 2. Evaluation helpers -/

section EvalHelpers

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V]

/-- Evaluation of a substitution instance of a semisentence. -/
lemma evalb_subst {k n : ℕ} (φ : ArithmeticSemisentence k) (v : Fin k → ArithTerm n)
    (e : Fin n → V) :
    V ⊧/e (Semiformula.subst φ v) ↔ V ⊧/(fun i => (v i).valb e) φ := by
  change V ⊧/e (Rew.subst v ▹ φ) ↔ _
  simp [Semiformula.Evalb, Semiformula.eval_rew, Semiterm.valb, Function.comp_def]

lemma evalb_subst2 {n : ℕ} (φ : ArithmeticSemisentence 2) (t₀ t₁ : ArithTerm n) (e : Fin n → V) :
    V ⊧/e (Semiformula.subst φ ![t₀, t₁]) ↔ V ⊧/![t₀.valb e, t₁.valb e] φ := by
  rw [evalb_subst]
  have : (fun i : Fin 2 => (![t₀, t₁] i).valb e) = ![t₀.valb e, t₁.valb e] := by
    funext i; fin_cases i <;> rfl
  rw [this]

lemma evalb_subst3 {n : ℕ} (φ : ArithmeticSemisentence 3) (t₀ t₁ t₂ : ArithTerm n)
    (e : Fin n → V) :
    V ⊧/e (Semiformula.subst φ ![t₀, t₁, t₂]) ↔ V ⊧/![t₀.valb e, t₁.valb e, t₂.valb e] φ := by
  rw [evalb_subst]
  have : (fun i : Fin 3 => (![t₀, t₁, t₂] i).valb e) = ![t₀.valb e, t₁.valb e, t₂.valb e] := by
    funext i; fin_cases i <;> rfl
  rw [this]

lemma bpRanks_subst {k n : ℕ} (φ : ArithmeticSemisentence k) (v : Fin k → ArithTerm n) :
    bpRanks (Semiformula.subst φ v) = bpRanks φ :=
  bpRanks_rew _ φ

/-- A `Σ₁` semisentence defines a `𝚺₁` predicate. -/
lemma sigma1_pred_definable (ψ : ArithmeticSemisentence 1) (h : sigRank ψ ≤ 1) :
    𝚺ᴬ₁-Predicate (fun x : V => V ⊧/![x] ψ) :=
  ⟨.mkSigma (Rew.emb ▹ ψ) (by simpa using hierarchy_sigma1_of_sigRank_le_one ψ h), by
    intro v
    have hv : ![v 0] = v := by funext i; fin_cases i; rfl
    simp [hv]⟩

lemma evalb_and {n : ℕ} (φ ψ : ArithmeticSemisentence n) (e : Fin n → V) :
    V ⊧/e (φ ⋏ ψ) ↔ V ⊧/e φ ∧ V ⊧/e ψ := by simp [Semiformula.Evalb]

lemma evalb_or {n : ℕ} (φ ψ : ArithmeticSemisentence n) (e : Fin n → V) :
    V ⊧/e (φ ⋎ ψ) ↔ V ⊧/e φ ∨ V ⊧/e ψ := by simp [Semiformula.Evalb]

lemma evalb_neg {n : ℕ} (φ : ArithmeticSemisentence n) (e : Fin n → V) :
    V ⊧/e (∼φ) ↔ ¬ V ⊧/e φ := by simp [Semiformula.Evalb]

lemma evalb_ex {n : ℕ} (φ : ArithmeticSemisentence (n + 1)) (e : Fin n → V) :
    V ⊧/e (∃¹ φ) ↔ ∃ x, V ⊧/(x :> e) φ := by simp [Semiformula.Evalb]

lemma evalb_all {n : ℕ} (φ : ArithmeticSemisentence (n + 1)) (e : Fin n → V) :
    V ⊧/e (∀¹ φ) ↔ ∀ x, V ⊧/(x :> e) φ := by simp [Semiformula.Evalb]

lemma evalb_subst4 {n : ℕ} (φ : ArithmeticSemisentence 4) (t₀ t₁ t₂ t₃ : ArithTerm n)
    (e : Fin n → V) :
    V ⊧/e (Semiformula.subst φ ![t₀, t₁, t₂, t₃]) ↔
      V ⊧/![t₀.valb e, t₁.valb e, t₂.valb e, t₃.valb e] φ := by
  rw [evalb_subst]
  have : (fun i : Fin 4 => (![t₀, t₁, t₂, t₃] i).valb e) =
      ![t₀.valb e, t₁.valb e, t₂.valb e, t₃.valb e] := by
    funext i; fin_cases i <;> rfl
  rw [this]

lemma evalb_subst5 {n : ℕ} (φ : ArithmeticSemisentence 5) (t₀ t₁ t₂ t₃ t₄ : ArithTerm n)
    (e : Fin n → V) :
    V ⊧/e (Semiformula.subst φ ![t₀, t₁, t₂, t₃, t₄]) ↔
      V ⊧/![t₀.valb e, t₁.valb e, t₂.valb e, t₃.valb e, t₄.valb e] φ := by
  rw [evalb_subst]
  have : (fun i : Fin 5 => (![t₀, t₁, t₂, t₃, t₄] i).valb e) =
      ![t₀.valb e, t₁.valb e, t₂.valb e, t₃.valb e, t₄.valb e] := by
    funext i; fin_cases i <;> rfl
  rw [this]

lemma evalb_imp {n : ℕ} (φ ψ : ArithmeticSemisentence n)
    (e : Fin n → V) : V ⊧/e (φ 🡒 ψ) ↔ (V ⊧/e φ → V ⊧/e ψ) := by simp [Semiformula.Evalb]

end EvalHelpers

/-! ### 3. The two graphs

`bnumCodeSemi` and `base32Semi` are `∃ c d L, Δ₀` Gödel-`β` trace verifiers whose meaning in every
model of `𝗜𝚺₁` is the internal functions `bnumCodeV`, `bnumPowV`, `base32DualV`, `base32PowV`. -/

section CodeGraphs

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma lt_two_cases {r : V} (h : r < 2) : r = 0 ∨ r = 1 :=
  le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp h)

lemma beta_le_left (c d i : V) : beta c d i ≤ c := by simp [beta]

/-- Extend a Gödel-`β` table by one entry. -/
lemma crt_beta_snoc (c₀ d₀ len x : V) :
    ∃ c d : V, (∀ i < len, beta c d i = beta c₀ d₀ i) ∧ beta c d len = x := by
  let R : V → V → Prop := fun i y => (i < len ∧ y = beta c₀ d₀ i) ∨ (len ≤ i ∧ y = x)
  have hR : 𝚺ᴬ₁-Relation R := by unfold R; definability
  obtain ⟨c, d, h, _, _⟩ := crt_beta_of_rel (L := len + 1) (M := c₀ + x) hR
    (fun i _ => (lt_or_ge i len).elim (fun hi => ⟨_, Or.inl ⟨hi, rfl⟩⟩)
      (fun hi => ⟨x, Or.inr ⟨hi, rfl⟩⟩))
    (fun i _ y hy => by
      rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact le_trans (beta_le_left _ _ _) le_self_add
      · exact le_add_self)
  refine ⟨c, d, fun i hi => ?_, ?_⟩
  · rcases h i (lt_of_lt_of_le hi le_self_add) with ⟨_, e⟩ | ⟨hle, _⟩
    · exact e
    · exact absurd hi (not_lt.mpr hle)
  · rcases h len (lt_add_of_pos_right len one_pos) with ⟨hlt, _⟩ | ⟨_, e⟩
    · exact absurd hlt (_root_.lt_irrefl _)
    · exact e

/-- Extend a three-column Gödel-`β` table of `L + 1` rows by one row. -/
lemma crt_beta_snoc_row (c₀ d₀ L x₀ x₁ x₂ : V) :
    ∃ c d : V,
      (∀ i ≤ L, beta c d (3 * i) = beta c₀ d₀ (3 * i) ∧
        beta c d (3 * i + 1) = beta c₀ d₀ (3 * i + 1) ∧
        beta c d (3 * i + 2) = beta c₀ d₀ (3 * i + 2)) ∧
      beta c d (3 * (L + 1)) = x₀ ∧ beta c d (3 * (L + 1) + 1) = x₁ ∧
      beta c d (3 * (L + 1) + 2) = x₂ := by
  obtain ⟨c₁, d₁, h₁, e₁⟩ := crt_beta_snoc c₀ d₀ (3 * (L + 1)) x₀
  obtain ⟨c₂, d₂, h₂, e₂⟩ := crt_beta_snoc c₁ d₁ (3 * (L + 1) + 1) x₁
  obtain ⟨c, d, h₃, e₃⟩ := crt_beta_snoc c₂ d₂ (3 * (L + 1) + 1 + 1) x₂
  have l01 : 3 * (L + 1) < 3 * (L + 1) + 1 := lt_add_of_pos_right _ one_pos
  have l12 : 3 * (L + 1) + 1 < 3 * (L + 1) + 1 + 1 := lt_add_of_pos_right _ one_pos
  have hall : ∀ j < 3 * (L + 1), beta c d j = beta c₀ d₀ j := fun j hj => by
    rw [h₃ j (lt_trans (lt_trans hj l01) l12), h₂ j (lt_trans hj l01), h₁ j hj]
  refine ⟨c, d, fun i hi => ?_, ?_, ?_, ?_⟩
  · have h3 : 3 * i + 3 ≤ 3 * (L + 1) := by
      calc 3 * i + 3 = 3 * (i + 1) := by ring
        _ ≤ 3 * (L + 1) := mul_le_mul_left (add_le_add hi (le_refl 1))
    exact ⟨hall _ (lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num)) h3),
      hall _ (lt_of_lt_of_le (add_lt_add_of_le_of_lt (le_refl _) (by norm_num)) h3),
      hall _ (lt_of_lt_of_le (add_lt_add_of_le_of_lt (le_refl _) (by norm_num)) h3)⟩
  · rw [h₃ _ (lt_trans l01 l12), h₂ _ l01, e₁]
  · rw [h₃ _ l12, e₂]
  · rw [show 3 * (L + 1) + 2 = 3 * (L + 1) + 1 + 1 by ring, e₃]

/-! #### 3.1 Binary-numeral code -/

/-- Step `i ↦ i + 1` of the numeral-code trace (`#0 = i, #1 = c, #2 = d`). -/
def bnumStepD0 : SmallD0 7 :=
  SmallD0.letBeta #1 #2 (tMul (tNum 3) #0) <|
  SmallD0.letBeta #2 #3 (tAdd (tMul (tNum 3) #1) tOne) <|
  SmallD0.letBeta #3 #4 (tAdd (tMul (tNum 3) #2) (tNum 2)) <|
  SmallD0.letBeta #4 #5 (tMul (tNum 3) (tAdd #3 tOne)) <|
  SmallD0.letBeta #5 #6 (tAdd (tMul (tNum 3) (tAdd #4 tOne)) tOne) <|
  SmallD0.letBeta #6 #7 (tAdd (tMul (tNum 3) (tAdd #5 tOne)) (tNum 2)) <|
  -- `#0 = p₁, #1 = c₁, #2 = m₁, #3 = p₀, #4 = c₀, #5 = m₀`
  SmallD0.and (.lt tZero #5) <|
    SmallD0.or
      (SmallD0.conj [
        .eq #2 (tMul (tNum 2) #5),
        .eq #1 (tAdd (tNum 67684) (tMul (tNum 1048576) #4)),
        .eq #0 (tMul (tNum 1048576) #3)])
      (SmallD0.conj [
        .eq #2 (tAdd (tMul (tNum 2) #5) tOne),
        .eq #1 (tAdd (tNum 2165891) (tMul (tNum 33554432) (tAdd #4 (tMul #3 (tNum 2))))),
        .eq #0 (tMul (tNum 1073741824) #3)])

/-- Numeral-code trace verifier: `#0 = c, #1 = d, #2 = L, #3 = n, #4 = code, #5 = pw`.
Row `i` holds `(mᵢ, termCode (bnum mᵢ), 32 ^ |bnum mᵢ|)`; `m₀ ∈ {0, 1}`, `mᵢ₊₁ ∈ {2mᵢ, 2mᵢ + 1}`. -/
def bnumCodeBodyAST : SmallD0 6 :=
  SmallD0.conj [
    SmallD0.letBeta #0 #1 tZero <| SmallD0.letBeta #1 #2 tOne <|
      SmallD0.letBeta #2 #3 (tNum 2) <|
        SmallD0.or
          (SmallD0.conj [.eq #2 tZero, .eq #1 tOne, .eq #0 (tNum 32)])
          (SmallD0.conj [.eq #2 tOne, .eq #1 (tNum 2), .eq #0 (tNum 32)]),
    SmallD0.letBeta #0 #1 (tMul (tNum 3) #2) (.eq #0 #4),
    SmallD0.letBeta #0 #1 (tAdd (tMul (tNum 3) #2) tOne) (.eq #0 #5),
    SmallD0.letBeta #0 #1 (tAdd (tMul (tNum 3) #2) (tNum 2)) (.eq #0 #6),
    .ballSmall #2 bnumStepD0]

theorem bnumCodeBodyAST_noNestedBall : bnumCodeBodyAST.noNestedBall = true := rfl

/-- `Σ₁` graph of `n ↦ (bnumCodeV n, bnumPowV n)`; parameters `(n, code, pw)`. -/
def bnumCodeSemi : ArithmeticSemisentence 3 :=
  wrapParams3 (∃¹ (∃¹ (∃¹ bnumCodeBodyAST.toForm)))

/-- Semantic content of `bnumCodeBodyAST`. -/
def BnumTraceV (c d L n code pw : V) : Prop :=
  (beta c d 0 = 0 ∧ beta c d 1 = 1 ∧ beta c d 2 = 32 ∨
    beta c d 0 = 1 ∧ beta c d 1 = 2 ∧ beta c d 2 = 32) ∧
  beta c d (3 * L) = n ∧
  beta c d (3 * L + 1) = code ∧
  beta c d (3 * L + 2) = pw ∧
  ∀ i < L, 0 < beta c d (3 * i) ∧
    (beta c d (3 * (i + 1)) = 2 * beta c d (3 * i) ∧
      beta c d (3 * (i + 1) + 1) = 67684 + 1048576 * beta c d (3 * i + 1) ∧
      beta c d (3 * (i + 1) + 2) = 1048576 * beta c d (3 * i + 2) ∨
     beta c d (3 * (i + 1)) = 2 * beta c d (3 * i) + 1 ∧
      beta c d (3 * (i + 1) + 1) =
        2165891 + 33554432 * (beta c d (3 * i + 1) + beta c d (3 * i + 2) * 2) ∧
      beta c d (3 * (i + 1) + 2) = 1073741824 * beta c d (3 * i + 2))

lemma bnumCodeBodyAST_eval (c d L n code pw : V) :
    V ⊧/![c, d, L, n, code, pw] bnumCodeBodyAST.toForm ↔ BnumTraceV c d L n code pw := by
  simp only [bnumCodeBodyAST, bnumStepD0, SmallD0.conj, SmallD0.eval_and, SmallD0.eval_or,
    SmallD0.eval_letBeta, SmallD0.eval_eq, SmallD0.eval_lt, SmallD0.eval_ballSmall,
    tZero_valb, tOne_valb, tNum_valb, tAdd_valb, tMul_valb, valb_bvar,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat, BnumTraceV]

lemma bnumCodeSemi_eval_trace (n code pw : V) :
    V ⊧/![n, code, pw] bnumCodeSemi ↔ ∃ c d L, BnumTraceV c d L n code pw := by
  rw [bnumCodeSemi, eval_wrapParams3]
  simp only [Semiformula.Evalb, Semiformula.eval_ex]
  have hv : ∀ c d L : V, (c :> d :> L :> ![n, code, pw]) = ![c, d, L, n, code, pw] := by
    intro c d L; funext i; fin_cases i <;> rfl
  constructor
  · rintro ⟨L, d, c, h⟩
    rw [hv] at h
    exact ⟨c, d, L, (bnumCodeBodyAST_eval c d L n code pw).mp h⟩
  · rintro ⟨c, d, L, h⟩
    exact ⟨L, d, c, by rw [hv]; exact (bnumCodeBodyAST_eval c d L n code pw).mpr h⟩

theorem bpRanks_bnumCodeSemi : sigRank bnumCodeSemi ≤ 1 ∧ piRank bnumCodeSemi ≤ 2 := by
  refine bpRanks_wrapParams3 ?_
  have h0 : bpRanks bnumCodeBodyAST.toForm = (0, 0) :=
    (bpRanks_zero_iff_isDelta0 _).mpr (SmallD0.isDelta0_toForm _)
  simp only [sigRank, piRank]
  dsimp only [bpRanks]
  simp only [h0]
  split_ifs <;> omega

attribute [irreducible] bnumCodeSemi

/-- Every row of a numeral-code trace holds the code and length power of its numeral. -/
lemma BnumTraceV.rows {c d L n code pw : V} (h : BnumTraceV c d L n code pw) :
    ∀ i : V, i ≤ L →
      beta c d (3 * i + 1) = bnumCodeV (beta c d (3 * i)) ∧
      beta c d (3 * i + 2) = bnumPowV (beta c d (3 * i)) := by
  intro i
  induction i using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero =>
    intro _
    rcases h.1 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [h0, h1, h2]
  | succ i ih =>
    intro hle
    have hi : i < L := lt_iff_succ_le.mpr hle
    obtain ⟨ihc, ihp⟩ := ih (le_of_lt hi)
    obtain ⟨hpos, hst⟩ := h.2.2.2.2 i hi
    rcases hst with ⟨hm, hc, hp⟩ | ⟨hm, hc, hp⟩
    · rw [hm, hc, hp, ihc, ihp, bnumCodeV_even hpos, bnumPowV_even hpos]
      constructor <;> ring
    · rw [hm, hc, hp, ihc, ihp, bnumCodeV_odd hpos, bnumPowV_odd hpos]
      constructor <;> ring

lemma BnumTraceV.sound {c d L n code pw : V} (h : BnumTraceV c d L n code pw) :
    code = bnumCodeV n ∧ pw = bnumPowV n := by
  have hL := h.rows L (le_refl L)
  rw [h.2.1, h.2.2.1, h.2.2.2.1] at hL
  exact hL

lemma bnumTraceV_exists (n : V) : ∃ c d L, BnumTraceV c d L n (bnumCodeV n) (bnumPowV n) := by
  suffices h : ∀ n : V, V ⊧/![n] (∃¹ (∃¹ (Semiformula.subst bnumCodeSemi ![#2, #1, #0]))) by
    have hn := h n
    simp only [Semiformula.Evalb, Semiformula.eval_ex] at hn
    obtain ⟨code, pw, hn⟩ := hn
    have hn' : V ⊧/![n, code, pw] bnumCodeSemi := by
      have := (evalb_subst3 bnumCodeSemi #2 #1 #0 (pw :> code :> ![n])).mp hn
      simpa using this
    obtain ⟨c, d, L, ht⟩ := (bnumCodeSemi_eval_trace n code pw).mp hn'
    obtain ⟨rfl, rfl⟩ := ht.sound
    exact ⟨c, d, L, ht⟩
  have hmk : ∀ m : V, (∃ c d L, BnumTraceV c d L m (bnumCodeV m) (bnumPowV m)) →
      V ⊧/![m] (∃¹ (∃¹ (Semiformula.subst bnumCodeSemi ![#2, #1, #0]))) := by
    rintro m ⟨c, d, L, ht⟩
    simp only [Semiformula.Evalb, Semiformula.eval_ex]
    refine ⟨bnumCodeV m, bnumPowV m, ?_⟩
    refine (evalb_subst3 bnumCodeSemi #2 #1 #0 (bnumPowV m :> bnumCodeV m :> ![m])).mpr ?_
    simpa using (bnumCodeSemi_eval_trace m _ _).mpr ⟨c, d, L, ht⟩
  have hget : ∀ m : V, V ⊧/![m] (∃¹ (∃¹ (Semiformula.subst bnumCodeSemi ![#2, #1, #0]))) →
      ∃ c d L, BnumTraceV c d L m (bnumCodeV m) (bnumPowV m) := by
    intro m hm
    simp only [Semiformula.Evalb, Semiformula.eval_ex] at hm
    obtain ⟨code, pw, hm⟩ := hm
    have hm' : V ⊧/![m, code, pw] bnumCodeSemi := by
      have := (evalb_subst3 bnumCodeSemi #2 #1 #0 (pw :> code :> ![m])).mp hm
      simpa using this
    obtain ⟨c, d, L, ht⟩ := (bnumCodeSemi_eval_trace m code pw).mp hm'
    obtain ⟨rfl, rfl⟩ := ht.sound
    exact ⟨c, d, L, ht⟩
  intro n
  induction n using ISigma1.sigma1_order_induction with
  | hP =>
    refine sigma1_pred_definable _ ?_
    have h := bpRanks_bnumCodeSemi.1
    have e1 := (bpRanks_exs_le (k := 1) (le_refl 1)
      (φ := Semiformula.subst bnumCodeSemi ![(#2 : ArithTerm 3), #1, #0])
      (by simpa [sigRank, bpRanks_subst] using h)).1
    exact (bpRanks_exs_le (k := 1) (le_refl 1) e1).1
  | ind n ih =>
    apply hmk
    by_cases hn0 : n = 0
    · subst hn0
      obtain ⟨c, d, hβ⟩ := crt_beta_listV (V := V) [0, 1, 32]
      have e0 : beta c d 0 = 0 := by simpa using hβ 0 (by simp)
      have e1 : beta c d 1 = 1 := by simpa using hβ 1 (by simp)
      have e2 : beta c d 2 = 32 := by simpa using hβ 2 (by simp)
      exact ⟨c, d, 0, Or.inl ⟨e0, e1, e2⟩, by simpa using e0, by simpa using e1,
        by simpa using e2, fun i hi => absurd hi (by simp)⟩
    by_cases hn1 : n = 1
    · subst hn1
      obtain ⟨c, d, hβ⟩ := crt_beta_listV (V := V) [1, 2, 32]
      have e0 : beta c d 0 = 1 := by simpa using hβ 0 (by simp)
      have e1 : beta c d 1 = 2 := by simpa using hβ 1 (by simp)
      have e2 : beta c d 2 = 32 := by simpa using hβ 2 (by simp)
      exact ⟨c, d, 0, Or.inr ⟨e0, e1, e2⟩, by simpa using e0, by simpa using e1,
        by simpa using e2, fun i hi => absurd hi (by simp)⟩
    have hdiv : 2 * (n / 2) + n % 2 = n := div_add_mod n 2
    have hq_pos : 0 < n / 2 := by
      rcases eq_zero_or_pos (n / 2) with hq0 | hqp
      · rw [hq0, mul_zero, zero_add] at hdiv
        rcases lt_two_cases (mod_lt n (by norm_num)) with h | h
        · exact absurd (hdiv.symm.trans h) hn0
        · exact absurd (hdiv.symm.trans h) hn1
      · exact hqp
    have hq_lt : n / 2 < n := by
      calc n / 2 < n / 2 + n / 2 := lt_add_of_pos_right _ hq_pos
        _ = 2 * (n / 2) := (two_mul _).symm
        _ ≤ 2 * (n / 2) + n % 2 := le_self_add
        _ = n := hdiv
    obtain ⟨c₀, d₀, L, ht⟩ := hget _ (ih (n / 2) hq_lt)
    obtain ⟨c, d, hag, x0, x1, x2⟩ :=
      crt_beta_snoc_row c₀ d₀ L n (bnumCodeV n) (bnumPowV n)
    refine ⟨c, d, L + 1, ?_, x0, x1, x2, fun i hi => ?_⟩
    · have := hag 0 (by simp)
      simp only [mul_zero, zero_add] at this
      rw [this.1, this.2.1, this.2.2]; exact ht.1
    · rcases lt_or_eq_of_le (le_iff_lt_succ.mpr hi) with hlt | rfl
      · obtain ⟨a0, a1, a2⟩ := hag i (le_of_lt hlt)
        obtain ⟨b0, b1, b2⟩ := hag (i + 1) (lt_iff_succ_le.mp hlt)
        rw [a0, a1, a2, b0, b1, b2]
        exact ht.2.2.2.2 i hlt
      · obtain ⟨a0, a1, a2⟩ := hag i (le_refl i)
        rw [a0, a1, a2, x0, x1, x2, ht.2.1, ht.2.2.1, ht.2.2.2.1]
        refine ⟨hq_pos, ?_⟩
        rcases lt_two_cases (mod_lt n (by norm_num)) with hr | hr
        · left
          rw [hr, add_zero] at hdiv
          refine ⟨hdiv.symm, ?_, ?_⟩
          · conv_lhs => rw [← hdiv]
            rw [bnumCodeV_even hq_pos]; ring
          · conv_lhs => rw [← hdiv]
            rw [bnumPowV_even hq_pos]; ring
        · right
          rw [hr] at hdiv
          refine ⟨hdiv.symm, ?_, ?_⟩
          · conv_lhs => rw [← hdiv]
            rw [bnumCodeV_odd hq_pos]; ring
          · conv_lhs => rw [← hdiv]
            rw [bnumPowV_odd hq_pos]; ring

/-- `bnumCodeSemi` is the graph of `n ↦ (bnumCodeV n, bnumPowV n)` in every model of `𝗜𝚺₁`. -/
theorem bnumCodeSemi_eval (n code pw : V) :
    V ⊧/![n, code, pw] bnumCodeSemi ↔ code = bnumCodeV n ∧ pw = bnumPowV n := by
  rw [bnumCodeSemi_eval_trace]
  constructor
  · rintro ⟨c, d, L, h⟩; exact h.sound
  · rintro ⟨rfl, rfl⟩; exact bnumTraceV_exists n

/-! #### 3.2 Base-32 dual code and length power -/

lemma eval_flipTokRelD0_subst {n : ℕ} (t₀ t₁ : ArithTerm n) (e : Fin n → V) :
    V ⊧/e (flipTokRelD0.subst ![t₀, t₁]).toForm ↔ FlipTokRelV (t₀.valb e) (t₁.valb e) := by
  rw [SmallD0.eval_subst]
  have : (Semiterm.valb e ∘ ![t₀, t₁]) = ![t₀.valb e, t₁.valb e] := by
    funext i; fin_cases i <;> rfl
  rw [this, eval_flipTokRelD0]

/-- Step `i ↦ i + 1` of the base-32 scanner trace (`#0 = i, #1 = c, #2 = d`). -/
def base32StepD0 : SmallD0 7 :=
  SmallD0.letBeta #1 #2 (tMul (tNum 3) #0) <|
  SmallD0.letBeta #2 #3 (tAdd (tMul (tNum 3) #1) tOne) <|
  SmallD0.letBeta #3 #4 (tAdd (tMul (tNum 3) #2) (tNum 2)) <|
  SmallD0.letBeta #4 #5 (tMul (tNum 3) (tAdd #3 tOne)) <|
  SmallD0.letBeta #5 #6 (tAdd (tMul (tNum 3) (tAdd #4 tOne)) tOne) <|
  SmallD0.letBeta #6 #7 (tAdd (tMul (tNum 3) (tAdd #5 tOne)) (tNum 2)) <|
  -- `#0 = p₁, #1 = y₁, #2 = m₁, #3 = p₀, #4 = y₀, #5 = m₀`
  SmallD0.bex (tNum 32) <| SmallD0.bex (tNum 32) <|
  -- `#0 = f, #1 = r, #2 = p₁, #3 = y₁, #4 = m₁, #5 = p₀, #6 = y₀, #7 = m₀`
  SmallD0.conj [
    .lt tZero #4,
    .eq #4 (tAdd #1 (tMul (tNum 32) #7)),
    flipTokRelD0.subst ![#1, #0],
    .eq #3 (tAdd #0 (tMul (tNum 32) #6)),
    .eq #2 (tMul (tNum 32) #5)]

/-- Base-32 scanner trace verifier: `#0 = c, #1 = d, #2 = L, #3 = x, #4 = dual, #5 = pw`.
Row `i` holds `(mᵢ, base32DualV mᵢ, base32PowV mᵢ)` with `m₀ = 0` and `mᵢ₊₁ = r + 32 mᵢ > 0`. -/
def base32BodyAST : SmallD0 6 :=
  SmallD0.conj [
    SmallD0.letBeta #0 #1 tZero (.eq #0 tZero),
    SmallD0.letBeta #0 #1 tOne (.eq #0 tZero),
    SmallD0.letBeta #0 #1 (tNum 2) (.eq #0 tOne),
    SmallD0.letBeta #0 #1 (tMul (tNum 3) #2) (.eq #0 #4),
    SmallD0.letBeta #0 #1 (tAdd (tMul (tNum 3) #2) tOne) (.eq #0 #5),
    SmallD0.letBeta #0 #1 (tAdd (tMul (tNum 3) #2) (tNum 2)) (.eq #0 #6),
    .ballSmall #2 base32StepD0]

theorem base32BodyAST_noNestedBall : base32BodyAST.noNestedBall = true := rfl

/-- `Σ₁` graph of `x ↦ (base32DualV x, base32PowV x)`; parameters `(x, dual, pw)`. -/
def base32Semi : ArithmeticSemisentence 3 :=
  wrapParams3 (∃¹ (∃¹ (∃¹ base32BodyAST.toForm)))

/-- Semantic content of `base32BodyAST`. -/
def Base32TraceV (c d L x dual pw : V) : Prop :=
  beta c d 0 = 0 ∧ beta c d 1 = 0 ∧ beta c d 2 = 1 ∧
  beta c d (3 * L) = x ∧
  beta c d (3 * L + 1) = dual ∧
  beta c d (3 * L + 2) = pw ∧
  ∀ i < L, ∃ r < (32 : V), ∃ f < (32 : V),
    0 < beta c d (3 * (i + 1)) ∧
    beta c d (3 * (i + 1)) = r + 32 * beta c d (3 * i) ∧
    FlipTokRelV r f ∧
    beta c d (3 * (i + 1) + 1) = f + 32 * beta c d (3 * i + 1) ∧
    beta c d (3 * (i + 1) + 2) = 32 * beta c d (3 * i + 2)

lemma base32BodyAST_eval (c d L x dual pw : V) :
    V ⊧/![c, d, L, x, dual, pw] base32BodyAST.toForm ↔ Base32TraceV c d L x dual pw := by
  simp only [base32BodyAST, base32StepD0, SmallD0.conj, SmallD0.eval_and,
    SmallD0.eval_letBeta, SmallD0.eval_eq, SmallD0.eval_lt, SmallD0.eval_ballSmall,
    SmallD0.eval_bex, eval_flipTokRelD0_subst,
    tZero_valb, tOne_valb, tNum_valb, tAdd_valb, tMul_valb, valb_bvar,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat, Base32TraceV]

lemma base32Semi_eval_trace (x dual pw : V) :
    V ⊧/![x, dual, pw] base32Semi ↔ ∃ c d L, Base32TraceV c d L x dual pw := by
  rw [base32Semi, eval_wrapParams3]
  simp only [Semiformula.Evalb, Semiformula.eval_ex]
  have hv : ∀ c d L : V, (c :> d :> L :> ![x, dual, pw]) = ![c, d, L, x, dual, pw] := by
    intro c d L; funext i; fin_cases i <;> rfl
  constructor
  · rintro ⟨L, d, c, h⟩
    rw [hv] at h
    exact ⟨c, d, L, (base32BodyAST_eval c d L x dual pw).mp h⟩
  · rintro ⟨c, d, L, h⟩
    exact ⟨L, d, c, by rw [hv]; exact (base32BodyAST_eval c d L x dual pw).mpr h⟩

theorem bpRanks_base32Semi : sigRank base32Semi ≤ 1 ∧ piRank base32Semi ≤ 2 := by
  refine bpRanks_wrapParams3 ?_
  have h0 : bpRanks base32BodyAST.toForm = (0, 0) :=
    (bpRanks_zero_iff_isDelta0 _).mpr (SmallD0.isDelta0_toForm _)
  simp only [sigRank, piRank]
  dsimp only [bpRanks]
  simp only [h0]
  split_ifs <;> omega

attribute [irreducible] base32Semi

lemma flipTokV_lt_32' {r : V} (hr : r < 32) : flipTokV r < 32 := by
  rcases FlipTokRelV_flipTokV r with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;>
    first | exact hr | norm_num

lemma Base32TraceV.sound {c d L x dual pw : V} (h : Base32TraceV c d L x dual pw) :
    dual = base32DualV x ∧ pw = base32PowV x := by
  have key : ∀ i : V, i ≤ L →
      beta c d (3 * i + 1) = base32DualV (beta c d (3 * i)) ∧
      beta c d (3 * i + 2) = base32PowV (beta c d (3 * i)) := by
    intro i
    induction i using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero => intro _; simp [h.1, h.2.1, h.2.2.1]
    | succ i ih =>
      intro hle
      have hi : i < L := lt_iff_succ_le.mpr hle
      obtain ⟨ihc, ihp⟩ := ih (le_of_lt hi)
      obtain ⟨r, hr, f, _, hpos, hm, hf, hy, hp⟩ := h.2.2.2.2.2.2 i hi
      rw [hm] at hpos
      rw [hy, hp, hm, base32DualV_cons hr hpos, base32PowV_cons hr hpos, ← ihc, ← ihp,
        flipTokV_eq_of_FlipTokRelV hf]
      exact ⟨rfl, rfl⟩
  have hL := key L (le_refl L)
  rw [h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1] at hL
  exact hL

lemma base32TraceV_exists (x : V) :
    ∃ c d L, Base32TraceV c d L x (base32DualV x) (base32PowV x) := by
  have hmk : ∀ m : V, (∃ c d L, Base32TraceV c d L m (base32DualV m) (base32PowV m)) →
      V ⊧/![m] (∃¹ (∃¹ (Semiformula.subst base32Semi ![#2, #1, #0]))) := by
    rintro m ⟨c, d, L, ht⟩
    simp only [Semiformula.Evalb, Semiformula.eval_ex]
    refine ⟨base32DualV m, base32PowV m, ?_⟩
    refine (evalb_subst3 base32Semi #2 #1 #0 (base32PowV m :> base32DualV m :> ![m])).mpr ?_
    simpa using (base32Semi_eval_trace m _ _).mpr ⟨c, d, L, ht⟩
  have hget : ∀ m : V, V ⊧/![m] (∃¹ (∃¹ (Semiformula.subst base32Semi ![#2, #1, #0]))) →
      ∃ c d L, Base32TraceV c d L m (base32DualV m) (base32PowV m) := by
    intro m hm
    simp only [Semiformula.Evalb, Semiformula.eval_ex] at hm
    obtain ⟨dual, pw, hm⟩ := hm
    have hm' : V ⊧/![m, dual, pw] base32Semi := by
      have := (evalb_subst3 base32Semi #2 #1 #0 (pw :> dual :> ![m])).mp hm
      simpa using this
    obtain ⟨c, d, L, ht⟩ := (base32Semi_eval_trace m dual pw).mp hm'
    obtain ⟨rfl, rfl⟩ := ht.sound
    exact ⟨c, d, L, ht⟩
  apply hget
  induction x using ISigma1.sigma1_order_induction with
  | hP =>
    refine sigma1_pred_definable _ ?_
    have h := bpRanks_base32Semi.1
    have e1 := (bpRanks_exs_le (k := 1) (le_refl 1)
      (φ := Semiformula.subst base32Semi ![(#2 : ArithTerm 3), #1, #0])
      (by simpa [sigRank, bpRanks_subst] using h)).1
    exact (bpRanks_exs_le (k := 1) (le_refl 1) e1).1
  | ind x ih =>
    apply hmk
    rcases eq_zero_or_pos x with rfl | hx
    · obtain ⟨c, d, hβ⟩ := crt_beta_listV (V := V) [0, 0, 1]
      have e0 : beta c d 0 = 0 := by simpa using hβ 0 (by simp)
      have e1 : beta c d 1 = 0 := by simpa using hβ 1 (by simp)
      have e2 : beta c d 2 = 1 := by simpa using hβ 2 (by simp)
      exact ⟨c, d, 0, e0, e1, e2, by simpa using e0, by simpa using e1, by simpa using e2,
        fun i hi => absurd hi (by simp)⟩
    have hdiv : 32 * (x / 32) + x % 32 = x := div_add_mod x 32
    have hr : x % 32 < 32 := mod_lt x (by norm_num)
    have hdiv' : x % 32 + 32 * (x / 32) = x := by rw [add_comm]; exact hdiv
    have hq_lt : x / 32 < x := by
      rcases eq_zero_or_pos (x / 32) with hq0 | hqp
      · rw [hq0]; exact hx
      · calc x / 32 = 1 * (x / 32) := (one_mul _).symm
          _ < 32 * (x / 32) := mul_lt_mul_of_pos_right (by norm_num) hqp
          _ ≤ 32 * (x / 32) + x % 32 := le_self_add
          _ = x := hdiv
    have hposx : 0 < x % 32 + 32 * (x / 32) := by rw [hdiv']; exact hx
    obtain ⟨c₀, d₀, L, ht⟩ := hget _ (ih (x / 32) hq_lt)
    obtain ⟨c, d, hag, x0, x1, x2⟩ :=
      crt_beta_snoc_row c₀ d₀ L x (base32DualV x) (base32PowV x)
    have h0 := hag 0 (by simp)
    simp only [mul_zero, zero_add] at h0
    refine ⟨c, d, L + 1, by rw [h0.1]; exact ht.1, by rw [h0.2.1]; exact ht.2.1,
      by rw [h0.2.2]; exact ht.2.2.1, x0, x1, x2, fun i hi => ?_⟩
    rcases lt_or_eq_of_le (le_iff_lt_succ.mpr hi) with hlt | rfl
    · obtain ⟨a0, a1, a2⟩ := hag i (le_of_lt hlt)
      obtain ⟨b0, b1, b2⟩ := hag (i + 1) (lt_iff_succ_le.mp hlt)
      rw [a0, a1, a2, b0, b1, b2]
      exact ht.2.2.2.2.2.2 i hlt
    · obtain ⟨a0, a1, a2⟩ := hag i (le_refl i)
      rw [a0, a1, a2, x0, x1, x2, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1]
      refine ⟨x % 32, hr, flipTokV (x % 32), flipTokV_lt_32' hr, hx, hdiv'.symm,
        FlipTokRelV_flipTokV _, ?_, ?_⟩
      · conv_lhs => rw [← hdiv']
        exact base32DualV_cons hr hposx
      · conv_lhs => rw [← hdiv']
        exact base32PowV_cons hr hposx

/-- `base32Semi` is the graph of `x ↦ (base32DualV x, base32PowV x)` in every model of `𝗜𝚺₁`. -/
theorem base32Semi_eval (x dual pw : V) :
    V ⊧/![x, dual, pw] base32Semi ↔ dual = base32DualV x ∧ pw = base32PowV x := by
  rw [base32Semi_eval_trace]
  constructor
  · rintro ⟨c, d, L, h⟩; exact h.sound
  · rintro ⟨rfl, rfl⟩; exact base32TraceV_exists x

end CodeGraphs

end SOA.Logic.ArithPA
