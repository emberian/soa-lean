import Foundation.FirstOrder.Arithmetic.HFS
import SOA.Logic.ArithPA.SyntaxCode

set_option autoImplicit false

/-!
# Gödel's `β`-Function and Small-Bit-Length Chinese Remainder Theorem in `𝗜𝚺₁`

Formalizes Gödel's `β`-function, divisibility and Bézout's identity, pairwise CRT,
factorial `factV` with its `O(n log n)` binary-length bound, and the small-bit-length
Gödel-`β` Chinese Remainder Theorem over arbitrary models `V` of `𝗜𝚺₁` (and `ℕ`).
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

section GeneralModels

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### 1. Gödel's `β`-Function (`BetaRel`, `beta`, `betaDef`) -/

section BetaFunction

variable {V : Type*} [ORingStructure V]

/-- Pure `𝗣𝗔⁻` relational specification of Gödel's `β`-function:
`u` is the remainder of `c` modulo `1 + (i + 1) * d`. -/
def BetaRel [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (c d i u : V) : Prop :=
  ∃ q ≤ c, c = q * (1 + (i + 1) * d) + u ∧ u < 1 + (i + 1) * d

/-- Uniqueness of the remainder in `BetaRel`, valid already in `𝗣𝗔⁻`. -/
theorem BetaRel_unique [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {c d i u₁ u₂ : V}
    (h₁ : BetaRel c d i u₁) (h₂ : BetaRel c d i u₂) : u₁ = u₂ := by
  rcases h₁ with ⟨q₁, _, heq₁, hlt₁⟩
  rcases h₂ with ⟨q₂, _, heq₂, hlt₂⟩
  set m : V := 1 + (i + 1) * d
  rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
  · have hstep : q₁ + 1 ≤ q₂ := lt_iff_succ_le.mp hlt
    have hcontra : c < c := calc
      c = q₁ * m + u₁ := heq₁
      _ < q₁ * m + m := by simpa using hlt₁
      _ = (q₁ + 1) * m := by rw [add_mul, one_mul]
      _ ≤ q₂ * m := mul_le_mul_right hstep
      _ ≤ q₂ * m + u₂ := le_self_add
      _ = c := heq₂.symm
    exact (_root_.lt_irrefl c hcontra).elim
  · exact add_left_cancel (heq₁.symm.trans heq₂)
  · have hstep : q₂ + 1 ≤ q₁ := lt_iff_succ_le.mp hgt
    have hcontra : c < c := calc
      c = q₂ * m + u₂ := heq₂
      _ < q₂ * m + m := by simpa using hlt₂
      _ = (q₂ + 1) * m := by rw [add_mul, one_mul]
      _ ≤ q₁ * m := mul_le_mul_right hstep
      _ ≤ q₁ * m + u₁ := le_self_add
      _ = c := heq₁.symm
    exact (_root_.lt_irrefl c hcontra).elim

/-- `𝚺ᴬ₀`-semisentence defining the graph of Gödel's `β`-function. -/
def betaDef : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma “u c d i. ∃ q <⁺ c, c = q * (1 + (i + 1) * d) + u ∧ u < 1 + (i + 1) * d”

/-- Evaluation of `betaDef` in any model of `𝗣𝗔⁻` coincides with `BetaRel`. -/
theorem betaDef_eval [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (u c d i : V) :
    V ⊧/![u, c, d, i] betaDef.val ↔ BetaRel c d i u := by
  simp [betaDef, BetaRel]

/-- Gödel's `β`-function in models of `𝗜𝚺₀` (hence `𝗜𝚺₁`). -/
noncomputable def beta [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d i : V) : V :=
  c % (1 + (i + 1) * d)

lemma beta_mod_pos [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (d i : V) : (0 : V) < 1 + (i + 1) * d :=
  lt_of_lt_of_le one_pos le_self_add

lemma BetaRel_beta [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d i : V) : BetaRel c d i (beta c d i) := by
  refine ⟨c / (1 + (i + 1) * d), div_le _ _, ?_, mod_lt c (beta_mod_pos d i)⟩
  have h := div_add_mod c (1 + (i + 1) * d)
  rw [mul_comm] at h
  exact h.symm

/-- Equivalence between `BetaRel` and `beta` in `𝗜𝚺₀` (and `𝗜𝚺₁`). -/
theorem BetaRel_iff_eq_beta [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (c d i u : V) :
    BetaRel c d i u ↔ u = beta c d i :=
  ⟨fun h => BetaRel_unique h (BetaRel_beta c d i), fun h => h ▸ BetaRel_beta c d i⟩

instance beta_defined [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] :
    𝚺ᴬ₀-Function₃ (beta : V → V → V → V) via betaDef :=
  .mk fun v => by
    have hev := betaDef_eval (V := V) (v 0) (v 1) (v 2) (v 3)
    have hv : ![v 0, v 1, v 2, v 3] = v := by
      funext k; fin_cases k <;> rfl
    rw [hv] at hev
    exact hev.trans (BetaRel_iff_eq_beta (v 1) (v 2) (v 3) (v 0))

@[definability, simp] instance beta_definable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] :
    𝚺ᴬ₀-Function₃ (beta : V → V → V → V) :=
  beta_defined.to_definable

@[definability, simp] instance beta_definable' [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₃ (beta : V → V → V → V) :=
  beta_definable.of_zero

instance beta_polybounded [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : Bounded₃ (beta : V → V → V → V) :=
  ⟨#0, fun _ => by simp [beta]⟩

attribute [irreducible] betaDef

end BetaFunction

/-! ### 2. Divisibility, Coprimality, Bézout's Identity, and Pairwise CRT in `𝗜𝚺₁` -/

section DivisibilityAndCRT

variable {V : Type*} [ORingStructure V]

/-- Pure `Δ₀` coprimality predicate in `𝗣𝗔⁻`. -/
def CoprimeV [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (a b : V) : Prop :=
  ∀ g ≤ a, g ∣ a → g ∣ b → g = 1

/-- `𝚺ᴬ₀`-semisentence defining `CoprimeV`. -/
def coprimeVDef : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma “a b. ∀ g <⁺ a, !dvd.val g a → !dvd.val g b → g = 1”

instance coprimeV_defined [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] :
    𝚺ᴬ₀-Relation (CoprimeV : V → V → Prop) via coprimeVDef :=
  .mk fun v => by simp [coprimeVDef, CoprimeV]

@[definability, simp] instance coprimeV_definable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] :
    𝚺ᴬ₀-Relation (CoprimeV : V → V → Prop) :=
  coprimeV_defined.to_definable

@[definability, simp] instance coprimeV_definable' [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Relation (CoprimeV : V → V → Prop) :=
  coprimeV_definable.of_zero

attribute [irreducible] coprimeVDef

lemma CoprimeV.one_left [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (b : V) : CoprimeV (1 : V) b :=
  fun _ _ h1 _ => dvd_one_iff.mp h1

lemma CoprimeV.one_right [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (a : V) : CoprimeV a (1 : V) :=
  fun _ _ _ h1 => dvd_one_iff.mp h1

lemma CoprimeV.dvd_one [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {a b g : V} (ha : 0 < a)
    (hcop : CoprimeV a b) (hga : g ∣ a) (hgb : g ∣ b) : g = 1 :=
  hcop g (le_of_dvd ha hga) hga hgb

lemma CoprimeV.symm [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {a b : V} (ha : 0 < a)
    (hcop : CoprimeV a b) : CoprimeV b a :=
  fun _ _ hgb hga => hcop.dvd_one ha hga hgb

lemma dvd_sub_of_dvd [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {g a b : V}
    (hga : g ∣ a) (hgb : g ∣ b) (hba : b ≤ a) : g ∣ a - b := by
  rcases eq_zero_or_pos g with rfl | hg
  · rcases hga with ⟨x, rfl⟩
    simp
  · rcases hga with ⟨x, rfl⟩
    rcases hgb with ⟨y, rfl⟩
    have hyx : y ≤ x := (mul_le_mul_iff_right₀ hg).mp hba
    refine ⟨x - y, ?_⟩
    rw [mul_sub hyx]

lemma dvd_of_dvd_add_left [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {g a b : V}
    (hab : g ∣ a + b) (ha : g ∣ a) : g ∣ b := by
  have h := dvd_sub_of_dvd hab ha le_self_add
  simpa using h

lemma dvd_of_dvd_add_right [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {g a b : V}
    (hab : g ∣ a + b) (hb : g ∣ b) : g ∣ a := by
  rw [add_comm] at hab
  exact dvd_of_dvd_add_left hab hb

lemma CoprimeV.sub_right [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {a b : V} (hab : a < b)
    (hcop : CoprimeV a b) : CoprimeV a (b - a) := by
  intro g hga hdvd_a hdvd_sub
  have hdvd_b : g ∣ b := by
    have hb : a + (b - a) = b := add_tsub_self_of_le (le_of_lt hab)
    rw [← hb]
    exact dvd_add hdvd_a hdvd_sub
  exact hcop g hga hdvd_a hdvd_b

lemma CoprimeV.sub_left [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {a b : V} (hba : b < a)
    (hcop : CoprimeV a b) : CoprimeV (a - b) b := by
  intro g hgab hdvd_sub hdvd_b
  have hdvd_a : g ∣ a := by
    have ha : b + (a - b) = a := add_tsub_self_of_le (le_of_lt hba)
    rw [← ha]
    exact dvd_add hdvd_b hdvd_sub
  exact hcop g (le_trans hgab (sub_le_self a b)) hdvd_a hdvd_b

/-- Symmetric Bézout identity in `𝗜𝚺₁`, proved by `Σ₁` strong induction on `a + b`
via Euclidean subtraction. -/
theorem bezout_symm [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {a b : V}
    (ha : 0 < a) (hb : 0 < b) (hcop : CoprimeV a b) :
    ∃ u ≤ b, ∃ v ≤ a, u * a = v * b + 1 ∨ v * b = u * a + 1 := by
  suffices hmain : ∀ s : V, ∀ a ≤ s, ∀ b ≤ s, a + b = s → 0 < a → 0 < b → CoprimeV a b →
      ∃ u ≤ b, ∃ v ≤ a, u * a = v * b + 1 ∨ v * b = u * a + 1 by
    exact hmain (a + b) a le_self_add b le_add_self rfl ha hb hcop
  intro s
  induction s using ISigma1.sigma1_order_induction with
  | hP => definability
  | ind s ih =>
    intro a _ b _ hs ha hb hcop
    rcases lt_trichotomy a b with hab | rfl | hba
    · set b' : V := b - a
      have hb'pos : 0 < b' := pos_sub_iff_lt.mpr hab
      have hb_eq : b' + a = b := sub_add_self_of_le (le_of_lt hab)
      have hs'lt : a + b' < s := by
        calc a + b' = b := by rw [add_comm, hb_eq]
          _ < a + b := lt_add_of_pos_left b ha
          _ = s := hs
      have hcop' : CoprimeV a b' := hcop.sub_right hab
      rcases ih (a + b') hs'lt a le_self_add b' le_add_self rfl ha hb'pos hcop' with
        ⟨u', hu', v', hv', hbez | hbez⟩
      · refine ⟨u' + v', ?_, v', hv', Or.inl ?_⟩
        · calc u' + v' ≤ b' + a := add_le_add hu' hv'
            _ = b := hb_eq
        · calc (u' + v') * a = u' * a + v' * a := add_mul u' v' a
            _ = (v' * b' + 1) + v' * a := by rw [hbez]
            _ = v' * b' + v' * a + 1 := by rw [add_right_comm]
            _ = v' * (b' + a) + 1 := by rw [← mul_add]
            _ = v' * b + 1 := by rw [hb_eq]
      · refine ⟨u' + v', ?_, v', hv', Or.inr ?_⟩
        · calc u' + v' ≤ b' + a := add_le_add hu' hv'
            _ = b := hb_eq
        · calc v' * b = v' * (b' + a) := by rw [hb_eq]
            _ = v' * b' + v' * a := mul_add v' b' a
            _ = (u' * a + 1) + v' * a := by rw [hbez]
            _ = u' * a + v' * a + 1 := by rw [add_right_comm]
            _ = (u' + v') * a + 1 := by rw [← add_mul]
    · have ha1 : a = 1 := hcop a (le_refl a) (dvd_refl a) (dvd_refl a)
      subst ha1
      exact ⟨1, le_refl 1, 0, Arithmetic.zero_le 1, Or.inl (by simp)⟩
    · set a' : V := a - b
      have ha'pos : 0 < a' := pos_sub_iff_lt.mpr hba
      have ha_eq : a' + b = a := sub_add_self_of_le (le_of_lt hba)
      have hs'lt : a' + b < s := by
        calc a' + b = a := ha_eq
          _ < a + b := lt_add_of_pos_right a hb
          _ = s := hs
      have hcop' : CoprimeV a' b := hcop.sub_left hba
      rcases ih (a' + b) hs'lt a' le_self_add b le_add_self rfl ha'pos hb hcop' with
        ⟨u', hu', v', hv', hbez | hbez⟩
      · refine ⟨u', hu', v' + u', ?_, Or.inl ?_⟩
        · calc v' + u' ≤ a' + b := add_le_add hv' hu'
            _ = a := ha_eq
        · calc u' * a = u' * (a' + b) := by rw [ha_eq]
            _ = u' * a' + u' * b := mul_add u' a' b
            _ = (v' * b + 1) + u' * b := by rw [hbez]
            _ = v' * b + u' * b + 1 := by rw [add_right_comm]
            _ = (v' + u') * b + 1 := by rw [← add_mul]
      · refine ⟨u', hu', v' + u', ?_, Or.inr ?_⟩
        · calc v' + u' ≤ a' + b := add_le_add hv' hu'
            _ = a := ha_eq
        · calc (v' + u') * b = v' * b + u' * b := add_mul v' u' b
            _ = (u' * a' + 1) + u' * b := by rw [hbez]
            _ = u' * a' + u' * b + 1 := by rw [add_right_comm]
            _ = u' * (a' + b) + 1 := by rw [← mul_add]
            _ = u' * a + 1 := by rw [ha_eq]

/-- Directed Bézout's identity for `1 < b`: `∃ u < b, ∃ v ≤ a, u * a = v * b + 1`. -/
theorem bezout_of_coprime_of_one_lt [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {a b : V}
    (ha : 0 < a) (hb : 1 < b) (hcop : CoprimeV a b) :
    ∃ u < b, ∃ v ≤ a, u * a = v * b + 1 := by
  have hb0 : 0 < b := lt_trans one_pos hb
  rcases bezout_symm ha hb0 hcop with ⟨u, hub, v, hva, hbez | hbez⟩
  · have hub_lt : u < b := by
      rcases lt_or_eq_of_le hub with hlt | heq
      · exact hlt
      · have hd1 : b ∣ 1 := by
          have : b ∣ v * b + 1 := by
            rw [← hbez, heq]
            exact dvd_mul_right b a
          exact dvd_of_dvd_add_left this (dvd_mul_left b v)
        have hb1 : b = 1 := dvd_one_iff.mp hd1
        exact (ne_of_gt hb hb1).elim
    exact ⟨u, hub_lt, v, hva, hbez⟩
  · have hu_pos : 0 < u := by
      rcases eq_zero_or_pos u with rfl | hpos
      · simp only [zero_mul, zero_add] at hbez
        have hb1 : b = 1 := dvd_one_iff.mp ⟨v, by rw [mul_comm, hbez]⟩
        exact (ne_of_gt hb hb1).elim
      · exact hpos
    refine ⟨b - u, ?_, a - v, sub_le_self a v, ?_⟩
    · have : (b - u) + u = b := sub_add_self_of_le hub
      exact lt_of_lt_of_le (lt_add_of_pos_right (b - u) hu_pos) (le_of_eq this)
    · have hsum : (b - u) * a + u * a = ((a - v) * b + 1) + u * a := calc
        (b - u) * a + u * a = ((b - u) + u) * a := (add_mul _ _ _).symm
        _ = b * a := by rw [sub_add_self_of_le hub]
        _ = a * b := mul_comm b a
        _ = ((a - v) + v) * b := by rw [sub_add_self_of_le hva]
        _ = (a - v) * b + v * b := add_mul _ _ _
        _ = (a - v) * b + (u * a + 1) := by rw [hbez]
        _ = ((a - v) * b + 1) + u * a := by rw [add_comm (u * a) 1, ← add_assoc]
      exact add_right_cancel hsum

/-- Modular inverse / Bézout's identity in `𝗜𝚺₁`. -/
theorem bezout_of_coprime [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {a b : V}
    (ha : 0 < a) (hb : 0 < b) (hcop : CoprimeV a b) :
    ∃ u < b, (u * a) % b = 1 ∨ b = 1 := by
  have hb1 : 1 ≤ b := pos_iff_one_le.mp hb
  rcases lt_or_eq_of_le hb1 with hgt | h1
  · rcases bezout_of_coprime_of_one_lt ha hgt hcop with ⟨u, hub, v, _, huv⟩
    refine ⟨u, hub, Or.inl ?_⟩
    rw [huv, mod_mul_add_of_lt v b hgt]
  · exact ⟨0, hb, Or.inr h1.symm⟩

/-- Euclid's lemma in `𝗜𝚺₁` via Bézout: if `CoprimeV a g` and `g ∣ a * b`, then `g ∣ b`. -/
lemma dvd_of_coprime_dvd_mul [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {g a b : V}
    (ha : 0 < a) (hg : 0 < g) (hcop : CoprimeV a g) (hdvd : g ∣ a * b) : g ∣ b := by
  rcases lt_or_eq_of_le (pos_iff_one_le.mp hg) with hg1 | hg1
  · rcases bezout_of_coprime_of_one_lt ha hg1 hcop with ⟨u, _, v, _, huv⟩
    have heq : u * (a * b) = v * b * g + b := calc
      u * (a * b) = (u * a) * b := (mul_assoc u a b).symm
      _ = (v * g + 1) * b := by rw [huv]
      _ = v * g * b + b := by rw [add_mul, one_mul]
      _ = v * b * g + b := by rw [mul_right_comm v g b]
    have h1 : g ∣ v * b * g + b := by
      rw [← heq]
      exact dvd_mul_of_dvd_right hdvd u
    exact dvd_of_dvd_add_left h1 (dvd_mul_left g (v * b))
  · rw [← hg1]
    exact one_dvd b

/-- Coprimality is closed under multiplication on the left. -/
lemma CoprimeV.mul_left [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {a b c : V}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hac : CoprimeV a c) (hbc : CoprimeV b c) : CoprimeV (a * b) c := by
  intro g _ hgab hgc
  have hg0 : 0 < g := by
    rcases eq_zero_or_pos g with rfl | hpos
    · have : c = 0 := zero_dvd_iff.mp hgc
      exact (ne_of_gt hc this).elim
    · exact hpos
  have hcop_ag : CoprimeV a g := fun h hha hda hdg =>
    hac h hha hda (dvd_trans hdg hgc)
  have hgb : g ∣ b := dvd_of_coprime_dvd_mul ha hg0 hcop_ag hgab
  exact hbc.dvd_one hb hgb hgc

/-- Pairwise Chinese Remainder Theorem in `𝗜𝚺₁`. -/
theorem crt_two [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {m₁ m₂ r₁ r₂ : V}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hcop : CoprimeV m₁ m₂)
    (hr₁ : r₁ < m₁) (hr₂ : r₂ < m₂) :
    ∃ c < m₁ * m₂, c % m₁ = r₁ ∧ c % m₂ = r₂ := by
  rcases lt_or_eq_of_le (pos_iff_one_le.mp hm₂) with hm₂_gt | hm₂_eq
  · rcases bezout_of_coprime_of_one_lt hm₁ hm₂_gt hcop with ⟨u, _, v, _, huv⟩
    have hum1 : (u * m₁) % m₂ = 1 := by
      rw [huv, mod_mul_add_of_lt v m₂ hm₂_gt]
    set δ : V := (r₂ + (m₂ - r₁ % m₂)) % m₂
    set k : V := (u * δ) % m₂
    set c : V := r₁ + k * m₁
    have hk_lt : k < m₂ := mod_lt (u * δ) hm₂
    refine ⟨c, ?_, ?_, ?_⟩
    · calc c = r₁ + k * m₁ := rfl
        _ < m₁ + k * m₁ := add_lt_add_of_lt_of_le hr₁ (le_refl (k * m₁))
        _ = (k + 1) * m₁ := by rw [add_mul, one_mul, add_comm]
        _ ≤ m₂ * m₁ := mul_le_mul_right (lt_iff_succ_le.mp hk_lt)
        _ = m₁ * m₂ := mul_comm m₂ m₁
    · rw [show c = r₁ + k * m₁ from rfl, mod_add_mul r₁ k hm₁, mod_eq_self_of_lt hr₁]
    · have hkm1 : (k * m₁) % m₂ = δ % m₂ := by
        calc (k * m₁) % m₂
            = (((u * δ) % m₂) % m₂ * (m₁ % m₂)) % m₂ := mod_mul hm₂
          _ = (((u * δ) % m₂) * (m₁ % m₂)) % m₂ := by
              rw [mod_eq_self_of_lt (mod_lt (u * δ) hm₂)]
          _ = ((u * δ) * m₁) % m₂ := (mod_mul hm₂).symm
          _ = ((u * m₁) * δ) % m₂ := by rw [mul_right_comm u δ m₁]
          _ = (((u * m₁) % m₂) * (δ % m₂)) % m₂ := mod_mul hm₂
          _ = (1 * (δ % m₂)) % m₂ := by rw [hum1]
          _ = (δ % m₂) % m₂ := by rw [one_mul]
          _ = δ % m₂ := mod_eq_self_of_lt (mod_lt δ hm₂)
      have hr1_le : r₁ % m₂ ≤ m₂ := le_of_lt (mod_lt r₁ hm₂)
      calc c % m₂
          = (r₁ % m₂ + (k * m₁) % m₂) % m₂ := mod_add hm₂
        _ = (r₁ % m₂ + δ % m₂) % m₂ := by rw [hkm1]
        _ = (r₁ % m₂ + ((r₂ + (m₂ - r₁ % m₂)) % m₂)) % m₂ := by
            rw [mod_eq_self_of_lt (mod_lt (r₂ + (m₂ - r₁ % m₂)) hm₂)]
        _ = (r₁ % m₂ + (r₂ + (m₂ - r₁ % m₂))) % m₂ := by
            have h1 := mod_add (a := r₁ % m₂) (b := r₂ + (m₂ - r₁ % m₂)) hm₂
            rw [mod_eq_self_of_lt (mod_lt r₁ hm₂)] at h1
            exact h1.symm
        _ = (r₂ + (r₁ % m₂ + (m₂ - r₁ % m₂))) % m₂ := by
            rw [add_left_comm]
        _ = (r₂ + m₂) % m₂ := by rw [add_tsub_self_of_le hr1_le]
        _ = r₂ % m₂ := mod_add_remove_right hm₂
        _ = r₂ := mod_eq_self_of_lt hr₂
  · subst hm₂_eq
    have hr₂0 : r₂ = 0 := lt_one_iff_eq_zero.mp hr₂
    refine ⟨r₁, by simpa using hr₁, mod_eq_self_of_lt hr₁, by simp [hr₂0]⟩

end DivisibilityAndCRT

/-! ### 3. Binary-Length Bounds, Factorial `factV`, and Small-Bit-Length Gödel-`β` CRT -/

section FactorialAndBetaCRT

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Binary-length subadditivity under multiplication in `𝗜𝚺₁`: `‖a * b‖ ≤ ‖a‖ + ‖b‖`. -/
lemma length_mul_le (a b : V) : ‖a * b‖ ≤ ‖a‖ + ‖b‖ := by
  have ha : a < Exp.exp ‖a‖ := lt_exp_len_self (exponential_exp ‖a‖)
  have hb : b < Exp.exp ‖b‖ := lt_exp_len_self (exponential_exp ‖b‖)
  have hab : a * b < Exp.exp (‖a‖ + ‖b‖) := by
    rw [exp_add]
    rcases eq_zero_or_pos b with rfl | hbpos
    · simp
    · calc a * b < Exp.exp ‖a‖ * b := mul_lt_mul_of_pos_right ha hbpos
        _ ≤ Exp.exp ‖a‖ * Exp.exp ‖b‖ := mul_le_mul_left (le_of_lt hb)
  exact (exponential_exp (‖a‖ + ‖b‖)).lt_iff_len_le.mp hab

/-- Binary-length bound for successor in `𝗜𝚺₁`: `‖a + 1‖ ≤ ‖a‖ + 1`. -/
lemma length_add_one_le (a : V) : ‖a + 1‖ ≤ ‖a‖ + 1 := by
  have ha : a < Exp.exp ‖a‖ := lt_exp_len_self (exponential_exp ‖a‖)
  have hlt : a + 1 < Exp.exp (‖a‖ + 1) := by
    rw [exp_succ]
    calc a + 1 ≤ Exp.exp ‖a‖ := lt_iff_succ_le.mp ha
      _ < 2 * Exp.exp ‖a‖ := lt_mul_of_pos_of_one_lt_left (exp_pos ‖a‖) one_lt_two
  exact (exponential_exp (‖a‖ + 1)).lt_iff_len_le.mp hlt

/-- Primitive-recursive blueprint for the factorial function `factV`. -/
def factV.blueprint : PR.Blueprint 0 where
  zero := .mkSigma “y. y = 1”
  succ := .mkSigma “y ih n. y = (n + 1) * ih”

/-- Primitive-recursive construction for `factV` in `𝗜𝚺₁`. -/
noncomputable def factV.construction : PR.Construction V factV.blueprint where
  zero := fun _ => 1
  succ := fun _ n ih => (n + 1) * ih
  zero_defined := .mk fun v => by simp [factV.blueprint]
  succ_defined := .mk fun v => by simp [factV.blueprint]

/-- Factorial function `n!` in any model `V` of `𝗜𝚺₁`. -/
noncomputable def factV (n : V) : V :=
  factV.construction.result ![] n

@[simp] theorem factV_zero : factV (0 : V) = 1 := by
  simp [factV, factV.construction]

@[simp] theorem factV_succ (n : V) : factV (n + 1) = (n + 1) * factV n := by
  simp [factV, factV.construction]

/-- `𝚺ᴬ₁`-semisentence defining the graph of `factV`. -/
def factVDef : 𝚺ᴬ₁.Semisentence 2 := factV.blueprint.resultDef

instance factV_defined : 𝚺ᴬ₁-Function₁ (factV : V → V) via factVDef :=
  .mk fun v => by
    have h := factV.construction.result_defined_iff (V := V) v
    have hemp : (fun i : Fin 0 => v i.succ.succ) = ![] := Matrix.empty_eq _
    rw [hemp] at h
    simpa [factV, factVDef] using h

@[definability, simp] instance factV_definable : 𝚺ᴬ₁-Function₁ (factV : V → V) :=
  factV_defined.to_definable

@[definability, simp] instance factV_definable' (Γ) {m : ℕ} :
    Γᴬ_[m + 1]-Function₁ (factV : V → V) :=
  factV_definable.of_sigmaOne

attribute [irreducible] factV.blueprint factVDef

theorem factV_pos (n : V) : (0 : V) < factV n := by
  induction n using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ n ih =>
    rw [factV_succ]
    exact mul_pos (by simp) ih

theorem dvd_factV {k n : V} (hk0 : 0 < k) (hkn : k ≤ n) : k ∣ factV n := by
  revert hkn
  induction n using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero =>
    intro hk
    exact (not_lt_of_ge hk hk0).elim
  | succ n ih =>
    intro hkn1
    rw [factV_succ]
    rcases lt_or_eq_of_le hkn1 with hlt | rfl
    · exact dvd_mul_of_dvd_right (ih (le_iff_lt_succ.mpr hlt)) (n + 1)
    · exact dvd_mul_right (n + 1) (factV n)

/-- Binary-length bound for factorial: `‖factV n‖ ≤ n * ‖n‖ + 1`. -/
theorem length_factV_le (n : V) : ‖factV n‖ ≤ n * ‖n‖ + 1 := by
  induction n using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ n ih =>
    rw [factV_succ]
    have hmon : ‖n‖ ≤ ‖n + 1‖ := length_monotone le_self_add
    calc ‖(n + 1) * factV n‖
        ≤ ‖n + 1‖ + ‖factV n‖ := length_mul_le (n + 1) (factV n)
      _ ≤ ‖n + 1‖ + (n * ‖n‖ + 1) := add_le_add (le_refl ‖n + 1‖) ih
      _ ≤ ‖n + 1‖ + (n * ‖n + 1‖ + 1) :=
          add_le_add (le_refl ‖n + 1‖) (add_le_add (mul_le_mul_left hmon) (le_refl 1))
      _ = (n + 1) * ‖n + 1‖ + 1 := by
          rw [add_mul, one_mul, add_comm (n * ‖n + 1‖) ‖n + 1‖, add_assoc]

/-- Pairwise coprimality of Gödel's `β`-function moduli `1 + (i + 1) * d` when `factV L ∣ d`. -/
theorem coprime_beta_mod {L d i j : V}
    (hdvd : factV L ∣ d) (hd : 0 < d) (hij : i < j) (hj : j < L) :
    CoprimeV (1 + (i + 1) * d) (1 + (j + 1) * d) := by
  intro g _ hg1 hg2
  have hg0 : 0 < g := by
    rcases eq_zero_or_pos g with rfl | hpos
    · have : 1 + (i + 1) * d = 0 := zero_dvd_iff.mp hg1
      exact (ne_of_gt (beta_mod_pos d i) this).elim
    · exact hpos
  set k : V := j - i
  have hk_pos : 0 < k := pos_sub_iff_lt.mpr hij
  have hjk : i + k = j := add_tsub_self_of_le (le_of_lt hij)
  have hk_le_L : k ≤ L := le_trans (sub_le_self j i) (le_of_lt hj)
  have hk_dvd_d : k ∣ d := dvd_trans (dvd_factV hk_pos hk_le_L) hdvd
  have hmod_eq : 1 + (j + 1) * d = (1 + (i + 1) * d) + k * d := by
    rw [← hjk, add_right_comm i k 1, add_mul, add_assoc]
  have hg_dvd_kd : g ∣ k * d := by
    rw [hmod_eq] at hg2
    exact dvd_of_dvd_add_left hg2 hg1
  have hcop_dg : CoprimeV d g := by
    intro h _ hhd hhg
    have h1 : h ∣ 1 + (i + 1) * d := dvd_trans hhg hg1
    have h2 : h ∣ (i + 1) * d := dvd_mul_of_dvd_right hhd (i + 1)
    exact dvd_one_iff.mp (dvd_of_dvd_add_right h1 h2)
  have hg_dvd_k : g ∣ k := by
    rw [mul_comm k d] at hg_dvd_kd
    exact dvd_of_coprime_dvd_mul hd hg0 hcop_dg hg_dvd_kd
  have hg_dvd_d : g ∣ d := dvd_trans hg_dvd_k hk_dvd_d
  have hg_dvd_mul : g ∣ (i + 1) * d := dvd_mul_of_dvd_right hg_dvd_d (i + 1)
  exact dvd_one_iff.mp (dvd_of_dvd_add_right hg1 hg_dvd_mul)

/-- Small-bit-length Gödel-`β` Chinese Remainder Theorem in `𝗜𝚺₁`. -/
theorem crt_beta_exists {s L M : V}
    (_hs : Seq s) (_hlh : lh s = L) (hbound : ∀ i < L, znth s i ≤ M) :
    ∃ c d : V,
      (∀ i < L, beta c d i = znth s i) ∧
      ‖d‖ ≤ L * ‖L‖ + ‖M‖ + 3 ∧
      ‖c‖ ≤ L * (‖L‖ + ‖d‖ + 3) + 1 := by
  set d : V := factV L * (M + 1)
  have hd_pos : 0 < d := mul_pos (factV_pos L) (by simp)
  have hdvd : factV L ∣ d := dvd_mul_right (factV L) (M + 1)
  have hlen_d : ‖d‖ ≤ L * ‖L‖ + ‖M‖ + 3 := by
    calc ‖d‖ ≤ ‖factV L‖ + ‖M + 1‖ := length_mul_le (factV L) (M + 1)
      _ ≤ (L * ‖L‖ + 1) + (‖M‖ + 1) := add_le_add (length_factV_le L) (length_add_one_le M)
      _ = L * ‖L‖ + ‖M‖ + 2 := by
          rw [add_assoc (L * ‖L‖) 1 (‖M‖ + 1), add_left_comm 1 ‖M‖ 1,
            ← add_assoc (L * ‖L‖) ‖M‖ (1 + 1), one_add_one_eq_two]
      _ ≤ L * ‖L‖ + ‖M‖ + 3 :=
          add_le_add (le_refl (L * ‖L‖ + ‖M‖))
            (by rw [← two_add_one_eq_three]; exact le_self_add)
  have hmod_len : ∀ i < L, ‖1 + (i + 1) * d‖ ≤ ‖L‖ + ‖d‖ + 1 := by
    intro i hi
    have hi1 : i + 1 ≤ L := lt_iff_succ_le.mp hi
    rw [add_comm 1 ((i + 1) * d)]
    calc ‖(i + 1) * d + 1‖ ≤ ‖(i + 1) * d‖ + 1 := length_add_one_le ((i + 1) * d)
      _ ≤ (‖i + 1‖ + ‖d‖) + 1 := add_le_add (length_mul_le (i + 1) d) (le_refl 1)
      _ ≤ (‖L‖ + ‖d‖) + 1 :=
          add_le_add (add_le_add (length_monotone hi1) (le_refl ‖d‖)) (le_refl 1)
  have hznth_lt : ∀ i < L, znth s i < 1 + (i + 1) * d := by
    intro i hi
    have hf1 : 1 ≤ factV L := pos_iff_one_le.mp (factV_pos L)
    have hM_le_d : M + 1 ≤ d := by
      calc M + 1 = 1 * (M + 1) := (one_mul _).symm
        _ ≤ factV L * (M + 1) := mul_le_mul_right hf1
    have hd_le : d ≤ (i + 1) * d := by
      calc d = 1 * d := (one_mul d).symm
        _ ≤ (i + 1) * d := mul_le_mul_right (by simp)
    calc znth s i ≤ M := hbound i hi
      _ < M + 1 := lt_add_one M
      _ ≤ d := hM_le_d
      _ ≤ (i + 1) * d := hd_le
      _ ≤ 1 + (i + 1) * d := le_add_self
  have hind : ∀ k : V, k ≤ L →
      ∃ c P : V,
        0 < P ∧
        c < P ∧
        (∀ i < k, beta c d i = znth s i) ∧
        (∀ i < k, (1 + (i + 1) * d) ∣ P) ∧
        (∀ j < L, k ≤ j → CoprimeV P (1 + (j + 1) * d)) ∧
        ‖P‖ ≤ k * (‖L‖ + ‖d‖ + 1) + 1 := by
    intro k
    induction k using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero =>
      intro _
      refine ⟨0, 1, one_pos, one_pos, ?_, ?_, ?_, by simp⟩
      · intro _ hi; exact (not_lt_zero hi).elim
      · intro _ hi; exact (not_lt_zero hi).elim
      · intro _ _ _; exact CoprimeV.one_left _
    | succ k ih =>
      intro hk1L
      have hkL : k < L := lt_iff_succ_le.mpr hk1L
      rcases ih (le_of_lt hkL) with ⟨c, P, hP, hcP, hbeta, hdvdP, hcopP, hlenP⟩
      set m : V := 1 + (k + 1) * d
      have hm_pos : 0 < m := beta_mod_pos d k
      have hcop_Pm : CoprimeV P m := hcopP k hkL (le_refl k)
      rcases crt_two hP hm_pos hcop_Pm hcP (hznth_lt k hkL) with ⟨c', hc'lt, hc'P, hc'm⟩
      refine ⟨c', P * m, mul_pos hP hm_pos, hc'lt, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases lt_or_eq_of_le (le_iff_lt_succ.mpr hi) with hik | rfl
        · have hmi_pos : 0 < 1 + (i + 1) * d := beta_mod_pos d i
          have hmi_dvd_P : (1 + (i + 1) * d) ∣ P := hdvdP i hik
          have hdiv : c' = P * (c' / P) + c := by
            have := div_add_mod c' P
            rw [hc'P] at this
            exact this.symm
          have hmi_dvd_mul : (1 + (i + 1) * d) ∣ P * (c' / P) :=
            dvd_mul_of_dvd_left hmi_dvd_P (c' / P)
          show c' % (1 + (i + 1) * d) = znth s i
          rw [hdiv, mod_add_remove_left_of_dvd hmi_dvd_mul hmi_pos]
          exact hbeta i hik
        · exact hc'm
      · intro i hi
        rcases lt_or_eq_of_le (le_iff_lt_succ.mpr hi) with hik | rfl
        · exact dvd_mul_of_dvd_left (hdvdP i hik) m
        · exact dvd_mul_left m P
      · intro j hjL hk1j
        have hkj : k < j := lt_iff_succ_le.mpr hk1j
        exact CoprimeV.mul_left hP hm_pos (beta_mod_pos d j)
          (hcopP j hjL (le_of_lt hkj))
          (coprime_beta_mod hdvd hd_pos hkj hjL)
      · calc ‖P * m‖ ≤ ‖P‖ + ‖m‖ := length_mul_le P m
          _ ≤ (k * (‖L‖ + ‖d‖ + 1) + 1) + (‖L‖ + ‖d‖ + 1) :=
              add_le_add hlenP (hmod_len k hkL)
          _ = (k + 1) * (‖L‖ + ‖d‖ + 1) + 1 := by
              rw [add_mul, one_mul, add_right_comm]
  rcases hind L (le_refl L) with ⟨c, P, _, hcP, hbeta, _, _, hlenP⟩
  refine ⟨c, d, hbeta, hlen_d, ?_⟩
  have h13 : ‖L‖ + ‖d‖ + 1 ≤ ‖L‖ + ‖d‖ + 3 := by
    have h12 : (1 : V) ≤ 2 := by rw [← one_add_one_eq_two]; exact le_self_add
    have h23 : (2 : V) ≤ 3 := by rw [← two_add_one_eq_three]; exact le_self_add
    exact add_le_add (le_refl (‖L‖ + ‖d‖)) (le_trans h12 h23)
  calc ‖c‖ ≤ ‖P‖ := length_monotone (le_of_lt hcP)
    _ ≤ L * (‖L‖ + ‖d‖ + 1) + 1 := hlenP
    _ ≤ L * (‖L‖ + ‖d‖ + 3) + 1 := add_le_add (mul_le_mul_left h13) (le_refl 1)

end FactorialAndBetaCRT

end GeneralModels

/-! ### 4. Standard-Model (`ℕ`) Specializations -/

section StandardNat

/-- On `ℕ`, `beta c d i` equals standard Euclidean remainder `c % (1 + (i + 1) * d)`. -/
theorem beta_nat (c d i : ℕ) : beta c d i = c % (1 + (i + 1) * d) := by
  have hm : 0 < 1 + (i + 1) * d := by omega
  have hrel : BetaRel c d i (c % (1 + (i + 1) * d)) := by
    refine ⟨c / (1 + (i + 1) * d), ?_, ?_, Nat.mod_lt c hm⟩
    · rcases Nat.lt_or_eq_of_le (Nat.div_le_self c (1 + (i + 1) * d)) with h | h
      · exact Or.inr h
      · exact Or.inl h
    · rw [Nat.mul_comm, Nat.div_add_mod]
  exact ((BetaRel_iff_eq_beta c d i _).mp hrel).symm

/-- Gödel-`β` Chinese Remainder Theorem specialized to any `xs : List ℕ`. -/
theorem crt_beta_exists_list (xs : List ℕ) :
    ∃ c d : ℕ, ∀ i (hi : i < xs.length), beta c d i = xs[i] := by
  let v : Fin xs.length → ℕ := fun i => xs[i]
  let s : ℕ := vecToSeq v
  have hs : Seq s := vecToSeq_seq v
  have hlh : lh s = xs.length := by simp [s]
  rcases crt_beta_exists hs hlh (M := s)
      (fun i hi => Or.inr (lt_of_mem_rng (hs.znth (by simpa [hlh] using hi)))) with
    ⟨c, d, hbeta, _, _⟩
  refine ⟨c, d, fun i hi => ?_⟩
  have hmem : pair i xs[i] ∈ s := by
    simpa [s, v] using mem_vectoSeq (V := ℕ) v ⟨i, hi⟩
  have hzn : znth s i = xs[i] := hs.znth_eq_of_mem hmem
  exact (hbeta i hi).trans hzn

end StandardNat

end SOA.Logic.ArithPA
