import SOA.Papers.DeSe.Tagging
import SOA.Papers.Halpern.Asynchrony

/-!
# Titelbaum (2008): the relevance of self-locating beliefs, and Technicolor Beauty

M. G. Titelbaum, *The relevance of self-locating beliefs*, Philosophical Review 117 (2008)
555–606, doi:10.1215/00318108-2008-016 (`source/dese/titelbaum2008.pdf`, the Philosopher's
Annual reprint).

## The framework

A model has a time set, a modeling language `L` and credence functions `P_k` on `L`; `C_k` is
the set of sentences certain at `t_k`. Its diachronic constraint is

> **Limited Conditionalization (LC)**: for `j < k` and `x ∈ L`, if `C_j ⊆ C_k`, then
> `P_k(x) = P_j(x | C_k − C_j)`.

Here a language is the algebra of subsets of a finite set `Ω` of valuations, and a credence
function is its mass function `P : Ω → ℚ`. `Certain P x` says that `x` contains the support of
`P`; `C_j ⊆ C_k` is then `supp P_k ⊆ supp P_j` (`certain_imp_iff`), and conditioning on
`C_k − C_j` is conditioning on the support of `P_k`: `LC P Q`.

The **Proper Expansion Principle** carries verdicts from a model to a model with a larger
language in which every new sentence is, at each time, certainly equivalent to an old one.
Titelbaum uses it to pass from a language with "today" to its **context-insensitive reduction**.
We do not formalise models and their expansions. Its two uses in the paper are represented by
their conclusions: (i) between two times at each of which the agent has a uniquely denoting
context-insensitive expression for "today", her credences about the world are related by (LC)
on the reduced language (`titelbaum_14`, `sunday_to_told`); (ii) in terms of the rules of
`SOA/Papers/DeSe/Rules.lean`, at an information set with one centre per world the credence in
worlds is the prior conditioned on the worlds (`Rule.SyncPrinciple`).

## Main results

* `lt_of_LC`: **§2.2.** (LC) from Monday morning to Monday night (model `SB1`) and
  `P₂(Heads) = P₀(Heads)` (model `SB0⁻` with (PEP)) give `P₁(Heads) < P₀(Heads)`, "neither the
  Principal Principle nor any indifference principle was required".
* `titelbaum_14`, `titelbaum_15`, `titelbaum_16`: **§2.5, Technicolor Beauty**, equations (14),
  (15), (16) from (LC) on the model `TB⁻`.
* `paper_tagging`: the coloured papers are a `DeSe.Tagging` of the awakenings, so the general
  theorem applies: `technicolor_of_sync` (every rule right in the synchronous case gives
  `θ / (2 - θ)` after either colour).
* `ht_technicolor`: **§2.7**: "The HT approach also yields a different answer for the Sleeping
  Beauty Problem than it does for Technicolor Beauty": `θ` before the paper is seen and
  `θ / (2 - θ)` after, whatever its colour (`ht_sureThing_fails`).
* `t05_of_CC_of_sync`: **§2.6**, the argument at `t₀.₅`: a rule that conditionalizes when the
  paper is seen, and is right once it is seen, has the Elga credence before.
* `relevanceLimiting_false`: **the Relevance-Limiting Thesis fails** for every rule on Lewis's
  experiment that conditionalizes and is right in the synchronous case: between Sunday and
  waking no world is eliminated and the credence in heads moves from `θ` to `θ / (2 - θ)`.
  (`DeSe.elga` is such a rule: `DeSe.elga_CC`, `DeSe.elga_sync`.)

## Fidelity

* **(LC).** The antecedent `C_j ⊆ C_k` is kept: `LC P Q` says nothing unless
  `supp Q ⊆ supp P`. Negative test: `not_certain_imp_sleepingIn`, the *Sleeping In* pattern, in
  which a sentence goes from certainty to its negation, has no (LC) verdict.
* **(14).** Source: `P₁(Heads) = P₀(MonRed | Heads) P₀(Heads) /
  (P₀(MonRed | Heads) P₀(Heads) + 1 − P₀(Heads))`. Proved for every `P₀` on the four valuations
  of `Heads`, `MonRed` with `P₀(Heads) > 0`, from (LC) with the gained certainty set
  `UpRed & (Heads ⊃ MonRed)` of Table 11, `UpRed` being `∼Heads ∨ MonRed` by the model's
  extrasystematic constraints (4) and (6). **(15)** `P₁(Heads) < P₀(Heads)`: the source's "both
  these degrees of belief are nonextreme" is `0 < P₀(Heads ∧ ∼MonRed)` and `0 < P₀(∼Heads)`;
  both are needed (if Monday is certainly the red paper day nothing is learned).
  **(16)** `1/3` for independent fair coin and die.
* **Generality.** `DeSe.world_tagged_of_sync` covers every information set and every device at a
  uniform rate; a biased die is not such a device, and (14) is proved for it directly.
* **§2.6.** The source argues through the blue-Monday version and the synchronic constraints;
  the rule form is `DeSe.world_eq_elga_of_CC_of_sync` on the tagged system. What it assumes
  beyond the source: that the rule is a function of the information set.
* Excluded: (PEP) as a principle about models; the claim that the paper's addition "does not
  alter the original problem's requirements" is `DeSe.elga_untagged` for Elga's rule and is
  false for the HT rule (`ht_technicolor`), which is the disagreement of §2.7.

## References

* M. G. Titelbaum, as above.
* J. Y. Halpern, *Sleeping Beauty reconsidered*, arXiv:cs/0410050 (the HT approach).
-/

open Finset

namespace SOA.Papers.Titelbaum

open SOA.Problems SOA.Papers.DeSe

/-! ## Limited Conditionalization -/

section LC

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The credence of the sentence `x` (a set of valuations). -/
def pr (P : Ω → ℚ) (x : Finset Ω) : ℚ := ∑ ω ∈ x, P ω

/-- The valuations with positive credence. -/
def supp (P : Ω → ℚ) : Finset Ω := univ.filter fun ω => P ω ≠ 0

/-- The sentence `x` is certain: it contains every valuation of positive credence. -/
def Certain (P : Ω → ℚ) (x : Finset Ω) : Prop := supp P ⊆ x

omit [DecidableEq Ω] in
/-- `C_j ⊆ C_k`: no certainty is lost, iff the later support is inside the earlier one. -/
theorem certain_imp_iff (P Q : Ω → ℚ) :
    (∀ x, Certain P x → Certain Q x) ↔ supp Q ⊆ supp P :=
  ⟨fun h => h _ (Finset.Subset.refl _), fun h _ hx => h.trans hx⟩

/-- **Limited Conditionalization** between an earlier credence `P` and a later one `Q`: if no
certainty is lost, `Q` is `P` conditioned on the certainties gained. -/
def LC (P Q : Ω → ℚ) : Prop :=
  (∀ x, Certain P x → Certain Q x) → ∀ x, pr Q x = pr P (x ∩ supp Q) / pr P (supp Q)

end LC

/-- *Sleeping In*: a sentence that is certain at the earlier time and certainly false at the
later one. The antecedent of (LC) fails, and (LC) is silent. -/
theorem not_certain_imp_sleepingIn :
    let P : Bool → ℚ := fun b => if b then 0 else 1
    let Q : Bool → ℚ := fun b => if b then 1 else 0
    ¬ (∀ x, Certain P x → Certain Q x) ∧ LC P Q := by
  have h : ¬ (∀ x, Certain (fun b : Bool => if b then (0 : ℚ) else 1) x →
      Certain (fun b : Bool => if b then (1 : ℚ) else 0) x) := by
    rw [certain_imp_iff]
    intro hs
    have : true ∈ supp (fun b : Bool => if b then (0 : ℚ) else 1) := hs (by simp [supp])
    simp [supp] at this
  exact ⟨h, fun h' => absurd h' h⟩

/-! ## §2.2: the original problem -/

/-- **Titelbaum's first solution.** `p₀` is the Sunday night credence in heads, `P` the Monday
morning credence over `H1, T1, T2`, `p₂` the Monday night credence in heads. (LC) on `SB1` gives
`p₂ = P(H1 | H1 ∨ T1)`; (LC) on `SB0⁻` and (PEP) give `p₂ = p₀`. If Monday morning's credence
is regular, `P(Heads) < p₀`. No indifference and no Principal Principle. The two (LC) verdicts
are hypotheses here (`sb1`, `sb0`); what is proved from them is the inequality of `Dorr.pentad`. -/
theorem lt_of_LC {P : ElgaLewis.Centre → ℚ} {p₀ p₂ : ℚ} (hpos : ∀ c, 0 < P c)
    (hsum : P .H1 + P .T1 + P .T2 = 1) (sb1 : p₂ = P .H1 / (P .H1 + P .T1)) (sb0 : p₂ = p₀) :
    P .H1 < p₀ := by
  have h1 := hpos .H1
  have h2 := hpos .T1
  have h3 := hpos .T2
  rw [← sb0, sb1, lt_div_iff₀ (by positivity)]
  nlinarith

/-! ## §2.5: Technicolor Beauty by Limited Conditionalization -/

section TB

/-- The gained certainty set of `TB⁻` (Table 11): `UpRed & (Heads ⊃ MonRed)`. A valuation is a
coin and the truth value of `MonRed`; Beauty awakens on the red paper day unless the coin is
heads and Monday is the blue paper day. -/
def gcs : Finset (Coin × Bool) := {(.H, true), (.T, true), (.T, false)}

/-- The sentence `Heads`. -/
def heads : Finset (Coin × Bool) := {(.H, true), (.H, false)}

variable {P₀ P₁ : Coin × Bool → ℚ}

/-- **Equation (14).** If `P₁` is `P₀` conditioned on the gained certainty set, then
`P₁(Heads) = P₀(MonRed | Heads) P₀(Heads) / (P₀(MonRed | Heads) P₀(Heads) + 1 − P₀(Heads))`. -/
theorem titelbaum_14 (hsum : ∑ ω, P₀ ω = 1) (hH : pr P₀ heads ≠ 0)
    (lc : ∀ x, pr P₁ x = pr P₀ (x ∩ gcs) / pr P₀ gcs) :
    pr P₁ heads =
      P₀ (.H, true) / pr P₀ heads * pr P₀ heads /
        (P₀ (.H, true) / pr P₀ heads * pr P₀ heads + 1 - pr P₀ heads) := by
  have e1 : heads ∩ gcs = {(Coin.H, true)} := by decide
  have e2 : pr P₀ gcs = P₀ (.H, true) + 1 - pr P₀ heads := by
    have : ∑ ω, P₀ ω = P₀ (.H, true) + P₀ (.H, false) + (P₀ (.T, true) + P₀ (.T, false)) := by
      rw [Fintype.sum_prod_type, Coin.sum_eq, Fintype.sum_bool, Fintype.sum_bool]
    rw [pr, pr, gcs, heads, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]
    linarith
  rw [lc, e1, e2, pr, Finset.sum_singleton, div_mul_cancel₀ _ hH]

/-- **Equation (15).** With `Heads ∧ ∼MonRed` and `∼Heads` both of positive credence on Sunday,
`P₁(Heads) < P₀(Heads)`. -/
theorem titelbaum_15 (hsum : ∑ ω, P₀ ω = 1) (hb : 0 < P₀ (.H, false))
    (hr : 0 < P₀ (.H, true)) (hT : pr P₀ heads < 1)
    (lc : ∀ x, pr P₁ x = pr P₀ (x ∩ gcs) / pr P₀ gcs) : pr P₁ heads < pr P₀ heads := by
  have hh : pr P₀ heads = P₀ (.H, true) + P₀ (.H, false) := by
    rw [pr, heads, Finset.sum_pair (by decide)]
  have hH : pr P₀ heads ≠ 0 := by rw [hh]; positivity
  rw [titelbaum_14 hsum hH lc, div_mul_cancel₀ _ hH, div_lt_iff₀ (by linarith)]
  rw [hh] at hT ⊢
  nlinarith

/-- **Equation (16).** A fair coin and an independent fair die: `P₁(Heads) = 1/3`. -/
theorem titelbaum_16 (h : ∀ ω, P₀ ω = 1 / 4)
    (lc : ∀ x, pr P₁ x = pr P₀ (x ∩ gcs) / pr P₀ gcs) : pr P₁ heads = 1 / 3 := by
  have hsum : ∑ ω, P₀ ω = 1 := by
    rw [Fintype.sum_prod_type, Coin.sum_eq, Fintype.sum_bool, Fintype.sum_bool]
    simp only [h]; norm_num
  have hh : pr P₀ heads = 1 / 2 := by
    rw [pr, heads, Finset.sum_pair (by decide), h, h]; norm_num
  rw [titelbaum_14 hsum (by rw [hh]; norm_num) lc, hh, h]
  norm_num

end TB

/-! ## Technicolor Beauty as a tagging -/

section Paper

/-- The colour of the paper (`true` is red): `t` says that Monday is the red paper day, and
Tuesday gets the other colour. The awakenings are `DeSe.awake` (`false` is Monday). -/
def paperCol : Coin → Bool → Bool → Bool := fun _ t s => xor t s

private theorem card_paper (c : Coin) (t col : Bool) :
    ((awake c).filter fun s => paperCol c t s = col).card =
      match c with
      | .H => if t = col then 1 else 0
      | .T => 1 := by
  revert c t col; decide

/-- The coloured papers are a tagging of the awakenings at rate `1/2`. -/
theorem paper_tagging : Tagging (fun _ : Bool => (1 / 2 : ℚ)) awake paperCol (1 / 2) where
  pos _ := by norm_num
  sum_eq_one := by rw [Fintype.sum_bool]; norm_num
  rate_pos := by norm_num
  inj c t := by
    intro a _ b _ h
    revert h
    cases a <;> cases b <;> cases t <;> simp [paperCol]
  rate c col := by
    rw [Fintype.sum_bool]
    simp only [card_paper, card_awake]
    cases c <;> cases col <;> norm_num

variable {θ : ℚ}

/-- The prior of Technicolor Beauty: a coin of chance `θ` and an independent fair die. -/
abbrev tbPrior (θ : ℚ) : Coin × Bool → ℚ := tagPrior (coin θ) fun _ : Bool => (1 / 2 : ℚ)

theorem tbPrior_pos (h0 : 0 < θ) (h1 : θ < 1) (x : Coin × Bool) : 0 < tbPrior θ x :=
  mul_pos (coin_pos h0 h1 x.1) (by norm_num)

/-- **Technicolor Beauty, for every rule that is right in the synchronous case**: after either
colour the credence in heads is `θ / (2 - θ)`; `1/3` for a fair coin. -/
theorem technicolor_of_sync {P : Rule (Coin × Bool) Bool} (hP : P.SyncPrinciple (tbPrior θ))
    (c : Bool) : ∑ t, P.world (tagged awake paperCol c) (.H, t) = θ / (2 - θ) := by
  rw [world_tagged_of_sync hP paper_tagging, elga_awake]

/-- **The HT approach on Technicolor Beauty**: `θ` at `t₀.₅`, before the paper is seen, and
`θ / (2 - θ)` after, whichever colour it is. -/
theorem ht_technicolor (c : Bool) :
    ∑ t, (ht (tbPrior θ)).world (untagged awake) (.H, t) = θ ∧
      ∑ t, (ht (tbPrior θ)).world (tagged awake paperCol c) (.H, t) = θ / (2 - θ) :=
  ⟨by rw [ht_untagged paper_tagging.sum_eq_one, ht_awake], technicolor_of_sync (ht_sync _) c⟩

/-- **The HT approach violates the Sure-Thing Principle in Technicolor Beauty.** The two colours
partition what Beauty can see next, and after each the credence in heads is the same number,
which is not her credence before. The run sets of the two colours overlap (the tails runs lie
in both), which is why Halpern's Theorem 4.3 does not apply. -/
theorem ht_sureThing_fails (h0 : 0 < θ) (h1 : θ < 1) :
    (∀ c, ∑ t, (ht (tbPrior θ)).world (tagged awake paperCol c) (.H, t) = θ / (2 - θ)) ∧
      ∑ t, (ht (tbPrior θ)).world (untagged awake) (.H, t) ≠ θ / (2 - θ) ∧
      ∀ t, (Coin.T, t) ∈
        (tagged awake paperCol true).worlds ∩ (tagged awake paperCol false).worlds := by
  refine ⟨fun c => (ht_technicolor c).2, ?_, fun t => ?_⟩
  · rw [(ht_technicolor true).1]
    intro h
    rw [eq_div_iff (by linarith)] at h
    nlinarith
  · rw [Finset.mem_inter, Evidence.mem_worlds, Evidence.mem_worlds]
    revert t; decide

/-- **§2.6, the argument at `t₀.₅`.** A rule on Technicolor Beauty that conditionalizes on what
it sees and is right in the synchronous case has credence `θ / (2 - θ)` in heads before the
paper is seen. -/
theorem t05_of_CC_of_sync (h0 : 0 < θ) (h1 : θ < 1) {P : Rule (Coin × Bool) Bool}
    (hn : P.Nonneg) (h1' : P.Normalized) (hcc : P.CC) (hP : P.SyncPrinciple (tbPrior θ)) :
    ∑ t, P.world (untagged awake) (.H, t) = θ / (2 - θ) := by
  rw [Finset.sum_congr rfl fun t _ =>
    world_eq_elga_of_CC_of_sync (tbPrior_pos h0 h1) hn h1' hcc hP (untagged awake) (.H, t),
    elga_untagged paper_tagging.sum_eq_one, elga_awake]

end Paper

/-! ## The Relevance-Limiting Thesis -/

section RLT

open ElgaLewis Halpern

variable {θ : ℚ}

/-- **The Relevance-Limiting Thesis is false** for every rule on Lewis's experiment that
conditionalizes on centred evidence and is right in the synchronous case. Between Sunday and
waking Beauty "learns only self-locating information": the same worlds are open. Her credence
in heads goes from `θ` to `θ / (2 - θ)`. -/
theorem relevanceLimiting_false (h0 : 0 < θ) (h1 : θ < 1) {P : Rule Coin Stage} (hn : P.Nonneg)
    (h1' : P.Normalized) (hcc : P.CC) (hP : P.SyncPrinciple (lewisExp θ).prior) :
    (centres (lewisExp θ) hWake).worlds = (centres (lewisExp θ) hSun).worlds ∧
      P.world (centres (lewisExp θ) hSun) .H = θ ∧
      P.world (centres (lewisExp θ) hWake) .H = θ / (2 - θ) ∧ ¬ P.RL := by
  have hπ : ∀ c, 0 < (lewisExp θ).prior c := fun c => by
    cases c <;> simp only [lewisExp] <;> linarith
  have e : ∀ h, P.world (centres (lewisExp θ) h) .H = elgaCred (lewisExp θ) {.H} h := fun h => by
    rw [elgaCred, Finset.sum_singleton]
    exact world_eq_elga_of_CC_of_sync hπ hn h1' hcc hP _ _
  have hw : (centres (lewisExp θ) hWake).worlds = (centres (lewisExp θ) hSun).worlds :=
    (elga_sureThing_fails θ h0 h1).1
  have a := (e hSun).trans (elgaCred_lewis θ).1
  have b := (e hWake).trans (elgaCred_lewis θ).2.1
  refine ⟨hw, a, b, fun hrl => ?_⟩
  have := hrl _ _ hw .H
  rw [a, b, div_eq_iff (by linarith)] at this
  nlinarith

end RLT

end SOA.Papers.Titelbaum
