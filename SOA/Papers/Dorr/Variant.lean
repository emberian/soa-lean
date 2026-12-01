import SOA.Papers.Halpern.Asynchrony

/-!
# Dorr (2002): in defence of Elga

C. Dorr, *Sleeping Beauty: in defence of Elga*, Analysis 62 (2002) 292–296,
doi:10.1093/analys/62.4.292 (`source/dese/dorr2002.pdf`).

## The paper

1. Five claims that "seem very plausible" and are "mutually inconsistent, given the probability
   calculus": (1) `P(HEADS) = 1/2`, (2) `P₊(HEADS) = 1/2`, (3) `P₊(HEADS) = P(HEADS | MONDAY)`,
   (4) `P(HEADS | not-MONDAY) = 0`, (5) `0 < P(MONDAY) < 1`. "Elga advocates giving up (1) …
   Lewis advocates giving up (2)."
2. A variant. Beauty is woken on Monday and on Tuesday whatever the coin. On tails Monday's
   memories are destroyed as before; on heads a weaker drug "merely delays the onset of
   memories from the previous day": the first minute of Tuesday is like Monday, and then "the
   memories of Monday's awakening will come flooding back". Immediately on waking (`Q₋`) the
   four hypotheses `H1, H2, T1, T2` get `1/4` each; after a minute without memories (`Q`) she
   conditionalizes on the negation of `H2`, so `Q(HEADS) = 1/3`.
3. The difference between the variant after a minute and the original on waking "seems utterly
   immaterial", so `P(HEADS) = 1/3` in the original.

## Main results

* `pentad`: the inconsistency, for a regular centred credence and any common value of (1) and
  (2): `P(HEADS) < P(HEADS | MONDAY)`.
* `dorrExp θ`: the variant as a temporal experiment. `centres_dorr`: its information sets.
  `uniform_Qminus`: at `Q₋` every world has two awakenings, so the Elga and HT approaches agree
  (Halpern's Lemma 3.1), and both give heads its chance (`elgaCred_dorr`, `htCred_dorr`).
* `dorr_argument`: **a stream theory that is sure to continue, gives heads its chance at `Q₋`
  and is indifferent between the days, gives `θ / (2 - θ)` at `Q`.** The conditionalization on
  "not `H2`" is the passage to a longer history. `dorr_census`: the census bridge, Lewis's rule,
  meets the hypotheses: **in the variant Lewis's rule is a thirder.**
* `htCred_dorr`: the HT approach (Meacham, Bostrom) stays at `θ` after the minute.
* `lewis_not_supervenient`: the last step. The waking state of the original and the state `Q`
  of the variant have the same prior and the same number of awakenings in each world, and the
  census bridge gives `θ` in one and `θ / (2 - θ)` in the other. The Elga and HT approaches are
  functions of the prior and the numbers of awakenings and give the same answer in both
  (`elga_supervenient`, `ht_supervenient`). What Lewis's rule gives up, in exchange for
  conditionalization and (L1), is that the credence depends only on the present evidence.

## Fidelity

* **The pentad.** Proved in centred form: `P` regular on `H1, T1, T2` (this is (4) and (5)), and
  (3) read as `P₊(HEADS) = P(H1) / (P(H1) + P(T1))`. The general form over information sets is
  `DeSe.not_CC_sync_RL`.
* **`Q₋`.** Source: "only one answer to this question is remotely credible:
  `Q₋(H1) = Q₋(H2) = Q₋(T1) = Q₋(T2) = 1/4`". For a coin of chance `θ` the hypothesis of
  `dorr_argument` is `θ/2, θ/2, (1-θ)/2, (1-θ)/2`: calibration and indifference between the
  days. Both are needed: `dorr_argument_needs_indifference` gives a calibrated bridge with
  another answer.
* **The model.** `tue1` on heads remembers `[sunday, wake, flood]`: a lineage has one parent per
  stage, so the returning memories of Monday are an observation (`flood`), not a second
  parent. Only the difference between `flood` and `quiet` is used.
* **The last step** is not a theorem and is not proved. `lewis_not_supervenient` states exactly
  what accepting it rules out. The sorites over weaker and weaker drugs is not formalised.

## References

* C. Dorr, as above.
* A. Elga, *Self-locating belief and the Sleeping Beauty problem*, Analysis 60 (2000) 143–147;
  D. Lewis, *Sleeping Beauty: reply to Elga*, Analysis 61 (2001) 171–176 (`source/canon`).
-/

open Finset

namespace SOA.Papers.Dorr

open SOA.Problems SOA.Papers.DeSe SOA.Papers.Halpern

/-! ## The five claims -/

/-- **Dorr's pentad.** For a regular credence over `H1, T1, T2`, the credence in heads is below
the credence in heads given Monday. So (1) and (2) cannot both be `1/2`, or both be any other
number, given (3), (4) and (5). -/
theorem pentad {P : ElgaLewis.Centre → ℚ} (hpos : ∀ c, 0 < P c)
    (hsum : P .H1 + P .T1 + P .T2 = 1) : P .H1 < P .H1 / (P .H1 + P .T1) := by
  have h1 := hpos .H1
  have h2 := hpos .T1
  have h3 := hpos .T2
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- No regular credence satisfies (1)–(3) with a common value. -/
theorem not_pentad (x : ℚ) :
    ¬ ∃ P : ElgaLewis.Centre → ℚ, (∀ c, 0 < P c) ∧ P .H1 + P .T1 + P .T2 = 1 ∧ P .H1 = x ∧
      P .H1 / (P .H1 + P .T1) = x := by
  rintro ⟨P, hpos, hsum, h1, h2⟩
  have := pentad hpos hsum
  rw [h2, h1] at this
  exact lt_irrefl _ this

/-! ## The variant -/

/-- The stages of the variant. -/
inductive Stage
  /-- Sunday. -/
  | sun
  /-- Monday, the first minute after waking. -/
  | mon0
  /-- Monday, a minute later. -/
  | mon1
  /-- Tuesday, the first minute after waking. -/
  | tue0
  /-- Tuesday, a minute later. -/
  | tue1
  deriving DecidableEq

instance : Fintype Stage :=
  ⟨{.sun, .mon0, .mon1, .tue0, .tue1}, by rintro (_ | _ | _ | _ | _) <;> simp⟩

/-- What a stage can observe. -/
inductive Obs
  /-- Sunday: the briefing. -/
  | sunday
  /-- An awakening. -/
  | wake
  /-- A minute has passed and no memories of an earlier awakening have returned. -/
  | quiet
  /-- The memories of Monday come flooding back. -/
  | flood
  deriving DecidableEq

instance : Fintype Obs := ⟨{.sunday, .wake, .quiet, .flood}, by rintro (_ | _ | _ | _) <;> simp⟩

/-- Physical continuity. -/
def bodyLineage : Lineage Stage where
  parent
    | .sun => none
    | .mon0 => some .sun
    | .mon1 => some .mon0
    | .tue0 => some .mon1
    | .tue1 => some .tue0
  rank
    | .sun => 0
    | .mon0 => 1
    | .mon1 => 2
    | .tue0 => 3
    | .tue1 => 4
  rank_lt := by
    rintro (_ | _ | _ | _ | _) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> simp

/-- Psychological continuity: on Tuesday she starts from Sunday's memories under either drug. -/
def memLineage : Lineage Stage where
  parent
    | .sun => none
    | .mon0 => some .sun
    | .mon1 => some .mon0
    | .tue0 => some .sun
    | .tue1 => some .tue0
  rank
    | .sun => 0
    | .mon0 => 1
    | .mon1 => 2
    | .tue0 => 3
    | .tue1 => 4
  rank_lt := by
    rintro (_ | _ | _ | _ | _) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> simp

/-- What each stage observes: after a minute on Tuesday the weak drug (heads) lets Monday's
memories return. -/
def obs : Coin → Stage → Obs
  | _, .sun => .sunday
  | _, .mon0 => .wake
  | _, .mon1 => .quiet
  | _, .tue0 => .wake
  | .H, .tue1 => .flood
  | .T, .tue1 => .quiet

/-- Dorr's variant with a coin of chance `θ` for heads. -/
def dorrExp (θ : ℚ) : Experiment Coin Stage Obs where
  prior
    | .H => θ
    | .T => 1 - θ
  stages _ := univ
  body _ := bodyLineage
  memory _ := memLineage
  obs := obs

/-- Sunday. -/
abbrev hSun : List Obs := [.sunday]
/-- Just awakened: the time of `Q₋`. -/
abbrev hWake : List Obs := [.sunday, .wake]
/-- A minute later, no memories of Monday: the time of `Q`. -/
abbrev hQuiet : List Obs := [.sunday, .wake, .quiet]

variable (θ : ℚ)

/-- The information sets of the variant. -/
theorem centres_dorr (c : Coin) :
    centres (dorrExp θ) hSun c = {.sun} ∧ centres (dorrExp θ) hWake c = {.mon0, .tue0} ∧
      centres (dorrExp θ) hQuiet c =
        (match c with
          | .H => {.mon1}
          | .T => {.mon1, .tue1}) := by
  refine ⟨?_, ?_, ?_⟩
  · change (univ : Finset Stage).filter (fun s => (memLineage.chain s).map (obs c) = hSun) = _
    cases c <;> decide
  · change (univ : Finset Stage).filter (fun s => (memLineage.chain s).map (obs c) = hWake) = _
    cases c <;> decide
  · change (univ : Finset Stage).filter (fun s => (memLineage.chain s).map (obs c) = hQuiet) = _
    cases c <;> decide

/-- **At `Q₋` every world has two awakenings.** -/
theorem uniform_Qminus : (centres (dorrExp θ) hWake).Uniform := by
  intro c _ c' _
  rw [(centres_dorr θ c).2.1, (centres_dorr θ c').2.1]

/-- **The Elga approach in the variant**: `θ` at `Q₋`, `θ / (2 - θ)` at `Q`. -/
theorem elgaCred_dorr :
    elgaCred (dorrExp θ) {.H} hWake = θ ∧ elgaCred (dorrExp θ) {.H} hQuiet = θ / (2 - θ) := by
  have p1 : (dorrExp θ).prior .H = θ := rfl
  have p2 : (dorrExp θ).prior .T = 1 - θ := rfl
  refine ⟨?_, ?_⟩
  · rw [elgaCred, Finset.sum_singleton, elga_world, elgaMass, Coin.sum_eq,
      (centres_dorr θ .H).2.1, (centres_dorr θ .T).2.1, p1, p2,
      Finset.card_pair (by decide)]
    push_cast
    rw [show θ * 2 + (1 - θ) * 2 = 2 by ring]
    ring
  · rw [elgaCred, Finset.sum_singleton, elga_world, elgaMass, Coin.sum_eq,
      (centres_dorr θ .H).2.2, (centres_dorr θ .T).2.2, p1, p2]
    simp only [Finset.card_singleton, Finset.card_pair (show Stage.mon1 ≠ Stage.tue1 by decide)]
    push_cast
    congr 1 <;> ring

/-- **The HT approach in the variant**: `θ` at `Q₋` and still `θ` at `Q`. -/
theorem htCred_dorr :
    htCred (dorrExp θ) {.H} hWake = θ ∧ htCred (dorrExp θ) {.H} hQuiet = θ := by
  have p1 : (dorrExp θ).prior .H = θ := rfl
  have p2 : (dorrExp θ).prior .T = 1 - θ := rfl
  have key : ∀ h : List Obs, (∀ c, (centres (dorrExp θ) h c).Nonempty) →
      htCred (dorrExp θ) {.H} h = θ := by
    intro h hh
    have hw : (centres (dorrExp θ) h).worlds = univ := by ext c; simp [hh c]
    rw [htCred, Finset.sum_singleton, ht_world, ite_eq_left (hh _), htMass, hw, Coin.sum_eq,
      p1, p2, show θ + (1 - θ) = 1 by ring, div_one]
  refine ⟨key _ fun c => ?_, key _ fun c => ?_⟩
  · rw [(centres_dorr θ c).2.1]; simp
  · rw [(centres_dorr θ c).2.2]; cases c <;> simp

/-! ### Stream theories on the variant -/

theorem threads_memory (c : Coin) :
    threads (dorrExp θ) (dorrExp θ).memory c = {.mon1, .tue1} := by
  change memLineage.leaves univ = _
  decide

theorem stream_memory :
    (∀ c, stream (dorrExp θ) (dorrExp θ).memory c .mon1 = hQuiet) ∧
      stream (dorrExp θ) (dorrExp θ).memory .H .tue1 = [.sunday, .wake, .flood] ∧
      stream (dorrExp θ) (dorrExp θ).memory .T .tue1 = hQuiet :=
  ⟨fun c => by cases c <;> rfl, rfl, rfl⟩

/-- The weights of a bridge on the four hypotheses `H1, H2, T1, T2`. -/
abbrev wH1 (b : Bridge Coin Stage) : ℚ := b.sel .H .mon1
/-- The weight of `H2`. -/
abbrev wH2 (b : Bridge Coin Stage) : ℚ := b.sel .H .tue1
/-- The weight of `T1`. -/
abbrev wT1 (b : Bridge Coin Stage) : ℚ := b.sel .T .mon1
/-- The weight of `T2`. -/
abbrev wT2 (b : Bridge Coin Stage) : ℚ := b.sel .T .tue1

theorem cred_wake (b : Bridge Coin Stage) :
    cred (dorrExp θ) (dorrExp θ).memory b {.H} hWake =
      θ * (wH1 b + wH2 b) / (θ * (wH1 b + wH2 b) + (1 - θ) * (wT1 b + wT2 b)) := by
  have p1 : (dorrExp θ).prior .H = θ := rfl
  have p2 : (dorrExp θ).prior .T = 1 - θ := rfl
  have q1 : hWake <+: hQuiet := by decide
  have q2 : hWake <+: [Obs.sunday, .wake, .flood] := by decide
  obtain ⟨s1, s2, s3⟩ := stream_memory θ
  rw [cred, rho, rho, Finset.sum_singleton, Coin.sum_eq, threads_memory, threads_memory,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide), s1, s1, s2, s3, p1, p2,
    ite_eq_left q1, ite_eq_left q2, ite_eq_left q1, ite_eq_left q1]

theorem cred_quiet (b : Bridge Coin Stage) :
    cred (dorrExp θ) (dorrExp θ).memory b {.H} hQuiet =
      θ * wH1 b / (θ * wH1 b + (1 - θ) * (wT1 b + wT2 b)) := by
  have p1 : (dorrExp θ).prior .H = θ := rfl
  have p2 : (dorrExp θ).prior .T = 1 - θ := rfl
  have q1 : hQuiet <+: hQuiet := by decide
  have q2 : ¬ hQuiet <+: [Obs.sunday, .wake, .flood] := by decide
  obtain ⟨s1, s2, s3⟩ := stream_memory θ
  rw [cred, rho, rho, Finset.sum_singleton, Coin.sum_eq, threads_memory, threads_memory,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide), s1, s1, s2, s3, p1, p2,
    ite_eq_left q1, ite_eq_right q2, add_zero, ite_eq_left q1, ite_eq_left q1]

variable {θ}

/-- **Dorr's argument.** A bridge on the variant that gives positive weight to the four
hypotheses, is indifferent between the days in each world, and gives heads its chance at `Q₋`,
gives heads `θ / (2 - θ)` at `Q`: `1/3` for a fair coin. -/
theorem dorr_argument (h0 : 0 < θ) (h1 : θ < 1) {b : Bridge Coin Stage}
    (hb : b.PosOn (dorrExp θ) (dorrExp θ).memory) (indH : wH1 b = wH2 b) (indT : wT1 b = wT2 b)
    (cal : cred (dorrExp θ) (dorrExp θ).memory b {.H} hWake = θ) :
    cred (dorrExp θ) (dorrExp θ).memory b {.H} hQuiet = θ / (2 - θ) := by
  have a1 : 0 < wH1 b := hb .H .mon1 (by rw [threads_memory]; simp)
  have a3 : 0 < wT1 b := hb .T .mon1 (by rw [threads_memory]; simp)
  have h1' : 0 < 1 - θ := by linarith
  rw [cred_wake, ← indH, ← indT, div_eq_iff (by positivity)] at cal
  have e : wH1 b = wT1 b := by
    have : θ * (1 - θ) * (wH1 b - wT1 b) = 0 := by linear_combination (1 / 2 : ℚ) * cal
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (mul_pos h0 h1').ne'
    · linarith
  rw [cred_quiet, ← indT, e, div_eq_div_iff (by positivity) (by linarith)]
  ring

/-- **In the variant Lewis's rule is a thirder.** The census bridge satisfies the hypotheses of
`dorr_argument`: heads has its chance on Sunday and at `Q₋`, and `θ / (2 - θ)` at `Q`. -/
theorem dorr_census (h0 : 0 < θ) (h1 : θ < 1) :
    cred (dorrExp θ) (dorrExp θ).memory (census (dorrExp θ) (dorrExp θ).memory) {.H} hWake = θ ∧
      cred (dorrExp θ) (dorrExp θ).memory (census (dorrExp θ) (dorrExp θ).memory) {.H} hQuiet =
        θ / (2 - θ) := by
  have hs : ∀ c t, (census (dorrExp θ) (dorrExp θ).memory).sel c t = 1 / 2 := fun c t => by
    simp only [census, threads_memory]
    rw [Finset.card_pair (by decide)]; norm_num
  have cal : cred (dorrExp θ) (dorrExp θ).memory (census (dorrExp θ) (dorrExp θ).memory)
      {.H} hWake = θ := by
    rw [cred_wake]; simp only [wH1, wH2, wT1, wT2, hs]
    rw [div_eq_iff (by norm_num)]; ring
  exact ⟨cal, dorr_argument h0 h1 (fun c t _ => by rw [hs]; norm_num)
    (by simp only [wH1, wH2, hs]) (by simp only [wT1, wT2, hs]) cal⟩

/-- **Indifference between the days is needed**: a bridge calibrated at `Q₋` that weighs `H2`
three times `H1` gives heads `θ / (4 - 3θ)` at `Q`, not `θ / (2 - θ)`. -/
theorem dorr_argument_needs_indifference (h0 : 0 < θ) (h1 : θ < 1) :
    let b : Bridge Coin Stage := ⟨fun c s =>
      match c, s with
      | .H, .mon1 => 1 / 2
      | .H, .tue1 => 3 / 2
      | _, _ => 1⟩
    cred (dorrExp θ) (dorrExp θ).memory b {.H} hWake = θ ∧
      cred (dorrExp θ) (dorrExp θ).memory b {.H} hQuiet = θ / (4 - 3 * θ) ∧
      θ / (4 - 3 * θ) ≠ θ / (2 - θ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cred_wake]; simp only [wH1, wH2, wT1, wT2]
    rw [show θ * (1 / 2 + 3 / 2) + (1 - θ) * (1 + 1) = 2 by ring]; ring
  · rw [cred_quiet]; simp only [wH1, wT1, wT2]
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  · rw [Ne, div_eq_div_iff (by linarith) (by linarith)]
    intro h
    have : θ * (1 - θ) = 0 := by linear_combination (-1 / 2 : ℚ) * h
    exact (mul_pos h0 (by linarith)).ne' this

/-! ### The last step: does the credence depend on the present evidence only? -/

open ElgaLewis in
/-- The state `Q` of the variant and the waking state of the original have the same number of
awakenings in each world, and the same prior. -/
theorem stageCount_eq (c : Coin) :
    stageCount (dorrExp θ) c hQuiet = stageCount (lewisExp θ) c ElgaLewis.hWake ∧
      (dorrExp θ).prior c = (lewisExp θ).prior c := by
  refine ⟨?_, by cases c <;> rfl⟩
  rw [← card_centres, ← card_centres, (centres_dorr θ c).2.2, (centres_lewis θ c).2.1]
  cases c
  · rfl
  · rw [Finset.card_pair (by decide), Finset.card_pair (by decide)]

open ElgaLewis in
/-- The Elga approach gives the two states the same credence. -/
theorem elga_supervenient :
    elgaCred (dorrExp θ) {.H} hQuiet = elgaCred (lewisExp θ) {.H} ElgaLewis.hWake := by
  rw [(elgaCred_dorr θ).2, (elgaCred_lewis θ).2.1]

open ElgaLewis in
/-- The HT approach gives the two states the same credence. -/
theorem ht_supervenient :
    htCred (dorrExp θ) {.H} hQuiet = htCred (lewisExp θ) {.H} ElgaLewis.hWake := by
  rw [(htCred_dorr θ).2, (htCred_lewis θ).2.1]

open ElgaLewis in
/-- **Lewis's rule does not depend on the present evidence only.** The census bridge gives the
state `Q` of the variant `θ / (2 - θ)` and the waking state of the original `θ`, although the
two have the same prior and the same awakenings (`stageCount_eq`). Dorr's premise that the
difference is immaterial is what the rule denies. -/
theorem lewis_not_supervenient (h0 : 0 < θ) (h1 : θ < 1) :
    cred (dorrExp θ) (dorrExp θ).memory (census (dorrExp θ) (dorrExp θ).memory) {.H} hQuiet ≠
      credRule θ (census (lewisExp θ) (lewisExp θ).memory) {.H} ElgaLewis.hWake := by
  obtain ⟨⟨P, cg⟩, pp, l1, -⟩ := lewis_census θ h0 h1
  rw [(dorr_census h0 h1).2, (lewis_argument h0 cg pp l1).1]
  intro h
  rw [div_eq_iff (by linarith)] at h
  nlinarith

end SOA.Papers.Dorr
