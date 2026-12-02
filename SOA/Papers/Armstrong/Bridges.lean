import SOA.Papers.Armstrong.Impossibility
import SOA.Problems.StreamMixture

set_option autoImplicit false

/-!
# Armstrong's desiderata and the stream theories of temporal bridges

Companion to `Armstrong/Impossibility.lean`: where the theories that `SOA/Problems` builds from
temporal bridges sit with respect to Armstrong's three desiderata on Duplicate Sleeping Beauty.

## Where stream theories sit (on `SOA/Problems` and `SOA/Stream`)

Duplicate Sleeping Beauty is the temporal experiment `Problems.Duplication.dup`: a Sunday stage
that forks. `DSB.setup` is that experiment in Armstrong's vocabulary: its counts are the stage
counts (`DSB.count_eq_stageCount`), its lives the thread streams (`DSB.life_eq_stream`), its SIA
is SIA over stages (`DSB.sia_eq`). A bridge of the experiment gives two theories:

* `DSB.sureTheory b`: the bridge read on threads (`rho`): a program that follows Sunday's Beauty
  to the end of a life. It satisfies total probability (`totalProbability_sureTheory`) and,
  with positive weights, regularity, so it **violates Simple Bayes**
  (`not_simpleBayes_sureTheory`). The census breaks it on Tuesday (`census_tuesday`: `2/3`
  against `1/2`) and keeps it on Sunday (`census_sunday`). The backward slot bridge, Armstrong's
  "SIA over full future histories", breaks it on Sunday (`address_sunday`: `1/3`).
* `DSB.haltTheory b`: the bridge read on every stage (`rhoAll`): a program that may stop.
  `totalProbability_haltTheory_iff`: a nonnegative bridge satisfies Armstrong's law of total
  probability iff it never stops before the end of a life. This is the semimeasure-defect
  statement (the room labels exhaust the weight iff none sits on a stage that is not a leaf),
  proved for this experiment only. The forward slot bridge
  (`Problems.Duplication.forwardAddress`: follow Sunday's Beauty to a room, halt if it is empty)
  satisfies Simple Bayes and regularity and violates total probability
  (`forward_pair`): its probability of waking is `3/4` (`haltTheory_forward_monday`). Its
  conditionals in heads are SIA's at every history of the experiment
  (`haltTheory_forward_div_eq_sia`), and the desideratum it drops and the place it drops it
  agree with Armstrong: "SIA breaks the law of total probability and the martingale from Sunday
  to Monday".

  The mechanism is not Armstrong's. This theory **is the census theory of his inert-duplicate
  problem** (`haltTheory_forward_eq_inert_census`): values `1/2`, `1/4`, and `1/4` on a stream
  that ends on Sunday. Of that move he writes that it "works (in as much as redefining the
  problem to be a different problem can be considered to work) because they are not attacking
  the mutual exclusivity of `h₁` and `h₂`, but the exhaustiveness". In Duplicate Sleeping Beauty
  no agent has a history that ends on Sunday, so the forward theory fails total probability by
  denying his key assumption 1 ("every history ends with Sleeping Beauty observing her room"),
  not by failing additivity. A `Theory` cannot express "my history is exactly `h`", so "an
  impossible event gets probability `0`" is not among the desiderata here.
* `ofReal_rhoAll_eq_mixture`: in the vocabulary of `SOA/Stream`, the stream weight of a bridge
  that may stop is the mixture of the streams of all stages, the stopped ones included.

So the three desiderata sort the stream theories of this problem: a sure-to-continue bridge
keeps total probability, and then drops Simple Bayes if its weights are positive on every copy
(`not_simpleBayes_sureTheory`) or regularity if they vanish on one (`roomA_pair` keeps Simple
Bayes that way); a bridge that stops drops total probability, and may or may not keep Simple
Bayes (the forward slot bridge does). Nothing here is a statement about a universal machine's
`M`.

The generic statement here is `ofReal_rhoAll_eq_mixture` (any `Experiment`); everything else is
about Duplicate Sleeping Beauty.
-/

open Finset

namespace SOA.Papers.Armstrong.Impossibility

open SOA.Problems

namespace DSB

open SOA.Problems.Duplication

/-! ### The setup is the temporal experiment

`setup` was built with `Setup.ofSplit`. Its data are those of `Problems.Duplication.dup`. -/

/-- The history of a stage of `dup`. -/
def hist : Stage → List Obs
  | .sun => hSun
  | .mon _ => hMon
  | .tue r => hTue r

theorem stream_eq (c : Coin) (s : Stage) : stream dup dup.memory c s = hist s := by
  cases s <;> rfl

theorem recall_eq (c : Coin) (s : Stage) : dup.recall c s = hist s := stream_eq c s

/-- The lives of the setup are the streams of the threads. -/
theorem life_eq_stream (c : Coin) (r : Side) :
    setup.life c r = stream dup dup.memory c (.tue r) := rfl

/-- The agents of the setup are the threads of the experiment. -/
theorem threads_eq (c : Coin) : threads dup dup.memory c = (occupants c).image Stage.tue := by
  cases c <;> decide

/-- **Armstrong's count is the number of stages that remember the history.** -/
theorem count_eq_stageCount (c : Coin) {h : List Obs} (hh : h ≠ []) :
    setup.count c h = stageCount dup c h := by
  by_cases h1 : h = hSun
  · subst h1; cases c <;> decide
  by_cases h2 : h = hMon
  · subst h2; cases c <;> decide
  by_cases h3 : h = hTue .A
  · subst h3; cases c <;> decide
  by_cases h4 : h = hTue .B
  · subst h4; cases c <;> decide
  have hl : ¬ 0 < setup.count c h := fun hc => by
    rcases count_pos_iff.1 hc with h | h | h | h | ⟨-, h⟩ <;> contradiction
  have hr : ∀ s, dup.recall c s ≠ h := fun s => by
    rw [recall_eq]
    rintro rfl
    rcases s with _ | r | r
    · exact h1 rfl
    · exact h2 rfl
    · cases r
      · exact h3 rfl
      · exact h4 rfl
  rw [stageCount, Finset.filter_false_of_mem (fun s _ => hr s), card_empty]
  omega

/-- **The setup's SIA is SIA over stages** (`Problems.sia`), at every nonempty history. -/
theorem sia_eq (E : Finset Coin) {h : List Obs} (hh : h ≠ []) :
    setup.sia E h = ((Problems.sia dup E h : ℚ) : ℝ) := by
  simp only [Setup.sia, Problems.sia, count_eq_stageCount _ hh, prior_eq, Duplication.prior_eq]
  push_cast
  rfl

/-! ### Where stream theories sit: bridges that are sure to continue

`sureTheory b` reads the bridge `b` on the threads, as `rho` and `cred` do: the weight of the
program "follow Sunday's Beauty into room `r` and output her whole life" is `b.sel c (tue r)`. -/

/-- The theory of a bridge read on threads: `Q(E, h) ∝ rho E h`. -/
noncomputable def sureTheory (b : Bridge Coin Stage) : Theory Coin Obs :=
  Theory.ofWeights fun c h => ((rho dup dup.memory b {c} h : ℚ) : ℝ)

/-- The stream weight of a single world is the weight through the lives of the setup. -/
theorem rho_singleton (b : Bridge Coin Stage) (c : Coin) (h : List Obs) :
    ((rho dup dup.memory b {c} h : ℚ) : ℝ) =
      setup.through (fun c r => setup.prior c * ((b.sel c (.tue r) : ℚ) : ℝ)) c h := by
  rw [rho, sum_singleton, threads_eq, sum_image (fun _ _ _ _ h => Stage.tue.inj h), through_eq]
  simp only [stream_eq, hist, Duplication.prior_eq, prior_eq]
  push_cast
  rw [mul_sum]
  exact sum_congr rfl fun r _ => by split_ifs <;> simp

/-- **A sure-to-continue bridge is a stream theory of the setup**, with weight
`p(c) · b.sel c (tue r)` on the life of the copy in room `r`. -/
theorem sureTheory_eq_streamTheory (b : Bridge Coin Stage) :
    sureTheory b = setup.streamTheory fun c r => setup.prior c * ((b.sel c (.tue r) : ℚ) : ℝ) := by
  unfold sureTheory Setup.streamTheory
  congr 1
  funext c h
  exact rho_singleton b c h

theorem sum_rho_singleton (b : Bridge Coin Stage) (E : Finset Coin) (h : List Obs) :
    ∑ c ∈ E, ((rho dup dup.memory b {c} h : ℚ) : ℝ) = ((rho dup dup.memory b E h : ℚ) : ℝ) := by
  simp only [rho, sum_singleton]
  push_cast
  rfl

section Sure

variable {b : Bridge Coin Stage} (hb : b.PosOn dup dup.memory)
include hb

theorem sureWeight_pos :
    ∀ c, ∀ r ∈ setup.present c, 0 < setup.prior c * ((b.sel c (.tue r) : ℚ) : ℝ) := by
  intro c r hr
  refine mul_pos (setup.prior_pos c) ?_
  have : Stage.tue r ∈ threads dup dup.memory c := by
    rw [threads_eq]; exact mem_image_of_mem _ hr
  exact_mod_cast hb c _ this

theorem sum_rho_nil_ne_zero : ∑ c, ((rho dup dup.memory b {c} [] : ℚ) : ℝ) ≠ 0 := by
  simp only [rho_singleton]
  exact (Setup.sum_through_nil_pos (sureWeight_pos hb) ⟨.H, by simp⟩).ne'

/-- **A sure-to-continue bridge satisfies total probability**: its weights are on complete
lives, and a life passes through exactly one member of a partition. -/
theorem totalProbability_sureTheory : TotalProbability setup (sureTheory b) := by
  rw [sureTheory_eq_streamTheory]
  refine Setup.totalProbability_streamTheory _ ?_
  have := sum_rho_nil_ne_zero hb
  simpa only [rho_singleton] using this

/-- **A sure-to-continue bridge with positive weights is regular.** -/
theorem regular_sureTheory : Regular setup (sureTheory b) := by
  rw [sureTheory_eq_streamTheory]
  exact Setup.regular_streamTheory (sureWeight_pos hb) ⟨.H, by simp⟩

/-- **Every sure-to-continue bridge violates Simple Bayes** somewhere in Duplicate Sleeping
Beauty, whatever its (positive) weights; in particular every mixture of such bridges does
(`posOn_mix`). -/
theorem not_simpleBayes_sureTheory : ¬ SimpleBayes setup (sureTheory b) := fun h =>
  no_desiderata ⟨_, h, regular_sureTheory hb, totalProbability_sureTheory hb⟩

/-- The conditionals of `sureTheory` are the credences `cred` of `SOA/Problems`. -/
theorem sureTheory_div (E : Finset Coin) (h : List Obs) :
    sureTheory b E h / sureTheory b univ h = ((cred dup dup.memory b E h : ℚ) : ℝ) := by
  rw [sureTheory, ofWeights_div (sum_rho_nil_ne_zero hb), sum_rho_singleton, sum_rho_singleton,
    cred]
  push_cast
  rfl

end Sure

/-- A mixture of bridges with positive thread weights has positive thread weights. -/
theorem posOn_mix {b b' : Bridge Coin Stage} (hb : b.PosOn dup dup.memory)
    (hb' : b'.PosOn dup dup.memory) {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) :
    (Bridge.mix x y b b').PosOn dup dup.memory := by
  intro c t ht
  have h1 := hb c t ht
  have h2 := hb' c t ht
  simp only [Bridge.mix]
  rcases hx.lt_or_eq with hx' | rfl
  · have := mul_pos hx' h1
    have := mul_nonneg hy h2.le
    linarith
  · have hy' : 0 < y := by linarith
    have := mul_pos hy' h2
    linarith

theorem census_posOn : (census dup dup.memory).PosOn dup dup.memory := census_calibrated.1

theorem address_posOn : (address : Bridge Coin Stage).PosOn dup dup.memory :=
  fun _ _ _ => one_pos

theorem bayes_H_hTue_A : setup.bayes {.H} (hTue .A) = 1 / 2 := by
  simp [Setup.bayes, evidence_hTue_A, occurs_hTue, prior_eq]

theorem bayes_H_hSun : setup.bayes {.H} hSun = 1 / 2 := by
  simp only [Setup.bayes, Setup.evidence, Setup.occurs, count_hSun, prior_eq, Coin.sum_eq,
    sum_singleton]
  norm_num

/-- **The census (SSA) breaks Simple Bayes on Tuesday**: after seeing room `A` it gives heads
`2/3`, where Simple Bayes gives `1/2`. (Armstrong: "SSA typically [...] breaks simple Bayes on
Tuesday (it is fully martingale consistent).") -/
theorem census_tuesday :
    sureTheory (census dup dup.memory) {.H} (hTue .A) /
        sureTheory (census dup dup.memory) univ (hTue .A) = 2 / 3 ∧
      setup.bayes {.H} (hTue .A) = 1 / 2 := by
  refine ⟨?_, bayes_H_hTue_A⟩
  rw [sureTheory_div census_posOn,
    cred_tue_A_of_calibrated census_calibrated.1 census_calibrated.2.1 census_calibrated.2.2]
  norm_num

/-- **The census keeps Simple Bayes on Sunday**: `Q(H | h₀) = 1/2`. -/
theorem census_sunday :
    sureTheory (census dup dup.memory) {.H} hSun / sureTheory (census dup dup.memory) univ hSun
      = 1 / 2 := by
  rw [sureTheory_div census_posOn]
  have := census_calibrated.2.1
  rw [Calibrated] at this
  rw [this]; norm_num

/-- **Regularity + total probability, without Simple Bayes**: the census. -/
theorem census_pair :
    Regular setup (sureTheory (census dup dup.memory)) ∧
      TotalProbability setup (sureTheory (census dup dup.memory)) ∧
      ¬ SimpleBayes setup (sureTheory (census dup dup.memory)) :=
  ⟨regular_sureTheory census_posOn, totalProbability_sureTheory census_posOn,
    not_simpleBayes_sureTheory census_posOn⟩

/-- **The backward slot bridge breaks Simple Bayes on Sunday**: weight one on each complete
life gives the untossed fair coin `1/3`. (Armstrong: "SIA over full future histories breaks
simple Bayes on Sunday, giving `1/3` probability to Heads for a fair coin that is not yet
tossed".) After the label it agrees with Simple Bayes. -/
theorem address_sunday :
    sureTheory address {.H} hSun / sureTheory address univ hSun = 1 / 3 ∧
      setup.bayes {.H} hSun = 1 / 2 ∧
      sureTheory address {.H} (hTue .A) / sureTheory address univ (hTue .A) = 1 / 2 := by
  refine ⟨?_, bayes_H_hSun, ?_⟩
  · rw [sureTheory_div address_posOn, cred_sun_address]; norm_num
  · rw [sureTheory_div address_posOn, cred_tue_A_address]; norm_num

/-! ### Where stream theories sit: bridges that may stop

`haltTheory b` reads the bridge on every stage, as `rhoAll` and `credAll` do: `b.sel c s` is the
weight of the program that outputs the stream of stage `s` and then ends. -/

/-- The theory of a bridge that may stop at any stage: `Q(E, h) ∝ rhoAll E h`. -/
noncomputable def haltTheory (b : Bridge Coin Stage) : Theory Coin Obs :=
  Theory.ofWeights fun c h => ((rhoAll dup dup.memory b {c} h : ℚ) : ℝ)

theorem sum_rhoAll_singleton (b : Bridge Coin Stage) (E : Finset Coin) (h : List Obs) :
    ∑ c ∈ E, ((rhoAll dup dup.memory b {c} h : ℚ) : ℝ) =
      ((rhoAll dup dup.memory b E h : ℚ) : ℝ) := by
  simp only [rhoAll, sum_singleton]
  push_cast
  rfl

/-- The value of `haltTheory`. -/
theorem haltTheory_apply (b : Bridge Coin Stage) (E : Finset Coin) (h : List Obs) :
    haltTheory b E h =
      ((rhoAll dup dup.memory b E h : ℚ) : ℝ) / ((rhoAll dup dup.memory b univ [] : ℚ) : ℝ) := by
  rw [haltTheory, Theory.ofWeights, sum_rhoAll_singleton, sum_rhoAll_singleton]

/-- For a bridge that never stops the two readings agree. -/
theorem haltTheory_eq_sureTheory {b : Bridge Coin Stage} (hb : b.LeafOnly dup dup.memory) :
    haltTheory b = sureTheory b := by
  unfold haltTheory sureTheory
  congr 1
  funext c h
  rw [rhoAll_eq_rho dup dup.memory hb]

theorem sum_stages_H (f : Stage → ℚ) :
    ∑ s ∈ dup.stages .H, f s = f .sun + f (.mon .A) + f (.tue .A) := by
  change ∑ s ∈ ({.sun, .mon .A, .tue .A} : Finset Stage), f s = _
  rw [sum_insert (by decide), sum_pair (by decide), add_assoc]

theorem sum_stages_T (f : Stage → ℚ) :
    ∑ s ∈ dup.stages .T, f s =
      f .sun + f (.mon .A) + f (.mon .B) + f (.tue .A) + f (.tue .B) := by
  change ∑ s ∈ ({.sun, .mon .A, .mon .B, .tue .A, .tue .B} : Finset Stage), f s = _
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_pair (by decide)]
  ring

/-- The total weight of a bridge that may stop. -/
theorem rhoAll_univ_nil (b : Bridge Coin Stage) :
    rhoAll dup dup.memory b univ [] =
      1 / 2 * (b.sel .H .sun + b.sel .H (.mon .A) + b.sel .H (.tue .A)) +
      1 / 2 * (b.sel .T .sun + b.sel .T (.mon .A) + b.sel .T (.mon .B) + b.sel .T (.tue .A) +
        b.sel .T (.tue .B)) := by
  simp only [rhoAll, Coin.sum_eq, sum_stages_H, sum_stages_T, List.nil_prefix, ite_true,
    Duplication.prior_eq]

/-- The weight that reaches Tuesday. -/
theorem rhoAll_univ_hTue (b : Bridge Coin Stage) :
    rhoAll dup dup.memory b univ (hTue .A) + rhoAll dup dup.memory b univ (hTue .B) =
      1 / 2 * b.sel .H (.tue .A) + 1 / 2 * (b.sel .T (.tue .A) + b.sel .T (.tue .B)) := by
  have e : ∀ (r : Side) (s : Stage), (hTue r <+: hist s) = (s = .tue r) := by
    intro r s
    cases r <;> rcases s with _ | r' | r' <;> (try cases r') <;> simp [hist]
  simp only [rhoAll, Coin.sum_eq, sum_stages_H, sum_stages_T, stream_eq, e,
    Duplication.prior_eq, reduceCtorEq, ite_false, ite_true, Stage.tue.injEq]
  ring

/-- **A bridge satisfies Armstrong's law of total probability iff it never stops.** For a
nonnegative bridge of Duplicate Sleeping Beauty with nonzero total weight: total probability
holds exactly when no weight is on a stage that is not the end of a life (Sunday's Beauty, or a
copy on Monday). The weight on such stages is the semimeasure defect of the stream weight, and
it is what `h₁`, `h₂` fail to exhaust.

This is the defect statement and close to definitional: weights on the nodes of a tree sum
over the leaves to the total iff no nonnegative weight sits on an inner node. The forward
direction uses the partition by the room labels only. It is proved for this experiment, not for
a general `Experiment`. -/
theorem totalProbability_haltTheory_iff {b : Bridge Coin Stage} (hn : b.Nonneg)
    (hZ : rhoAll dup dup.memory b univ [] ≠ 0) :
    TotalProbability setup (haltTheory b) ↔ b.LeafOnly dup dup.memory := by
  constructor
  · rintro ⟨-, -, hLTP⟩
    have h := hLTP univ _ (isPartitionOn_rooms univ)
    rw [sum_pair (by decide), haltTheory_apply, haltTheory_apply, haltTheory_apply, ← add_div,
      div_left_inj₀ (by exact_mod_cast hZ)] at h
    have h' : rhoAll dup dup.memory b univ (hTue .A) + rhoAll dup dup.memory b univ (hTue .B) =
        rhoAll dup dup.memory b univ [] := by exact_mod_cast h
    rw [rhoAll_univ_hTue, rhoAll_univ_nil] at h'
    have n1 := hn .H .sun
    have n2 := hn .H (.mon .A)
    have n3 := hn .T .sun
    have n4 := hn .T (.mon .A)
    have n5 := hn .T (.mon .B)
    intro c s hs hnt
    cases c
    · rcases s with _ | r | r
      · linarith
      · cases r
        · linarith
        · exact absurd hs (by decide)
      · cases r
        · exact absurd (show Stage.tue .A ∈ threads dup dup.memory .H by decide) hnt
        · exact absurd hs (by decide)
    · rcases s with _ | r | r
      · linarith
      · cases r <;> linarith
      · cases r
        · exact absurd (show Stage.tue .A ∈ threads dup dup.memory .T by decide) hnt
        · exact absurd (show Stage.tue .B ∈ threads dup dup.memory .T by decide) hnt
  · intro hb
    rw [haltTheory_eq_sureTheory hb, sureTheory_eq_streamTheory]
    refine Setup.totalProbability_streamTheory _ ?_
    have hZ' : ∑ c, ((rhoAll dup dup.memory b {c} [] : ℚ) : ℝ) ≠ 0 := by
      rw [sum_rhoAll_singleton]; exact_mod_cast hZ
    simpa only [rhoAll_eq_rho dup dup.memory hb, rho_singleton] using hZ'

/-! ### The forward slot bridge -/

/-- The forward slot bridge's weight on each world and history. -/
theorem rhoAll_forward :
    (rhoAll dup dup.memory forwardAddress {.H} [] = 1 ∧
      rhoAll dup dup.memory forwardAddress {.T} [] = 1) ∧
    (rhoAll dup dup.memory forwardAddress {.H} hSun = 1 ∧
      rhoAll dup dup.memory forwardAddress {.T} hSun = 1) ∧
    (rhoAll dup dup.memory forwardAddress {.H} hMon = 1 / 2 ∧
      rhoAll dup dup.memory forwardAddress {.T} hMon = 1) ∧
    (rhoAll dup dup.memory forwardAddress {.H} (hTue .A) = 1 / 2 ∧
      rhoAll dup dup.memory forwardAddress {.T} (hTue .A) = 1 / 2) ∧
    (rhoAll dup dup.memory forwardAddress {.H} (hTue .B) = 0 ∧
      rhoAll dup dup.memory forwardAddress {.T} (hTue .B) = 1 / 2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide +kernel

theorem rhoAll_nonneg {b : Bridge Coin Stage} (hb : b.Nonneg) (E : Finset Coin)
    (h : List Obs) : 0 ≤ rhoAll dup dup.memory b E h :=
  Finset.sum_nonneg fun c _ => mul_nonneg (by norm_num) <| Finset.sum_nonneg fun s _ => by
    split_ifs
    exacts [hb c s, le_rfl]

theorem forward_nonneg : (forwardAddress : Bridge Coin Stage).Nonneg := by
  intro c s
  cases c <;> rcases s with _ | r | r <;> simp [forwardAddress]

theorem rhoAll_forward_univ_nil : rhoAll dup dup.memory forwardAddress univ [] = 2 := by
  decide +kernel

/-- The forward slot bridge stops: on heads, the program for room `B` ends after Sunday. -/
theorem not_leafOnly_forward : ¬ (forwardAddress : Bridge Coin Stage).LeafOnly dup dup.memory :=
  fun h => absurd (h .H .sun (by decide) (by decide)) (by simp [forwardAddress])

/-- **The forward slot bridge's probability of waking is `3/4`**, and its Tuesday histories
get `1/2` and `1/4`: a quarter of the weight ends on Sunday. -/
theorem haltTheory_forward_monday :
    haltTheory forwardAddress univ hSun = 1 ∧ haltTheory forwardAddress univ hMon = 3 / 4 ∧
      haltTheory forwardAddress univ (hTue .A) = 1 / 2 ∧
      haltTheory forwardAddress univ (hTue .B) = 1 / 4 := by
  obtain ⟨-, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := rhoAll_forward
  simp only [haltTheory_apply, rhoAll_forward_univ_nil]
  simp only [rhoAll, Coin.sum_eq, sum_singleton] at a1 a2 b1 b2 c1 c2 d1 d2 ⊢
  rw [a1, a2, b1, b2, c1, c2, d1, d2]
  norm_num

/-- **Simple Bayes + regularity, without total probability, as a stream theory**: the forward
slot bridge (follow Sunday's Beauty to a room; halt if the room is empty). It reproduces Simple
Bayes at every non-anthropic history and gives every possible event positive probability. It
is not certain of waking, and that is the failure of total probability.

It is the census theory of Armstrong's inert-duplicate problem
(`haltTheory_forward_eq_inert_census`), which he describes as "redefining the problem to be a
different problem": the theory attacks "not [...] the mutual exclusivity of `h₁` and `h₂`, but
the exhaustiveness". Here the quarter of the weight that ends on Sunday is on a stream no agent
of Duplicate Sleeping Beauty has. -/
theorem forward_pair :
    SimpleBayes setup (haltTheory forwardAddress) ∧ Regular setup (haltTheory forwardAddress) ∧
      ¬ TotalProbability setup (haltTheory forwardAddress) := by
  obtain ⟨⟨z1, z2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := rhoAll_forward
  refine ⟨simpleBayes_ofWeights fun h hna hp => ?_, regular_ofWeights (fun c h => ?_)
    (fun c h hc => ?_) ⟨.H, by rw [count_nil]; omega⟩, fun h => not_leafOnly_forward
      ((totalProbability_haltTheory_iff forward_nonneg
        (by rw [rhoAll_forward_univ_nil]; norm_num)).1 h)⟩
  · rcases possible_iff.1 hp with rfl | rfl | rfl | rfl | rfl
    · refine ⟨2, fun c => ?_⟩
      rw [Setup.occurs_eq_one (by rw [count_nil]; omega), prior_eq]
      cases c <;> simp [z1, z2]
    · refine ⟨2, fun c => ?_⟩
      rw [Setup.occurs_eq_one (by rw [count_hSun]; omega), prior_eq]
      cases c <;> simp [a1, a2]
    · exact absurd hna not_nonAnthropic_hMon
    · refine ⟨1, fun c => ?_⟩
      rw [occurs_hTue, prior_eq]
      cases c <;> simp [c1, c2]
    · refine ⟨1, fun c => ?_⟩
      rw [occurs_hTue, prior_eq]
      cases c <;> simp [d1, d2]
  · exact_mod_cast rhoAll_nonneg forward_nonneg {c} h
  · rcases count_pos_iff.1 hc with rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩
    · cases c <;> simp [z1, z2]
    · cases c <;> simp [a1, a2]
    · cases c <;> simp [b1, b2]
    · cases c <;> simp [c1, c2]
    · simp [d2]

/-- **The forward slot bridge's conditionals in heads are SIA's at every history of the
experiment**: Sunday, Monday, and both Tuesday labels (`1/2`, `1/3`, `1/2`, `0`). -/
theorem haltTheory_forward_div_eq_sia :
    ∀ h ∈ ([hSun, hMon, hTue .A, hTue .B] : List (List Obs)),
      haltTheory forwardAddress {.H} h / haltTheory forwardAddress univ h =
        setup.sia {.H} h := by
  obtain ⟨⟨z1, z2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := rhoAll_forward
  have hZ : ∑ c, ((rhoAll dup dup.memory forwardAddress {c} [] : ℚ) : ℝ) ≠ 0 := by
    rw [Coin.sum_eq, z1, z2]; norm_num
  intro h hh
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hh
  rw [haltTheory, ofWeights_div hZ]
  rcases hh with rfl | rfl | rfl | rfl
  · simp only [Setup.sia, Coin.sum_eq, sum_singleton, count_hSun, DSB.prior_eq, a1, a2]; norm_num
  · simp only [Setup.sia, Coin.sum_eq, sum_singleton, count_hMon_H, count_hMon_T, DSB.prior_eq,
      b1, b2]
    norm_num
  · simp only [Setup.sia, Coin.sum_eq, sum_singleton, count_hTue, DSB.prior_eq, c1, c2]; simp
  · simp only [Setup.sia, Coin.sum_eq, sum_singleton, count_hTue, DSB.prior_eq, d1, d2]; simp

/-- The backward slot bridge with no weight off the threads: one for each complete life. -/
def backwardAddress : Bridge Coin Stage :=
  ⟨fun _ s => match s with
    | .tue _ => 1
    | _ => 0⟩

theorem leafOnly_backwardAddress : backwardAddress.LeafOnly dup dup.memory := by
  intro c s hs hn
  rcases s with _ | r | r
  · rfl
  · rfl
  · exfalso
    cases c <;> cases r <;> revert hs hn <;> decide

/-- Non-vacuity of the "never stops" side of `totalProbability_haltTheory_iff`. -/
example : TotalProbability setup (haltTheory backwardAddress) :=
  (totalProbability_haltTheory_iff
    (fun c s => by rcases s with _ | r | r <;> simp [backwardAddress])
    (by rw [rhoAll_univ_nil]; norm_num [backwardAddress])).2 leafOnly_backwardAddress

/-- Every theory of a bridge of Duplicate Sleeping Beauty, stopping or not, fails one of the
three desiderata. -/
theorem not_desiderata_haltTheory (b : Bridge Coin Stage) : ¬ Desiderata setup (haltTheory b) :=
  fun h => no_desiderata ⟨_, h⟩

end DSB

/-! ## Bridges that may stop are mixtures of stage streams (`SOA/Stream`)

`Problems.ofReal_rho_eq_mixture` writes the stream weight of a sure-to-continue bridge as a
`Stream.mixture` of the threads' streams. The same holds for a bridge that may stop, with the
streams of all stages: the stream of a stage that is not a leaf is a hypothesis under which the
observations end early. -/

section StreamMixture

open scoped ENNReal

variable {W' S' α' : Type*} [DecidableEq S'] [DecidableEq α'] (X : Experiment W' S' α')
  (L : W' → Lineage S')

/-- The prior weight of the stream of a stage under a bridge that may stop there. -/
noncomputable def stageWeight (b : Bridge W' S') (i : W' × S') : ℝ≥0∞ :=
  if i.2 ∈ X.stages i.1 then ENNReal.ofReal (X.prior i.1 * b.sel i.1 i.2 : ℚ) else 0

/-- **The stream weight of a bridge that may stop is a stream mixture** of the streams of the
stages, in the sense of `SOA/Stream/Mixture.lean`. -/
theorem ofReal_rhoAll_eq_mixture [Fintype W'] [Fintype S'] (hp : ∀ w, 0 ≤ X.prior w)
    {b : Bridge W' S'} (hb : b.Nonneg) (h : List α') :
    ENNReal.ofReal (rhoAll X L b univ h : ℚ) =
      SOA.Stream.mixture (stageWeight X b) (threadHypothesis X L) h := by
  rw [SOA.Stream.mixture, tsum_fintype, Fintype.sum_prod_type, rhoAll]
  push_cast
  rw [ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg (by exact_mod_cast hp w)
    (Finset.sum_nonneg fun t _ => by split_ifs <;> [exact_mod_cast hb w t; exact le_rfl])]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg (by exact_mod_cast hp w)
    (by split_ifs <;> [exact_mod_cast hb w t; exact le_rfl])]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun t => t ∈ X.stages w)]
  have hz : ∑ t ∈ univ.filter (fun t => ¬ t ∈ X.stages w),
      stageWeight X b (w, t) * threadHypothesis X L (w, t) h = 0 :=
    Finset.sum_eq_zero fun t ht => by simp [stageWeight, (Finset.mem_filter.1 ht).2]
  rw [hz, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [stageWeight, ht, ite_true, threadHypothesis]
  split_ifs <;> simp

end StreamMixture

/-- The forward slot bridge of Duplicate Sleeping Beauty as a stream mixture. -/
example (h : List Duplication.Obs) :
    ENNReal.ofReal (rhoAll Duplication.dup Duplication.dup.memory Duplication.forwardAddress
      univ h : ℚ) =
      SOA.Stream.mixture (stageWeight Duplication.dup Duplication.forwardAddress)
        (threadHypothesis Duplication.dup Duplication.dup.memory) h :=
  ofReal_rhoAll_eq_mixture _ _ (fun _ => by norm_num [Duplication.dup]) DSB.forward_nonneg h

/-! ### The forward slot bridge is the inert-duplicate census -/

section ForwardIsInert

open Duplication DSB

/-- The weights of the forward slot bridge of Duplicate Sleeping Beauty are twice the weights of
the census of the inert-duplicate problem, at every world and history. -/
theorem forward_weight_eq_inert (c : Coin) (h : List Obs) :
    ((rhoAll dup dup.memory forwardAddress {c} h : ℚ) : ℝ) =
      2 * inert.through (fun c _ => inert.prior c / 2) c h := by
  have hpr : ∀ c, inert.prior c = 1 / 2 := fun _ => rfl
  cases c
  · simp only [rhoAll, sum_singleton, sum_stages_H, stream_eq, hist, forwardAddress,
      Duplication.prior_eq, Setup.through, hpr]
    simp only [inert, Setup.ofSplit]
    rw [sum_pair (by decide)]
    by_cases h1 : h <+: hSun <;> by_cases h2 : h <+: hTue .A <;> simp [h1, h2] <;> norm_num
  · simp only [rhoAll, sum_singleton, sum_stages_T, stream_eq, hist, forwardAddress,
      Duplication.prior_eq, Setup.through, hpr]
    simp only [inert, Setup.ofSplit]
    rw [sum_pair (by decide)]
    by_cases h2 : h <+: hTue .A <;> by_cases h3 : h <+: hTue .B <;> simp [h2, h3] <;> norm_num

/-- **The forward slot bridge's theory of Duplicate Sleeping Beauty is the census theory of the
inert-duplicate problem**, the theory that satisfies all three desiderata there
(`desiderata_inert`). Armstrong on inert duplicates: "This 'works' (in as much as redefining the
problem to be a different problem can be considered to work) because they are not attacking the
mutual exclusivity of `h₁` and `h₂`, but the exhaustiveness. [...] That means that
`Q(h₁) + Q(h₂) < 1`, with some of the probability going to the dead duplicate." In Duplicate
Sleeping Beauty there is no dead duplicate: the forward slot bridge puts that weight on a
stream that ends on Sunday in the heads world, which no agent has. -/
theorem haltTheory_forward_eq_inert_census :
    haltTheory forwardAddress = inert.streamTheory (fun c _ => inert.prior c / 2) := by
  funext E h
  simp only [haltTheory, Setup.streamTheory, Theory.ofWeights, forward_weight_eq_inert, ← mul_sum]
  rw [mul_div_mul_left _ _ (by norm_num)]

end ForwardIsInert

end SOA.Papers.Armstrong.Impossibility
