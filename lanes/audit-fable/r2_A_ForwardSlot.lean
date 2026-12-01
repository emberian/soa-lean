import SOA.Problems.Betting
import SOA.Problems.ElgaLewis

/-!
Audit check A. R2's `Bridge` weighs leaves only. A program that follows Sunday's Beauty forward
to an address (slot) that turns out to be empty outputs `[sunday]` and stops. Inside R2's own
`Experiment` / `rho` / `cred` such a program can only be written as an extra childless stage
(`halt`) observing `sunday` in the heads world. With it, the plain `address` bridge has
Elga's / SIA's credences: chance on Sunday, thirder on waking.
-/

open Finset SOA SOA.Problems

namespace Audit.Lewis
open SOA.Problems.ElgaLewis (Obs hSun hWake hTold Centre)

inductive St | sun | monWake | monTold | tueWake | halt
  deriving DecidableEq

instance : Fintype St :=
  ⟨{.sun, .monWake, .monTold, .tueWake, .halt}, by rintro (_ | _ | _ | _ | _) <;> simp⟩

def mem : Lineage St where
  parent
    | .sun => none
    | .monWake => some .sun
    | .monTold => some .monWake
    | .tueWake => some .sun
    | .halt => none
  rank
    | .sun => 0
    | .monWake => 1
    | .monTold => 2
    | .tueWake => 3
    | .halt => 0
  rank_lt := by
    rintro (_ | _ | _ | _ | _) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> simp

/-- Heads: the Tuesday slot is empty; the program addressed to it stops after Sunday. -/
def stages : Coin → Finset St
  | .H => {.sun, .monWake, .monTold, .halt}
  | .T => {.sun, .monWake, .monTold, .tueWake}

def obs : St → Obs
  | .sun => .sunday
  | .monWake => .wake
  | .monTold => .monday
  | .tueWake => .wake
  | .halt => .sunday

def X (θ : ℚ) : Experiment Coin St Obs where
  prior
    | .H => θ
    | .T => 1 - θ
  stages := stages
  body _ := mem
  memory _ := mem
  obs _ := obs

abbrev R (θ : ℚ) : ElgaLewis.Rule := cred (X θ) (X θ).memory address

@[simp] theorem prior_H (θ : ℚ) : (X θ).prior .H = θ := rfl
@[simp] theorem prior_T (θ : ℚ) : (X θ).prior .T = 1 - θ := rfl

theorem threads_eq (θ : ℚ) (c : Coin) :
    threads (X θ) (X θ).memory c =
      match c with
      | .H => {.monTold, .halt}
      | .T => {.monTold, .tueWake} := by
  change mem.leaves (stages c) = _
  cases c <;> decide

theorem streams (θ : ℚ) (c : Coin) :
    stream (X θ) (X θ).memory c .monTold = hTold ∧
      stream (X θ) (X θ).memory c .tueWake = hWake ∧
      stream (X θ) (X θ).memory c .halt = hSun := ⟨rfl, rfl, rfl⟩

theorem rhos (θ : ℚ) (b : Bridge Coin St) :
    rho (X θ) (X θ).memory b {.H} hSun = θ * (b.sel .H .monTold + b.sel .H .halt) ∧
    rho (X θ) (X θ).memory b univ hSun = θ * (b.sel .H .monTold + b.sel .H .halt) +
      (1 - θ) * (b.sel .T .monTold + b.sel .T .tueWake) ∧
    rho (X θ) (X θ).memory b {.H} hWake = θ * b.sel .H .monTold ∧
    rho (X θ) (X θ).memory b univ hWake = θ * b.sel .H .monTold +
      (1 - θ) * (b.sel .T .monTold + b.sel .T .tueWake) ∧
    rho (X θ) (X θ).memory b {.H} hTold = θ * b.sel .H .monTold ∧
    rho (X θ) (X θ).memory b univ hTold = θ * b.sel .H .monTold + (1 - θ) * b.sel .T .monTold := by
  have s := streams θ
  have n1 : St.monTold ≠ St.halt := by decide
  have n2 : St.monTold ≠ St.tueWake := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [rho, Coin.sum_eq, threads_eq, s, Finset.sum_pair n1, Finset.sum_pair n2]

theorem values (θ : ℚ) (h1 : θ < 1) :
    R θ {.H} hSun = θ ∧ R θ {.H} hWake = θ / (2 - θ) ∧ R θ {.H} hTold = θ := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rhos θ address
  have e : ∀ c t, (address : Bridge Coin St).sel c t = 1 := fun _ _ => rfl
  simp only [e] at r1 r2 r3 r4 r5 r6
  refine ⟨?_, ?_, ?_⟩
  · rw [R, cred, r1, r2, div_eq_iff (by intro h; ring_nf at h; norm_num at h)]; ring
  · rw [R, cred, r3, r4]; congr 1 <;> ring
  · rw [R, cred, r5, r6, div_eq_iff (by intro h; ring_nf at h; norm_num at h)]; ring

/-- A `cred` of an `address` bridge that satisfies the common ground, (5), (E1) and (E7).
Contrast `ElgaLewis.not_e7_cred` ("Elga's P₋ and P are not the credences of any weights on
streams"). -/
theorem elga_is_stream_weights (θ : ℚ) (h0 : 0 < θ) (h1 : θ < 1) :
    (∃ P, ElgaLewis.CommonGround (R θ) P) ∧ ElgaLewis.SundayPP θ (R θ) ∧
      ElgaLewis.E1 θ (R θ) ∧ ElgaLewis.E7 (R θ) := by
  obtain ⟨v1, v2, v3⟩ := values θ h1
  have h2 : (0 : ℚ) < 2 - θ := by linarith
  have h1' : 0 < 1 - θ := by linarith
  have cg : ElgaLewis.CommonGround (R θ) fun c =>
      match c with
      | .H1 => θ / (2 - θ)
      | .T1 => (1 - θ) / (2 - θ)
      | .T2 => (1 - θ) / (2 - θ) := by
    refine ⟨?_, ?_, rfl, v2, ?_⟩
    · rintro (_ | _ | _) <;> positivity
    · rw [← add_div, ← add_div, div_eq_one_iff_eq h2.ne']; ring
    · rw [v3, ← add_div, div_div_div_cancel_right₀ h2.ne']
      rw [eq_div_iff (by linarith)]; ring
  exact ⟨⟨_, cg⟩, v1, v3, ElgaLewis.e7_of_e1 h0 h1 cg v1 v3⟩

/-- The price: this semimeasure gives waking conditional probability `1 - θ/2` on Sunday. -/
theorem wake_not_sure (θ : ℚ) :
    rho (X θ) (X θ).memory address univ hWake / rho (X θ) (X θ).memory address univ hSun
      = 1 - θ / 2 := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rhos θ address
  have e : ∀ c t, (address : Bridge Coin St).sel c t = 1 := fun _ _ => rfl
  simp only [e] at r2 r4
  rw [r4, r2]; ring

/-- It is the same rule, numerically, as R2's "body lineage with the counting rule". -/
theorem eq_countRule (θ : ℚ) (h1 : θ < 1) :
    R θ {.H} hSun = ElgaLewis.countRule θ {.H} hSun ∧
      R θ {.H} hWake = ElgaLewis.countRule θ {.H} hWake ∧
      R θ {.H} hTold = ElgaLewis.countRule θ {.H} hTold := by
  obtain ⟨v1, v2, v3⟩ := values θ h1
  obtain ⟨c1, c2, c3⟩ := ElgaLewis.countRule_values θ h1
  exact ⟨v1.trans c1.symm, v2.trans c2.symm, v3.trans c3.symm⟩

end Audit.Lewis

namespace Audit.Dup
open SOA.Problems.Duplication (Obs hSun hMon hTue)

inductive St | sun | mon (r : Side) | tue (r : Side) | halt
  deriving DecidableEq

instance : Fintype St :=
  ⟨{.sun, .mon .A, .mon .B, .tue .A, .tue .B, .halt},
    by rintro (_ | r | r | _) <;> (try cases r) <;> simp⟩

def lin : Lineage St where
  parent
    | .sun => none
    | .mon _ => some .sun
    | .tue r => some (.mon r)
    | .halt => none
  rank
    | .sun => 0
    | .mon _ => 1
    | .tue _ => 2
    | .halt => 0
  rank_lt := by
    rintro (_ | r | r | _) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
      simp

/-- Heads: room `B` is empty; the program addressed to room `B` stops after Sunday. -/
def stages : Coin → Finset St
  | .H => {.sun, .mon .A, .tue .A, .halt}
  | .T => {.sun, .mon .A, .mon .B, .tue .A, .tue .B}

def X : Experiment Coin St Obs where
  prior _ := 1 / 2
  stages := stages
  body _ := lin
  memory _ := lin
  obs _
    | .sun => .sunday
    | .mon _ => .wake
    | .tue r => .room r
    | .halt => .sunday

@[simp] theorem prior_eq (c : Coin) : X.prior c = 1 / 2 := rfl

theorem threads_H : threads X X.memory .H = {.tue .A, .halt} := by decide
theorem threads_T : threads X X.memory .T = {.tue .A, .tue .B} := by decide

theorem streams (c : Coin) : (∀ r, stream X X.memory c (.tue r) = hTue r) ∧
    stream X X.memory c .halt = hSun := ⟨fun _ => rfl, rfl⟩

/-- A bridge (the plain `address` bridge) that is SIA on Sunday and on Monday: `1/2`, then
`1/3`, then `1/2` after being told `A`. Contrast `Duplication.not_exists_bridge_eq_sia`,
`Duplication.cred_sun_address` and `Duplication.calibrated_mix_iff`. -/
theorem address_is_sia :
    cred X X.memory address {.H} hSun = sia Duplication.dup {.H} hSun ∧
      cred X X.memory address {.H} hMon = sia Duplication.dup {.H} hMon ∧
      cred X X.memory address {.H} hSun = 1 / 2 ∧ cred X X.memory address {.H} hMon = 1 / 3 ∧
      cred X X.memory address {.H} (hTue .A) = 1 / 2 := by
  have s := streams
  have n1 : St.tue .A ≠ St.halt := by decide
  have n2 : St.tue .A ≠ St.tue .B := by decide
  have k : ∀ b : Bridge Coin St,
      cred X X.memory b {.H} hSun = (1 / 2 * (b.sel .H (.tue .A) + b.sel .H .halt)) /
        (1 / 2 * (b.sel .H (.tue .A) + b.sel .H .halt) +
          1 / 2 * (b.sel .T (.tue .A) + b.sel .T (.tue .B))) ∧
      cred X X.memory b {.H} hMon = (1 / 2 * b.sel .H (.tue .A)) /
        (1 / 2 * b.sel .H (.tue .A) + 1 / 2 * (b.sel .T (.tue .A) + b.sel .T (.tue .B))) ∧
      cred X X.memory b {.H} (hTue .A) = (1 / 2 * b.sel .H (.tue .A)) /
        (1 / 2 * b.sel .H (.tue .A) + 1 / 2 * b.sel .T (.tue .A)) := by
    intro b
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [cred, rho, Coin.sum_eq, threads_H, threads_T, s, Finset.sum_pair n1,
        Finset.sum_pair n2]
  obtain ⟨k1, k2, k3⟩ := k address
  have e : ∀ c t, (address : Bridge Coin St).sel c t = 1 := fun _ _ => rfl
  simp only [e] at k1 k2 k3
  have a1 : cred X X.memory address {.H} hSun = 1 / 2 := by rw [k1]; norm_num
  have a2 : cred X X.memory address {.H} hMon = 1 / 3 := by rw [k2]; norm_num
  have a3 : cred X X.memory address {.H} (hTue .A) = 1 / 2 := by rw [k3]; norm_num
  exact ⟨a1.trans Duplication.sia_sun.symm, a2.trans Duplication.sia_mon.symm, a1, a2, a3⟩

end Audit.Dup

namespace Audit.Forgetful
open SOA.Problems.Forgetful (Obs hSun hWake hWed)

inductive St | sun | mon | tue | wed | halt
  deriving DecidableEq

instance : Fintype St :=
  ⟨{.sun, .mon, .tue, .wed, .halt}, by rintro (_ | _ | _ | _ | _) <;> simp⟩

def last : Coin → St
  | .H => .mon
  | .T => .tue

def mem (c : Coin) : Lineage St where
  parent
    | .sun => none
    | .mon => some .sun
    | .tue => some .sun
    | .wed => some (last c)
    | .halt => none
  rank
    | .sun => 0
    | .mon => 1
    | .tue => 2
    | .wed => 3
    | .halt => 0
  rank_lt := by
    rintro (_ | _ | _ | _ | _) p h <;> simp only [reduceCtorEq, Option.some.injEq] at h <;>
      subst h <;> cases c <;> simp [last]

/-- Heads: there is no Tuesday awakening; the program addressed to it stops after Sunday. -/
def stages : Coin → Finset St
  | .H => {.sun, .mon, .wed, .halt}
  | .T => {.sun, .mon, .tue, .wed}

def X : Experiment Coin St Obs where
  prior _ := 1 / 2
  stages := stages
  body := mem
  memory := mem
  obs _
    | .sun => .sunday
    | .mon => .wake
    | .tue => .wake
    | .wed => .wednesday
    | .halt => .sunday

@[simp] theorem prior_eq (c : Coin) : X.prior c = 1 / 2 := rfl

theorem threads_H : threads X X.memory .H = {.wed, .halt} := by decide
theorem threads_T : threads X X.memory .T = {.mon, .wed} := by decide

theorem streams : (∀ c, stream X X.memory c .wed = hWed) ∧ stream X X.memory .T .mon = hWake ∧
    stream X X.memory .H .halt = hSun := ⟨fun c => by cases c <;> rfl, rfl, rfl⟩

/-- Calibrated on Sunday, thirder on waking, and `1/2` (not above `1/2`) on Wednesday, following
the memory lineage. Contrast `Forgetful.half_lt_cred_wed_of_calibrated` and the claim that the
toy's slot value `1/2` on Wednesday "has no Sunday-calibrated counterpart". -/
theorem values :
    cred X X.memory address {.H} hSun = 1 / 2 ∧ cred X X.memory address {.H} hWake = 1 / 3 ∧
      cred X X.memory address {.H} hWed = 1 / 2 := by
  obtain ⟨s1, s2, s3⟩ := streams
  have n1 : St.wed ≠ St.halt := by decide
  have n2 : St.mon ≠ St.wed := by decide
  have k : ∀ b : Bridge Coin St,
      cred X X.memory b {.H} hSun = (1 / 2 * (b.sel .H .wed + b.sel .H .halt)) /
        (1 / 2 * (b.sel .H .wed + b.sel .H .halt) + 1 / 2 * (b.sel .T .mon + b.sel .T .wed)) ∧
      cred X X.memory b {.H} hWake = (1 / 2 * b.sel .H .wed) /
        (1 / 2 * b.sel .H .wed + 1 / 2 * (b.sel .T .mon + b.sel .T .wed)) ∧
      cred X X.memory b {.H} hWed = (1 / 2 * b.sel .H .wed) /
        (1 / 2 * b.sel .H .wed + 1 / 2 * b.sel .T .wed) := by
    intro b
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [cred, rho, Coin.sum_eq, threads_H, threads_T, s1, s2, s3, Finset.sum_pair n1,
        Finset.sum_pair n2]
  obtain ⟨k1, k2, k3⟩ := k address
  have e : ∀ c t, (address : Bridge Coin St).sel c t = 1 := fun _ _ => rfl
  simp only [e] at k1 k2 k3
  exact ⟨by rw [k1]; norm_num, by rw [k2]; norm_num, by rw [k3]; norm_num⟩

/-- Its betting agent is R2's `thirder`, which R2's own `canonical_oneBody` shows unbookable with
causal decisions in one wallet: the toy's "pure slot is safe" verdict, which
`Betting.address_causal_bookable` says was overturned. -/
theorem agent_safe :
    (⟨cred X X.memory address {.H} hSun, cred X X.memory address {.H} hWake, .causal⟩ :
        Betting.Agent) = Betting.thirder .causal ∧
      ¬ (Betting.thirder .causal).Bookable Betting.Wallet.oneBody := by
  obtain ⟨v1, v2, _⟩ := values
  exact ⟨by rw [v1, v2]; rfl, Betting.canonical_oneBody.1⟩

end Audit.Forgetful

#print axioms Audit.Lewis.elga_is_stream_weights
#print axioms Audit.Dup.address_is_sia
#print axioms Audit.Forgetful.values
#print axioms Audit.Forgetful.agent_safe
