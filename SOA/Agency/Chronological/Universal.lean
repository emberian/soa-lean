import SOA.Agency.Chronological.Levin
import SOA.Solomonoff.Prefix.Bounds

set_option autoImplicit false

/-!
# Universal Chronological Machine and Hutter's Universal Prior `ξ^AI`

Constructs the universal causal monotone machine `universalChronMachine A E`, proves simulation of
every `ChronMachine A E` (`universalChronMachine_simulates`), and establishes multiplicative
dominance of `ξAI A E` over every lower semicomputable chronological semimeasure (`ξAI_dominates`).
-/

open MeasureTheory Finset
open scoped ENNReal

namespace SOA.Agency

open SOA.Solomonoff SOA.Stream Encodable Denumerable
open Nat.Partrec (Code)

/-! ### Universal chronological machine `universalChronMachine` and `ξ^AI` -/

namespace UChron

section Defs

variable {A E : Type} [Primcodable A] [Primcodable E]

/-- Evaluate code `k` for `m` steps on `(q, as)`, decoding `Option (List E)`. -/
def cand (k m : ℕ) (q : List Bool) (as : List A) : Option (List E) :=
  (Code.evaln m (ofNat Code k) (encode (q, as))).bind (decode (α := List E))

/-- Find the first `m ∈ List.range (r.length + 1)` where `cand k m (r.take m.unpair.1) (as ++ [a])`
produces a valid one-step causal extension of `prev` (of length `as.length + 1`). -/
def stepPercept (k : ℕ) (r : List Bool) (as : List A) (a : A) (prev : List E) : List E :=
  if prev.length = as.length then
    match ((List.range (r.length + 1)).findSome? fun m =>
      match cand (E := E) k m (r.take m.unpair.1) (as ++ [a]) with
      | some y =>
        if y.length = as.length + 1 ∧ encode (y.take as.length) = encode prev then some y else none
      | none => none) with
    | some y => y
    | none => prev
  else prev

/-- Causal simulation of code `k` on post-header tape `r` along reversed actions. -/
def simRev (k : ℕ) (r : List Bool) : List A → List E
  | [] => []
  | a :: revAs => stepPercept k r revAs.reverse a (simRev k r revAs)

def sim (k : ℕ) (r : List Bool) (as : List A) : List E :=
  simRev k r as.reverse

/-- Universal chronological machine run: parse self-delimiting header `1^k 0` via `findIdx (!·)`,
then run `sim k` on the post-header tape `p.drop (k + 1)`. -/
def urun (p : List Bool) (as : List A) : List E :=
  let k := p.findIdx (!·)
  if k < p.length then sim k (p.drop (k + 1)) as else []

@[simp] theorem sim_nil (k : ℕ) (r : List Bool) : sim (A := A) (E := E) k r [] = [] := rfl

theorem sim_append_singleton (k : ℕ) (r : List Bool) (as : List A) (a : A) :
    sim (E := E) k r (as ++ [a]) = stepPercept k r as a (sim k r as) := by
  simp [sim, simRev]

omit [Primcodable E] in
private theorem findSome?_Valid {l : List ℕ} {f : ℕ → Option (List E)} {y : List E}
    (h : l.findSome? f = some y) : ∃ m ∈ l, f m = some y := by
  induction l with
  | nil => simp at h
  | cons m ms ih =>
    rw [List.findSome?_cons] at h
    rcases hm : f m with _ | z
    · rw [hm] at h
      obtain ⟨m', hm', hf⟩ := ih h
      exact ⟨m', List.mem_cons_of_mem _ hm', hf⟩
    · rw [hm, Option.some.injEq] at h
      exact ⟨m, List.mem_cons_self, hm.trans (congrArg some h)⟩

theorem stepPercept_len_le (k : ℕ) (r : List Bool) (as : List A) (a : A) {prev : List E}
    (hprev : prev.length ≤ as.length) :
    (stepPercept k r as a prev).length ≤ (as ++ [a]).length := by
  unfold stepPercept
  simp only [List.length_append, List.length_singleton]
  split_ifs with hp
  · rcases hf : (List.range (r.length + 1)).findSome? _ with _ | y
    · dsimp only; omega
    · dsimp only
      obtain ⟨m, _, hm⟩ := findSome?_Valid hf
      rcases hcand : cand (E := E) k m (r.take m.unpair.1) (as ++ [a]) with _ | y'
      · simp [hcand] at hm
      · simp only [hcand] at hm
        split_ifs at hm with hy
        · simp only [Option.some.injEq] at hm
          subst hm
          exact hy.1.le
  · omega

theorem sim_len_le (k : ℕ) (r : List Bool) (as : List A) :
    (sim (E := E) k r as).length ≤ as.length := by
  induction as using List.reverseRecOn with
  | nil => simp
  | append_singleton as a ih =>
    rw [sim_append_singleton]
    exact stepPercept_len_le k r as a ih

theorem urun_len_le (p : List Bool) (as : List A) :
    (urun (E := E) p as).length ≤ as.length := by
  unfold urun
  dsimp only
  split_ifs
  · exact sim_len_le _ _ as
  · simp

theorem stepPercept_take (k : ℕ) (r : List Bool) (as : List A) (a : A) {prev : List E}
    (hprev : prev.length ≤ as.length) :
    (stepPercept k r as a prev).take as.length = prev := by
  unfold stepPercept
  split_ifs with hp
  · rcases hf : (List.range (r.length + 1)).findSome? _ with _ | y
    · exact List.take_of_length_le hprev
    · obtain ⟨m, _, hm⟩ := findSome?_Valid hf
      rcases hcand : cand (E := E) k m (r.take m.unpair.1) (as ++ [a]) with _ | y'
      · simp [hcand] at hm
      · simp only [hcand] at hm
        split_ifs at hm with hy
        · simp only [Option.some.injEq] at hm
          subst hm
          exact encode_injective hy.2
  · exact List.take_of_length_le hprev

theorem urun_causal (p : List Bool) (as : List A) (a : A) :
    (urun (E := E) p (as ++ [a])).take as.length = urun p as := by
  unfold urun
  dsimp only
  split_ifs
  · rw [sim_append_singleton]
    exact stepPercept_take _ _ as a (sim_len_le _ _ as)
  · simp

private theorem findSome?_prefix_eq {α β : Type*} {l₁ l₂ : List α} (hl : l₁ <+: l₂)
    {f₁ f₂ : α → Option β} (hf : ∀ x ∈ l₁, f₁ x = f₂ x) {v : β}
    (hv : l₁.findSome? f₁ = some v) : l₂.findSome? f₂ = some v := by
  obtain ⟨tail, rfl⟩ := hl
  induction l₁ with
  | nil => simp at hv
  | cons a l₁ ih =>
    rw [List.cons_append, List.findSome?_cons]
    rw [List.findSome?_cons] at hv
    rw [← hf a List.mem_cons_self]
    rcases ha : f₁ a with _ | b
    · rw [ha] at hv
      exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hv
    · rw [ha] at hv
      exact hv

theorem sim_mono_tape (k : ℕ) {r₁ r₂ : List Bool} (hr : r₁ <+: r₂) (as : List A) :
    sim (E := E) k r₁ as <+: sim k r₂ as := by
  induction as using List.reverseRecOn with
  | nil => exact List.prefix_rfl
  | append_singleton as a ih =>
    rw [sim_append_singleton, sim_append_singleton]
    set prev₁ := sim (E := E) k r₁ as
    set prev₂ := sim (E := E) k r₂ as
    have hl₁ := sim_len_le (E := E) k r₁ as
    have hl₂ := sim_len_le (E := E) k r₂ as
    by_cases hp₁ : prev₁.length = as.length
    · have hpeq : prev₂ = prev₁ := (ih.eq_of_length_le (hl₂.trans_eq hp₁.symm)).symm
      rw [hpeq]
      unfold stepPercept
      rw [ite_eq_left hp₁, ite_eq_left hp₁]
      have hrlen : r₁.length ≤ r₂.length := hr.length_le
      have hrng : List.range (r₁.length + 1) <+: List.range (r₂.length + 1) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.add_le_add_right hrlen 1)
        rw [hd]
        clear *-
        induction d with
        | zero => simp
        | succ d ihd =>
          rw [← Nat.add_assoc, List.range_succ (n := r₁.length + 1 + d)]
          exact ihd.trans (List.prefix_append _ _)
      have hagree : ∀ m ∈ List.range (r₁.length + 1),
          r₁.take m.unpair.1 = r₂.take m.unpair.1 := by
        intro m hm
        rw [List.mem_range] at hm
        have hmu : m.unpair.1 ≤ r₁.length := (Nat.unpair_left_le m).trans (by omega)
        obtain ⟨t, rfl⟩ := hr
        rw [List.take_append_of_le_length hmu]
      rcases hf₁ : (List.range (r₁.length + 1)).findSome? _ with _ | y
      · dsimp only
        have htake2 := stepPercept_take k r₂ as a hl₁
        change (stepPercept k r₂ as a prev₁).take as.length = prev₁ at htake2
        have hpre := List.take_prefix as.length (stepPercept k r₂ as a prev₁)
        rw [htake2] at hpre
        unfold stepPercept at hpre
        rwa [ite_eq_left hp₁] at hpre
      · have hf₂ := findSome?_prefix_eq hrng (fun m hm => by rw [hagree m hm]) hf₁
        rw [hf₂]
    · have htake2 := stepPercept_take k r₂ as a hl₂
      change (stepPercept k r₂ as a prev₂).take as.length = prev₂ at htake2
      have hpre2 := List.take_prefix as.length (stepPercept k r₂ as a prev₂)
      rw [htake2] at hpre2
      have h1 : stepPercept k r₁ as a prev₁ = prev₁ := by
        unfold stepPercept; rw [ite_eq_right hp₁]
      rw [h1]
      exact ih.trans hpre2

theorem findIdx_not_header (k : ℕ) (r : List Bool) :
    (UMachine.header k ++ r).findIdx (!·) = k := by
  induction k with
  | zero => simp [UMachine.header, List.findIdx_cons]
  | succ k ih =>
    have hcons : UMachine.header (k + 1) ++ r = true :: (UMachine.header k ++ r) := by
      simp [UMachine.header, List.replicate_succ]
    rw [hcons, List.findIdx_cons]
    simp [ih]

theorem drop_header (k : ℕ) (r : List Bool) :
    (UMachine.header k ++ r).drop (k + 1) = r := by
  have hlen : (UMachine.header k).length = k + 1 := by simp [UMachine.header]
  rw [← hlen, List.drop_left]

theorem urun_header_append (k : ℕ) (r : List Bool) (as : List A) :
    urun (E := E) (UMachine.header k ++ r) as = sim k r as := by
  unfold urun
  have hf := findIdx_not_header k r
  have hlt : k < (UMachine.header k ++ r).length := by simp [UMachine.header]
  rw [hf, ite_eq_left hlt, drop_header]

theorem urun_mono_tape (p q : List Bool) (as : List A) (hpq : p <+: q) :
    urun (E := E) p as <+: urun q as := by
  unfold urun
  dsimp only
  split_ifs with hp hq
  · obtain ⟨t, rfl⟩ := hpq
    have hfk : (p ++ t).findIdx (!·) = p.findIdx (!·) := by
      rw [List.findIdx_append, ite_eq_left hp]
    rw [hfk]
    have hdrop : p.drop (p.findIdx (!·) + 1) <+: (p ++ t).drop (p.findIdx (!·) + 1) := by
      rw [List.drop_append_of_le_length hp]
      exact List.prefix_append _ _
    exact sim_mono_tape _ hdrop as
  · exfalso
    obtain ⟨t, rfl⟩ := hpq
    rw [List.findIdx_append, ite_eq_left hp] at hq
    exact hq (hp.trans_le (by simp))
  · exact List.nil_prefix
  · exact List.nil_prefix

theorem primrec_cand :
    Primrec fun x : ℕ × ℕ × List Bool × List A => cand (E := E) x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold cand
  primrec_tac

theorem primrec_stepPercept :
    Primrec fun x : ℕ × List Bool × List A × A × List E =>
      stepPercept x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  -- Express `findSome?` on `List.range N` via `List.foldl`:
  have hfs_eq : ∀ (N : ℕ) (f : ℕ → Option (List E)),
      (List.range N).findSome? f =
        (List.range N).foldl (fun acc m => match acc with | some y => some y | none => f m) none := by
    intro N f
    have : ∀ (l : List ℕ) (acc : Option (List E)),
        l.foldl (fun a m => match a with | some y => some y | none => f m) acc =
          match acc with | some y => some y | none => l.findSome? f := by
      intro l
      induction l with
      | nil => intro acc; cases acc <;> rfl
      | cons m l ih =>
        intro acc
        rw [List.foldl_cons, ih]
        cases acc
        · dsimp only
          rw [List.findSome?_cons]
          cases f m <;> rfl
        · rfl
    rw [this]
  let X := ℕ × List Bool × List A × A × List E
  let stepFn (x : X) (m : ℕ) : Option (List E) :=
    match cand (E := E) x.1 m (x.2.1.take m.unpair.1) (x.2.2.1 ++ [x.2.2.2.1]) with
    | some y =>
      if y.length = x.2.2.1.length + 1 ∧ encode (y.take x.2.2.1.length) = encode x.2.2.2.2
      then some y else none
    | none => none
  have hstepFn : Primrec fun xm : X × ℕ => stepFn xm.1 xm.2 := by
    have hcand : Primrec fun xm : X × ℕ =>
        cand (E := E) xm.1.1 xm.2 (xm.1.2.1.take xm.2.unpair.1)
          (xm.1.2.2.1 ++ [xm.1.2.2.2.1]) :=
      primrec_cand.comp (show Primrec fun xm : X × ℕ =>
        (xm.1.1, xm.2, xm.1.2.1.take xm.2.unpair.1, xm.1.2.2.1 ++ [xm.1.2.2.2.1]) by primrec_tac)
    have hchk : Primrec₂ fun (xm : X × ℕ) (y : List E) =>
        if y.length = xm.1.2.2.1.length + 1 ∧
            encode (y.take xm.1.2.2.1.length) = encode xm.1.2.2.2.2
        then some y else none := by
      primrec_tac
    exact (Primrec.option_casesOn hcand (Primrec.const none) hchk).of_eq fun ⟨x, m⟩ => by
      dsimp only [stepFn]
      rcases cand (E := E) x.1 m (x.2.1.take m.unpair.1) (x.2.2.1 ++ [x.2.2.2.1]) <;> rfl
  have hfold_step : Primrec₂ fun (x : X) (am : Option (List E) × ℕ) =>
      match am.1 with | some y => some y | none => stepFn x am.2 :=
    (Primrec.option_casesOn
      (show Primrec fun p : X × Option (List E) × ℕ => p.2.1 by primrec_tac)
      (hstepFn.comp (show Primrec fun p : X × Option (List E) × ℕ => (p.1, p.2.2) by primrec_tac))
      (show Primrec₂ fun (_ : X × Option (List E) × ℕ) (y : List E) => some y by primrec_tac)).to₂.of_eq
      fun x am => by cases am.1 <;> rfl
  have hfold : Primrec fun x : X =>
      (List.range (x.2.1.length + 1)).foldl
        (fun acc m => match acc with | some y => some y | none => stepFn x m) none :=
    Primrec.list_foldl
      (f := fun x : X => List.range (x.2.1.length + 1))
      (g := fun _ => (none : Option (List E)))
      (by primrec_tac) (Primrec.const none) hfold_step
  have hbody : Primrec fun x : X =>
      if x.2.2.2.2.length = x.2.2.1.length then
        ((List.range (x.2.1.length + 1)).foldl
          (fun acc m => match acc with | some y => some y | none => stepFn x m) none).getD
          x.2.2.2.2
      else x.2.2.2.2 := by
    exact Primrec.ite
      (Primrec.eq.comp (show Primrec fun x : X => x.2.2.2.2.length by primrec_tac)
        (show Primrec fun x : X => x.2.2.1.length by primrec_tac))
      (Primrec.option_getD.comp hfold (show Primrec fun x : X => x.2.2.2.2 by primrec_tac))
      (show Primrec fun x : X => x.2.2.2.2 by primrec_tac)
  refine hbody.of_eq fun x => ?_
  unfold stepPercept
  rw [hfs_eq]
  split_ifs
  · rcases List.foldl _ none (List.range (x.2.1.length + 1)) <;> rfl
  · rfl

theorem primrec_urun : Primrec₂ (urun (A := A) (E := E)) := by
  -- Express `sim k r as` as a `List.foldl` over `List.range as.length`:
  have hsim_eq : ∀ (k : ℕ) (r : List Bool) (as : List A),
      sim (E := E) k r as =
        (List.range as.length).foldl
          (fun prev j =>
            match as[j]? with
            | some a => stepPercept k r (as.take j) a prev
            | none => prev) [] := by
    intro k r as
    have : ∀ m ≤ as.length,
        sim (E := E) k r (as.take m) =
          (List.range m).foldl
            (fun prev j =>
              match as[j]? with
              | some a => stepPercept k r (as.take j) a prev
              | none => prev) [] := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        have hlt : m < as.length := hm
        have htake : as.take (m + 1) = as.take m ++ [as[m]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
        rw [htake, sim_append_singleton, List.range_succ, List.foldl_append, List.foldl_cons,
          List.foldl_nil, ← ihm hlt.le, List.getElem?_eq_getElem hlt]
    simpa [List.take_length] using this as.length le_rfl
  let S := ℕ × List Bool × List A
  have hsim_prim : Primrec fun s : S => sim (E := E) s.1 s.2.1 s.2.2 := by
    have hstep_sim : Primrec₂ fun (s : S) (pj : List E × ℕ) =>
        match s.2.2[pj.2]? with
        | some a => stepPercept s.1 s.2.1 (s.2.2.take pj.2) a pj.1
        | none => pj.1 :=
      (Primrec.option_casesOn
        (show Primrec fun p : S × List E × ℕ => p.1.2.2[p.2.2]? by primrec_tac)
        (show Primrec fun p : S × List E × ℕ => p.2.1 by primrec_tac)
        (primrec_stepPercept.comp (show Primrec fun p : (S × List E × ℕ) × A =>
          (p.1.1.1, p.1.1.2.1, p.1.1.2.2.take p.1.2.2, p.2, p.1.2.1) by primrec_tac)).to₂).to₂.of_eq
        fun s pj => by dsimp only; rcases s.2.2[pj.2]? <;> rfl
    refine (Primrec.list_foldl
      (f := fun s : S => List.range s.2.2.length)
      (g := fun _ => ([] : List E))
      (by primrec_tac) (Primrec.const []) hstep_sim).of_eq
      (g := fun s : S => sim (E := E) s.1 s.2.1 s.2.2)
      fun ⟨k, r, as⟩ => (hsim_eq k r as).symm
  have hk : Primrec fun pa : List Bool × List A => pa.1.findIdx (!·) :=
    Primrec.list_findIdx Primrec.fst (by primrec_tac)
  refine (Primrec.ite
    (Primrec.nat_lt.comp hk (show Primrec fun pa : List Bool × List A => pa.1.length by primrec_tac))
    (hsim_prim.comp (Primrec.pair hk
      (Primrec.pair (Primrec.list_drop.comp (Primrec.succ.comp hk) Primrec.fst) Primrec.snd)))
    (Primrec.const [])).to₂

/-! #### Simulating an arbitrary `ChronMachine A E` -/

section Simulates

variable (M : ChronMachine A E)

def chronRunCode (n : ℕ) : ℕ :=
  let qa := (decode (α := List Bool × List A) n).getD ([], [])
  encode (M.run qa.1 qa.2)

theorem exists_chronCode : ∃ c : Code, ∀ n, Code.eval c n = Part.some (chronRunCode M n) := by
  have hcomp : Computable (chronRunCode M) := by
    unfold chronRunCode
    computable_tac [M.comp]
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hcomp.partrec)
  exact ⟨c, fun n => by rw [hc]; rfl⟩

variable {M} {c : Code} (hc : ∀ n, Code.eval c n = Part.some (chronRunCode M n))

include hc in
theorem cand_chron_sound {m : ℕ} {q : List Bool} {as : List A} {y : List E}
    (h : cand (E := E) (encode c) m q as = some y) : y = M.run q as := by
  unfold cand at h
  rw [ofNat_encode, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, hy⟩ := h
  have := Code.evaln_sound hv
  rw [hc, Part.mem_some_iff, chronRunCode, encodek, Option.getD_some] at this
  subst this
  rw [encodek] at hy
  exact (Option.some_injective _ hy).symm

include hc in
theorem cand_chron_complete (q : List Bool) (as : List A) :
    ∃ s, ∀ m, s ≤ m → cand (E := E) (encode c) m q as = some (M.run q as) := by
  have hmem : encode (M.run q as) ∈ Code.eval c (encode (q, as)) := by
    rw [hc, Part.mem_some_iff, chronRunCode, encodek, Option.getD_some]
  obtain ⟨s, hs⟩ := Code.evaln_complete.1 hmem
  refine ⟨s, fun m hm => ?_⟩
  unfold cand
  rw [ofNat_encode, Option.mem_def.1 (Code.evaln_mono hm hs), Option.bind_some, encodek]

include hc in
theorem sim_prefix_chron (r : List Bool) (as : List A) :
    sim (E := E) (encode c) r as <+: M.run r as := by
  induction as using List.reverseRecOn with
  | nil => simp
  | append_singleton as a ih =>
    rw [sim_append_singleton]
    unfold stepPercept
    split_ifs with hp
    · rcases hf : (List.range (r.length + 1)).findSome? _ with _ | y
      · exact ih.trans (M.causal r as a ▸ List.take_prefix _ _)
      · obtain ⟨m, hm_rng, hm⟩ := findSome?_Valid hf
        rw [List.mem_range] at hm_rng
        rcases hcand : cand (E := E) (encode c) m (r.take m.unpair.1) (as ++ [a]) with _ | y'
        · simp [hcand] at hm
        · simp only [hcand] at hm
          split_ifs at hm with hy
          simp only [Option.some.injEq] at hm
          subst hm
          rw [cand_chron_sound hc hcand]
          exact M.mono_tape _ _ _ (List.take_prefix _ _)
    · exact ih.trans (M.causal r as a ▸ List.take_prefix _ _)

include hc in
theorem sim_complete_chron (ω : Tape) {as : List A} {es : List E} (hlen : as.length = es.length)
    {n : ℕ} (hn : M.run (ω.take n) as = es) :
    ∃ m, sim (E := E) (encode c) (ω.take m) as = es := by
  induction as using List.reverseRecOn generalizing es with
  | nil =>
    have hes : es = [] := List.length_eq_zero_iff.1 hlen.symm
    subst hes
    exact ⟨0, rfl⟩
  | append_singleton as₀ a ih =>
    rcases List.eq_nil_or_concat' es with rfl | ⟨es₀, e, rfl⟩
    · simp at hlen
    simp only [List.length_append, List.length_singleton] at hlen
    have hlen₀ : as₀.length = es₀.length := by omega
    have hn₀ : M.run (ω.take n) as₀ = es₀ := by
      have := congrArg (List.take as₀.length) hn
      rwa [M.causal, hlen₀, List.take_left' rfl] at this
    obtain ⟨m₁, hm₁⟩ := ih hlen₀ hn₀
    set N := max n m₁
    have hMN : M.run (ω.take N) (as₀ ++ [a]) = es₀ ++ [e] :=
      M.run_eq_of_len_eq (ω.take_prefix_take (le_max_left n m₁)) hn (by simp [hlen₀])
    obtain ⟨s, hs⟩ := cand_chron_complete hc (ω.take N) (as₀ ++ [a])
    set m₀ := Nat.pair N s
    set m := max m₁ m₀
    refine ⟨m, ?_⟩
    have hsim₀ : sim (E := E) (encode c) (ω.take m) as₀ = es₀ := by
      have hpre := sim_mono_tape (E := E) (encode c) (ω.take_prefix_take (le_max_left m₁ m₀)) as₀
      rw [hm₁] at hpre
      exact (hpre.eq_of_length_le ((sim_len_le _ _ as₀).trans_eq hlen₀)).symm
    rw [sim_append_singleton, hsim₀]
    unfold stepPercept
    rw [ite_eq_left hlen₀.symm]
    -- Show `findSome?` succeeds at or before `m₀ ≤ m`:
    have hm₀_le : m₀ ≤ m := le_max_right m₁ m₀
    have hN_le : N ≤ m := (Nat.left_le_pair N s).trans hm₀_le
    have hs_le : s ≤ m₀ := Nat.right_le_pair N s
    have hcand₀ : cand (E := E) (encode c) m₀ ((ω.take m).take m₀.unpair.1) (as₀ ++ [a]) =
        some (es₀ ++ [e]) := by
      have hun : m₀.unpair.1 = N := congrArg Prod.fst (Nat.unpair_pair N s)
      rw [hun, Tape.take_take ω hN_le, hs m₀ hs_le, hMN]
    rcases hy : ((List.range ((ω.take m).length + 1)).findSome? fun k =>
        match cand (E := E) (encode c) k ((ω.take m).take k.unpair.1) (as₀ ++ [a]) with
        | some y =>
          if y.length = as₀.length + 1 ∧ encode (y.take as₀.length) = encode es₀ then some y
          else none
        | none => none) with _ | y
    · exfalso
      have hm_mem : m₀ ∈ List.range ((ω.take m).length + 1) := by
        rw [List.mem_range, Tape.length_take]; omega
      have hnone := List.findSome?_eq_none_iff.1 hy m₀ hm_mem
      rw [hcand₀] at hnone
      simp [hlen₀, List.take_left' rfl] at hnone
    · dsimp only
      obtain ⟨k, _, hk⟩ := findSome?_Valid hy
      rcases hck : cand (E := E) (encode c) k ((ω.take m).take k.unpair.1) (as₀ ++ [a]) with _ | y'
      · simp [hck] at hk
      · simp only [hck] at hk
        split_ifs at hk with hvalid
        simp only [Option.some.injEq] at hk
        subst hk
        have hMm : M.run (ω.take m) (as₀ ++ [a]) = es₀ ++ [e] :=
          M.run_eq_of_len_eq (ω.take_prefix_take hN_le) hMN (by simp [hlen₀])
        have hy_pre : y' <+: es₀ ++ [e] := by
          rw [← hMm, cand_chron_sound hc hck]
          exact M.mono_tape _ _ _ (List.take_prefix _ _)
        exact hy_pre.eq_of_length (by simp [hvalid.1, hlen₀])

end Simulates

end Defs

end UChron

/-- **The universal chronological monotone machine** `U^C` over alphabets `A` and `E`. -/
def universalChronMachine (A E : Type) [Primcodable A] [Primcodable E] : ChronMachine A E where
  run := UChron.urun
  len_le := UChron.urun_len_le
  mono_tape := UChron.urun_mono_tape
  causal := UChron.urun_causal
  comp := UChron.primrec_urun.to_comp

theorem universalChronMachine_simulates {A E : Type} [Primcodable A] [Primcodable E]
    (M : ChronMachine A E) :
    ∃ w : List Bool, ChronSimulates (universalChronMachine A E) M w := by
  obtain ⟨c, hc⟩ := UChron.exists_chronCode M
  refine ⟨UMachine.header (encode c), fun ω as es hlen => ?_⟩
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpre : (Tape.prepend (UMachine.header (encode c)) ω).take n <+:
        (Tape.prepend (UMachine.header (encode c)) ω).take
          ((UMachine.header (encode c)).length + n) :=
      Tape.take_prefix_take _ (Nat.le_add_left _ _)
    have h1 := (universalChronMachine A E).run_eq_of_len_eq hpre hn hlen.symm
    change UChron.urun _ as = es at h1
    rw [Tape.take_prepend_add, UChron.urun_header_append] at h1
    have h2 : es <+: M.run (ω.take n) as := h1 ▸ UChron.sim_prefix_chron hc (ω.take n) as
    exact (h2.eq_of_length_le ((M.len_le _ _).trans_eq hlen)).symm
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := UChron.sim_complete_chron hc ω hlen hn
    refine ⟨(UMachine.header (encode c)).length + m, ?_⟩
    change UChron.urun _ as = es
    rw [Tape.take_prepend_add, UChron.urun_header_append]
    exact hm

/-- **Hutter's universal chronological semimeasure `ξ^AI`** (Wyeth–Hutter `2505.17882`, Def. 4):
`ξAI A E := chronM (universalChronMachine A E)`. -/
noncomputable def ξAI (A E : Type) [Primcodable A] [Primcodable E] :
    List A → List E → ℝ≥0∞ :=
  chronM (universalChronMachine A E)

@[simp] theorem ξAI_nil (A E : Type) [Primcodable A] [Primcodable E] : ξAI A E [] [] = 1 :=
  chronM_nil _

theorem isChronSemimeasure_ξAI (A E : Type) [Primcodable A] [Primcodable E] [Fintype E] :
    IsChronSemimeasure (ξAI A E) :=
  isChronSemimeasure_chronM _

theorem lowerSemicomputable_ξAI (A E : Type) [Primcodable A] [Primcodable E] :
    LowerSemicomputable (fun p : List A × List E => ξAI A E p.1 p.2) :=
  lowerSemicomputable_chronM _

theorem ξAI_dominates_chronMachine {A E : Type} [Primcodable A] [Primcodable E]
    (M : ChronMachine A E) : ChronDominates (ξAI A E) (chronM M) := by
  obtain ⟨w, hw⟩ := universalChronMachine_simulates M
  exact ⟨2⁻¹ ^ w.length, by simp, by simp, hw.dominates⟩

/-- **Universal dominance of `ξ^AI`**: `ξAI A E` multiplicatively dominates every lower
semicomputable chronological semimeasure `ν` over `(A, E)`. -/
theorem ξAI_dominates {A E : Type} [Primcodable A] [Primcodable E] [Fintype E]
    {ν : List A → List E → ℝ≥0∞}
    (hν : IsChronSemimeasure ν)
    (hlsc : LowerSemicomputable fun p : List A × List E => ν p.1 p.2) :
    ChronDominates (ξAI A E) ν := by
  obtain ⟨M, hM⟩ := exists_chronMachine_chronM_eq_of_ne_nil hν hlsc
  obtain ⟨w, hw⟩ := universalChronMachine_simulates M
  refine ⟨2⁻¹ ^ w.length, by simp, by simp, fun as es => ?_⟩
  by_cases h : as = [] ∧ es = []
  · rcases h with ⟨rfl, rfl⟩
    rw [ξAI_nil]
    exact mul_le_one' (pow_le_one₀ (by simp) (by simp)) hν.nil_le
  · rw [← hM as es (not_and_or.1 h)]
    exact hw.dominates as es


end SOA.Agency
