import SOA.Solomonoff.DiscreteSemimeasure

/-!
# `Km` is the textbook monotone complexity

`Km U h` (in `SOA.Solomonoff.Complexity`) is the length of a shortest *cylinder program*: a word
`q` such that on every tape beginning with `q` the output of the total machine `U` eventually
begins with `h` (`Describes U q h`). The textbook monotone complexity is
`Km(h) = min {|p| : the output of the machine on input p begins with h}`, for a machine that may
keep computing, and writing output, without reading more input. This file shows that the two
agree up to an additive constant.

## The textbook object

A `StdMonoMachine` is an enumerable relation `rel p h`, read "having read at most the input `p`,
the machine has written an output beginning with `h`", that is monotone in the input, closed
under prefixes of the output, and consistent (the outputs on one input form a chain). Such a
relation is exactly a monotone map from finite inputs to finite-or-infinite outputs,
`p ↦ sup {h | rel p h}`, with enumerable graph: the abstract form of a machine with a one-way
input tape and a one-way output tape. Its complexity `StdMonoMachine.Km` is the displayed
minimum.

## Main results

* `describes_iff_exists_length`: **compactness**. `Describes U q h` iff for some `N` every
  extension of `q` by `N` bits already makes `U` output `h`. So `Describes U` is enumerable
  (`rePred_describes`).
* `MonoMachine.toStd`: the cylinder programs of a total machine `U` form a standard monotone
  machine, with `U.toStd.Km = Km U` by definition (`MonoMachine.Km_toStd`).
* `StdMonoMachine.toMono`, `StdMonoMachine.Km_toMono_le`: every standard monotone machine `R` is
  realised by a total machine with `Km R.toMono h ≤ R.Km h`.
* `Universal.optimal_toStd`: for a universal `U`, the standard machine `U.toStd` is optimal among
  all standard monotone machines.
* `Universal.Km_le_and_le`: for universal `U` and any optimal standard monotone machine `R`,
  `Km U h ≤ R.Km h + c` and `R.Km h ≤ Km U h + c`.
-/

namespace SOA.Solomonoff

open Encodable

variable {α : Type} [Primcodable α]

/-! ### Compactness -/

theorem continuous_restrict_tape (n : ℕ) : Continuous fun (ω : Tape) (i : Fin n) => ω i :=
  continuous_pi fun i => continuous_apply (i : ℕ)

/-- A set of tapes defined by the first `n` bits is open. -/
theorem isOpen_setOf_take_mem (n : ℕ) (P : Set (List Bool)) : IsOpen {ω : Tape | ω.take n ∈ P} :=
  (isOpen_discrete {g : Fin n → Bool | List.ofFn g ∈ P}).preimage (continuous_restrict_tape n)

/-- A set of tapes defined by the first `n` bits is closed. -/
theorem isClosed_setOf_take_mem (n : ℕ) (P : Set (List Bool)) :
    IsClosed {ω : Tape | ω.take n ∈ P} :=
  (isClosed_discrete {g : Fin n → Bool | List.ofFn g ∈ P}).preimage (continuous_restrict_tape n)

/-- **Compactness of cylinder programs** (König's lemma for the binary tree). If `U` eventually
outputs `h` on every tape beginning with `q`, then it does so within a bounded number of further
input bits. -/
theorem describes_iff_exists_length {U : MonoMachine α} {q : List Bool} {h : List α} :
    Describes U q h ↔ ∃ N, ∀ w : List Bool, w.length = N → h <+: U.run (q ++ w) := by
  constructor
  · intro hD
    have hcomp : IsCompact {ω : Tape | ω.take q.length ∈ ({q} : Set (List Bool))} :=
      (isClosed_setOf_take_mem q.length {q}).isCompact
    have hmono : Monotone fun n => {ω : Tape | ω.take n ∈ {p | h <+: U.run p}} :=
      fun n m hnm ω hω => List.IsPrefix.trans hω (U.run_take_prefix ω hnm)
    obtain ⟨n, hn⟩ := hcomp.elim_directed_cover
      (fun n => {ω : Tape | ω.take n ∈ {p | h <+: U.run p}})
      (fun n => isOpen_setOf_take_mem n _)
      (fun ω hω => Set.mem_iUnion.2 (hD ω hω)) hmono.directed_le
    refine ⟨n, fun w hw => ?_⟩
    have h1 : (Tape.prepend (q ++ w) fun _ => false).take (q ++ w).length = q ++ w :=
      Tape.take_prepend _ _
    have hq : (Tape.prepend (q ++ w) fun _ => false).take q.length = q := by
      rw [← Tape.take_take _ (by simp : q.length ≤ (q ++ w).length), h1]
      simp
    have h2 : h <+: U.run ((Tape.prepend (q ++ w) fun _ => false).take n) := hn hq
    have h3 := U.run_take_prefix (Tape.prepend (q ++ w) fun _ => false)
      (by simp [hw] : n ≤ (q ++ w).length)
    rw [h1] at h3
    exact h2.trans h3
  · rintro ⟨N, hN⟩ ω hω
    refine ⟨q.length + N, ?_⟩
    rw [Tape.take_add, hω]
    exact hN _ (by simp)

/-- **`Describes U` is enumerable.** -/
theorem rePred_describes (U : MonoMachine α) :
    REPred fun a : List Bool × List α => Describes U a.1 a.2 := by
  let : DecidableEq α := Encodable.decidableEqOfEncodable α
  have hpre : Primrec₂ fun (h l : List α) => decide (h <+: l) :=
    (Primrec.eq.decide.comp₂ Primrec₂.left
      (Primrec.list_take.comp₂ (Primrec.list_length.comp₂ Primrec₂.left) Primrec₂.right)).of_eq
      fun h l => decide_eq_decide.2 List.prefix_iff_eq_take.symm
  have hcount : Computable fun x : (List Bool × List α) × ℕ =>
      (bitWords x.2).countP fun w => decide (x.1.2 <+: U.run (x.1.1 ++ w)) :=
    Computable.list_countP (f := fun x : (List Bool × List α) × ℕ => bitWords x.2)
      (p := fun x w => decide (x.1.2 <+: U.run (x.1.1 ++ w)))
      (primrec_bitWords.to_comp.comp Computable.snd)
      (hpre.to_comp.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
        (U.comp.comp (Computable.list_append.comp
          (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd)))
  have hf : Computable₂ fun (a : List Bool × List α) (N : ℕ) =>
      if (bitWords N).countP (fun w => decide (a.2 <+: U.run (a.1 ++ w))) = (bitWords N).length
      then some () else none := by
    refine (Computable.cond (c := fun x : (List Bool × List α) × ℕ =>
        decide ((bitWords x.2).countP (fun w => decide (x.1.2 <+: U.run (x.1.1 ++ w))) =
          (bitWords x.2).length))
      (Primrec.eq.decide.to_comp.comp hcount
        ((Computable.list_length.comp primrec_bitWords.to_comp).comp Computable.snd))
      (Computable.const (some ())) (Computable.const none)).of_eq fun x => ?_
    simp only [Bool.cond_decide]
  refine (Partrec.rfindOpt hf).dom_re.of_eq fun a => ?_
  rw [Nat.rfindOpt_dom, describes_iff_exists_length]
  constructor
  · rintro ⟨N, u, hu⟩
    refine ⟨N, fun w hw => ?_⟩
    split_ifs at hu with hc
    · simpa using List.countP_eq_length.1 hc w (mem_bitWords.2 hw)
    · simp at hu
  · rintro ⟨N, hN⟩
    refine ⟨N, (), ?_⟩
    rw [ite_eq_left (List.countP_eq_length.2 fun w hw => by simpa using hN w (mem_bitWords.1 hw))]
    rfl

/-! ### Standard monotone machines -/

/-- A monotone machine in the textbook sense, given by its enumerable input/output relation:
`rel p h` means that, having read at most the input `p`, the machine has written an output
beginning with `h`. -/
structure StdMonoMachine (α : Type) [Primcodable α] where
  /-- Having read at most `p`, the machine has written an output beginning with `h`. -/
  rel : List Bool → List α → Prop
  /-- The relation is enumerable. -/
  re : REPred fun a : List Bool × List α => rel a.1 a.2
  /-- Every output begins with the empty word. -/
  nil : ∀ p, rel p []
  /-- More input does not retract output. -/
  mono : ∀ {p p' : List Bool} {h : List α}, p <+: p' → rel p h → rel p' h
  /-- A prefix of the output written is output written. -/
  prefix_closed : ∀ {p : List Bool} {h h' : List α}, h' <+: h → rel p h → rel p h'
  /-- The outputs on one input are prefixes of a single (finite or infinite) sequence. -/
  consistent : ∀ {p : List Bool} {h h' : List α}, rel p h → rel p h' → h <+: h' ∨ h' <+: h

namespace StdMonoMachine

/-- Monotone complexity on a standard monotone machine: the length of a shortest input on which
the output begins with `h`. -/
noncomputable def Km (R : StdMonoMachine α) (h : List α) : ℕ∞ :=
  sInf ((fun p : List Bool => (p.length : ℕ∞)) '' {p | R.rel p h})

theorem Km_le {R : StdMonoMachine α} {p : List Bool} {h : List α} (hp : R.rel p h) :
    R.Km h ≤ p.length :=
  csInf_le' ⟨p, hp, rfl⟩

theorem exists_eq_Km {R : StdMonoMachine α} {h : List α} (hK : R.Km h ≠ ⊤) :
    ∃ p, R.rel p h ∧ (p.length : ℕ∞) = R.Km h := by
  have hne : ((fun p : List Bool => (p.length : ℕ∞)) '' {p | R.rel p h}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hK (by rw [Km, hempty, sInf_empty])
  obtain ⟨p, hp, hpl⟩ := csInf_mem hne
  exact ⟨p, hp, hpl⟩

/-- A standard monotone machine is *optimal* when its complexity is, up to an additive constant,
at most that of every standard monotone machine. The textbook `Km` is the complexity of an
optimal one. -/
def Optimal (R : StdMonoMachine α) : Prop :=
  ∀ R' : StdMonoMachine α, ∃ c : ℕ, ∀ h, R.Km h ≤ R'.Km h + c

end StdMonoMachine

/-- The cylinder programs of a total monotone machine form a standard monotone machine: its
output on the input `p` is everything `U` is bound to output on tapes beginning with `p`. -/
def MonoMachine.toStd (U : MonoMachine α) : StdMonoMachine α where
  rel := Describes U
  re := rePred_describes U
  nil _ _ _ := ⟨0, List.nil_prefix⟩
  mono := by
    intro p p' h hpp hD ω hω
    refine hD ω ?_
    rw [← Tape.take_take ω hpp.length_le, hω]
    exact (List.prefix_iff_eq_take.1 hpp).symm
  prefix_closed hh hD ω hω := (hD ω hω).imp fun _ hn => hh.trans hn
  consistent := by
    intro p h h' hD hD'
    obtain ⟨n, hn⟩ := hD (Tape.prepend p fun _ => false) (Tape.take_prepend _ _)
    obtain ⟨n', hn'⟩ := hD' (Tape.prepend p fun _ => false) (Tape.take_prepend _ _)
    exact List.prefix_or_prefix_of_prefix
      (hn.trans (U.run_take_prefix _ (le_max_left n n')))
      (hn'.trans (U.run_take_prefix _ (le_max_right n n')))

/-- The complexity of the standard machine of `U` is `Km U`, by definition. -/
@[simp] theorem MonoMachine.Km_toStd (U : MonoMachine α) (h : List α) : U.toStd.Km h = Km U h :=
  rfl

/-! ### Realising a standard monotone machine by a total machine -/

namespace StdMonoMachine

variable (R : StdMonoMachine α)

/-- `rel p h` has been enumerated within `s` steps. -/
noncomputable def seen (s : ℕ) (p : List Bool) (h : List α) : Bool :=
  (stageEval (f := fun a : List Bool × List α => Part.assert (R.rel a.1 a.2) fun _ => Part.some ())
    R.re s (p, h)).isSome

/-- Within `|w|` steps, `h` has been enumerated as output on some prefix of `w`. -/
noncomputable def ok (w : List Bool) (h : List α) : Bool :=
  (List.range (w.length + 1)).any fun j => R.seen w.length (w.take j) h

/-- The `i`-th candidate output on `w`. -/
noncomputable def candAt (w : List Bool) (i : ℕ) : List α :=
  (decode (α := List α) i).elim [] fun h => bif R.ok w h then h else []

/-- The longest of the first `i` candidate outputs on `w`. -/
noncomputable def runBest (w : List Bool) : ℕ → List α
  | 0 => []
  | i + 1 => if (runBest w i).length < (R.candAt w i).length then R.candAt w i else runBest w i

/-- The output of the total machine on the input word `w`: the longest output enumerated, within
`|w|` steps and among the first `|w|` candidates, on a prefix of `w`. -/
noncomputable def run (w : List Bool) : List α := R.runBest w w.length

variable {R}

theorem rel_of_seen {s : ℕ} {p : List Bool} {h : List α} (hs : R.seen s p h = true) :
    R.rel p h := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨hr, -⟩ := Part.mem_assert_iff.1 (stageEval_sound
    (f := fun a : List Bool × List α => Part.assert (R.rel a.1 a.2) fun _ => Part.some ())
    (hf := R.re) hu)
  exact hr

theorem exists_seen {p : List Bool} {h : List α} (hr : R.rel p h) : ∃ s, R.seen s p h = true := by
  obtain ⟨s, hs⟩ := stageEval_complete (hf := R.re) (a := (p, h)) (b := ())
    (Part.mem_assert_iff.2 ⟨hr, Part.mem_some _⟩)
  exact ⟨s, by rw [seen, hs]; rfl⟩

theorem seen_mono {s s' : ℕ} {p : List Bool} {h : List α} (hss : s ≤ s')
    (hs : R.seen s p h = true) : R.seen s' p h = true := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hs
  rw [seen, stageEval_mono hss hu]; rfl

theorem ok_iff {w : List Bool} {h : List α} :
    R.ok w h = true ↔ ∃ j ≤ w.length, R.seen w.length (w.take j) h = true := by
  simp [ok]

theorem rel_of_ok {w : List Bool} {h : List α} (hok : R.ok w h = true) : R.rel w h := by
  obtain ⟨j, -, hj⟩ := ok_iff.1 hok
  exact R.mono (List.take_prefix j w) (rel_of_seen hj)

theorem ok_mono {w w' : List Bool} {h : List α} (hww : w <+: w') (hok : R.ok w h = true) :
    R.ok w' h = true := by
  obtain ⟨j, hj, hs⟩ := ok_iff.1 hok
  refine ok_iff.2 ⟨j, hj.trans hww.length_le, seen_mono hww.length_le ?_⟩
  have : w'.take j = w.take j := by
    conv_rhs => rw [List.prefix_iff_eq_take.1 hww]
    rw [List.take_take, min_eq_left hj]
  rwa [this]

theorem rel_candAt (w : List Bool) (i : ℕ) : R.rel w (R.candAt w i) := by
  rw [candAt]
  rcases decode (α := List α) i with - | h
  · exact R.nil w
  · rcases hok : R.ok w h with - | -
    · simpa [hok] using R.nil w
    · simpa [hok] using rel_of_ok hok

theorem candAt_eq {w : List Bool} {i : ℕ} {h : List α} (hd : decode (α := List α) i = some h)
    (hok : R.ok w h = true) : R.candAt w i = h := by
  simp [candAt, hd, hok]

theorem rel_runBest (w : List Bool) (i : ℕ) : R.rel w (R.runBest w i) := by
  induction i with
  | zero => exact R.nil w
  | succ i ih => rw [runBest]; split_ifs; exacts [rel_candAt w i, ih]

theorem length_candAt_le_runBest (w : List Bool) {i' i : ℕ} (h : i' < i) :
    (R.candAt w i').length ≤ (R.runBest w i).length := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [runBest]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with hlt | rfl
    · split_ifs with hc
      · exact (ih hlt).trans hc.le
      · exact ih hlt
    · split_ifs with hc
      · exact le_rfl
      · exact not_lt.1 hc

theorem runBest_eq (w : List Bool) (i : ℕ) :
    R.runBest w i = [] ∨ ∃ i' < i, R.runBest w i = R.candAt w i' := by
  induction i with
  | zero => exact .inl rfl
  | succ i ih =>
    rw [runBest]
    split_ifs
    · exact .inr ⟨i, i.lt_succ_self, rfl⟩
    · exact ih.imp id fun ⟨i', hi', he⟩ => ⟨i', hi'.trans i.lt_succ_self, he⟩

/-- Any candidate among the first `|w|` that is `ok` on `w` is a prefix of the output on `w`. -/
theorem prefix_run {w : List Bool} {i : ℕ} {h : List α} (hi : i < w.length)
    (hd : decode (α := List α) i = some h) (hok : R.ok w h = true) : h <+: R.run w := by
  have hlen : h.length ≤ (R.run w).length := by
    simpa [run, candAt_eq hd hok] using length_candAt_le_runBest (R := R) w hi
  rcases R.consistent (rel_of_ok hok) (rel_runBest w w.length) with hp | hp
  · exact hp
  · exact (hp.eq_of_length (le_antisymm hp.length_le hlen)).symm ▸ List.prefix_rfl

theorem run_mono (w w' : List Bool) (hww : w <+: w') : R.run w <+: R.run w' := by
  rcases runBest_eq (R := R) w w.length with h0 | ⟨i, hi, he⟩
  · rw [run, h0]; exact List.nil_prefix
  · by_cases hnil : R.candAt w i = []
    · rw [run, he, hnil]; exact List.nil_prefix
    · rcases hd : decode (α := List α) i with - | h
      · simp [candAt, hd] at hnil
      · rcases hok : R.ok w h with - | -
        · simp [candAt, hd, hok] at hnil
        · rw [run, he, candAt_eq hd hok]
          exact prefix_run (hi.trans_le hww.length_le) hd (ok_mono hww hok)

variable (R)

theorem primrec_run : Primrec R.run := by
  have hseen : Primrec fun a : ℕ × List Bool × List α => R.seen a.1 a.2.1 a.2.2 :=
    Primrec.option_isSome.comp ((primrec_stageEval R.re).comp Primrec.fst Primrec.snd)
  have hok : Primrec fun a : List Bool × List α => R.ok a.1 a.2 :=
    Primrec.list_any (f := fun a : List Bool × List α => List.range (a.1.length + 1))
      (p := fun a j => R.seen a.1.length (a.1.take j) a.2)
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst)))
      (hseen.comp (Primrec.pair (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.list_take.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)))).to₂
  have hcand : Primrec fun a : List Bool × ℕ => R.candAt a.1 a.2 := by
    refine (Primrec.option_casesOn
      (o := fun a : List Bool × ℕ => decode (α := List α) a.2)
      (Primrec.decode.comp Primrec.snd) (Primrec.const [])
      (Primrec.cond (hok.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
        Primrec.snd (Primrec.const [])).to₂).of_eq fun a => ?_
    rw [candAt]
    rcases decode (α := List α) a.2 with - | h <;> rfl
  have hC : Primrec fun b : List Bool × ℕ × List α => R.candAt b.1 b.2.1 :=
    hcand.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))
  have hstep : Primrec₂ fun (w : List Bool) (p : ℕ × List α) =>
      if p.2.length < (R.candAt w p.1).length then R.candAt w p.1 else p.2 :=
    (Primrec.ite (Primrec.nat_lt.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_length.comp hC)) hC (Primrec.snd.comp Primrec.snd)).to₂
  have hbest : Primrec₂ fun (w : List Bool) (i : ℕ) => R.runBest w i := by
    refine (Primrec.nat_rec (Primrec.const []) hstep).of_eq fun w i => ?_
    induction i with
    | zero => rfl
    | succ i ih => simp only [runBest] at ih ⊢; rw [← ih]
  exact hbest.comp Primrec.id Primrec.list_length

/-- A total monotone machine realising the standard monotone machine `R`. -/
noncomputable def toMono : MonoMachine α where
  run := R.run
  mono := run_mono
  comp := R.primrec_run.to_comp

variable {R}

/-- An input on which `R` outputs `h` is a cylinder program for `h` on `R.toMono`. -/
theorem describes_toMono {p : List Bool} {h : List α} (hr : R.rel p h) :
    Describes R.toMono p h := by
  intro ω hω
  obtain ⟨s, hs⟩ := exists_seen hr
  refine ⟨max (max s p.length) (encode h + 1), ?_⟩
  set n := max (max s p.length) (encode h + 1) with hn
  have hlen : (ω.take n).length = n := Tape.length_take _ _
  have hpn : p.length ≤ n := (le_max_right s p.length).trans (le_max_left _ _)
  have hok : R.ok (ω.take n) h = true := by
    refine ok_iff.2 ⟨p.length, by rw [hlen]; exact hpn, ?_⟩
    rw [hlen, Tape.take_take ω hpn, hω]
    exact seen_mono ((le_max_left s p.length).trans (le_max_left _ _)) hs
  have hi : encode h < (ω.take n).length := by
    rw [hlen]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  exact prefix_run hi (encodek h) hok

theorem Km_toMono_le (R : StdMonoMachine α) (h : List α) :
    SOA.Solomonoff.Km R.toMono h ≤ R.Km h := by
  by_cases hK : R.Km h = ⊤
  · rw [hK]; exact le_top
  obtain ⟨p, hp, hpl⟩ := exists_eq_Km hK
  rw [← hpl]
  exact Km_le_of_describes (describes_toMono hp)

end StdMonoMachine

/-! ### `Km` of a universal machine is the textbook `Km` -/

/-- A universal machine is at least as good as every standard monotone machine. -/
theorem Universal.Km_le_stdKm {U : MonoMachine α} (hU : Universal U) (R : StdMonoMachine α) :
    ∃ c : ℕ, ∀ h, Km U h ≤ R.Km h + c := by
  obtain ⟨c, hc⟩ := hU.Km_le R.toMono
  exact ⟨c, fun h => (hc h).trans (add_le_add_left (R.Km_toMono_le h) _)⟩

/-- **The cylinder programs of a universal machine form an optimal standard monotone machine.** -/
theorem Universal.optimal_toStd {U : MonoMachine α} (hU : Universal U) : U.toStd.Optimal :=
  fun R => hU.Km_le_stdKm R

/-- **`Km` is the textbook monotone complexity up to an additive constant**: for a universal `U`
and any optimal standard monotone machine `R`, `Km U` and `R.Km` differ by at most a constant. -/
theorem Universal.Km_le_and_le {U : MonoMachine α} (hU : Universal U) {R : StdMonoMachine α}
    (hR : R.Optimal) : ∃ c : ℕ, ∀ h, Km U h ≤ R.Km h + c ∧ R.Km h ≤ Km U h + c := by
  obtain ⟨c₁, h₁⟩ := hU.Km_le_stdKm R
  obtain ⟨c₂, h₂⟩ := hR U.toStd
  refine ⟨max c₁ c₂, fun h => ⟨(h₁ h).trans ?_, (h₂ h).trans ?_⟩⟩
  · exact add_le_add_right (by exact_mod_cast le_max_left c₁ c₂) _
  · exact add_le_add_right (by exact_mod_cast le_max_right c₁ c₂) _

/-! ### Instances -/

/-- An optimal standard monotone machine exists. -/
example (α : Type) [Primcodable α] : ∃ R : StdMonoMachine α, R.Optimal :=
  ⟨_, (universalMachine_universal α).optimal_toStd⟩

/-- Optimality is a real condition: the machine that never outputs anything is not optimal. -/
example : ¬(MonoMachine.const ([] : List Bool)).toStd.Optimal := by
  intro hopt
  obtain ⟨c, hc⟩ := hopt (MonoMachine.const [true]).toStd
  have h0 : (MonoMachine.const [true]).toStd.Km [true] = 0 := Km_const [true]
  have htop : (MonoMachine.const ([] : List Bool)).toStd.Km [true] = ⊤ := by
    rw [MonoMachine.Km_toStd, Km]
    convert sInf_empty
    rw [Set.image_eq_empty]
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hD
    obtain ⟨n, hn⟩ := hD (Tape.prepend q fun _ => false) (Tape.take_prepend _ _)
    exact absurd hn (by simp [MonoMachine.const])
  have := hc [true]
  rw [htop, h0, zero_add] at this
  exact absurd this (by simp)

/-- Compactness on a concrete machine: `firstBit` outputs `[true]` on every tape beginning with
`[true]`, and the bound `N = 0` witnesses it. -/
example : Describes firstBit [true] [true] :=
  describes_iff_exists_length.2 ⟨0, fun w hw => by
    rw [List.length_eq_zero_iff.1 hw]; decide⟩

end SOA.Solomonoff

#print axioms SOA.Solomonoff.describes_iff_exists_length
#print axioms SOA.Solomonoff.Universal.optimal_toStd
#print axioms SOA.Solomonoff.Universal.Km_le_and_le
