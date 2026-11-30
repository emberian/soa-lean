import SOA.Solomonoff.Universal

/-!
# Armstrong's prefix-free language `L`, made universal

Armstrong's `P_L(h) = Σ_{q → h} 2^{-|q|}` sums over the programs `q` of a prefix-free language
`L`. In this development such a language is a *program-then-stream* machine
(`IsProgramMachine U D out`, `SOA.Solomonoff.Measure`): it reads one complete program `q ∈ D`
and from then on its output depends only on `q` and on the number of further bits read (a
clock), never on their values. For those machines `M_eq_tsum_of_programMachine` says
`M U h = P_L(h)`.

## Main results

* `IsProgramMachine.not_universal`: **no program-then-stream machine is universal** in the
  frozen sense (`Universal`), as soon as the output alphabet has two distinct letters. A
  universal machine must simulate the machine that copies its input, whose output depends on
  every bit of the tape; a program-then-stream machine stops looking at the tape after
  finitely many bits.
* So the right statement is universality *within* program-then-stream machines.
  `progMachine W` turns any monotone machine `W` into a program-then-stream machine: it waits
  for `W`'s first output, takes the input read so far as the program, and from then on feeds `W`
  zeros instead of the tape. Its programs form the prefix-free set `firstOutputs W`
  (`isPrefixFree_firstOutputs`, `isProgramMachine_progMachine`).
* `prefixUniversalMachine α := progMachine (universalMachine α)`.
  `prefixUniversalMachine_simulates`: it simulates (in the frozen sense `Simulates`, on every
  tape) every program-then-stream machine `T`, for any program set of `T`.
* `M_prefixUniversalMachine`: `M (prefixUniversalMachine α) h = P_L(h)` for the prefix-free
  language `L = prefixUniversalPrograms α`, and `prefixUniversalMachine_dominates`: this `P_L`
  dominates `P_{L'}` of every program-then-stream machine up to a constant factor.

Background: monotone machines, Zvonkin–Levin (1970); Armstrong's `P_L`, `source/post.md`.
-/

namespace SOA.Solomonoff

open InformationTheory

variable {α : Type} [Primcodable α]

/-! ### A tape fact -/

/-- On a tape that is constantly `false` after `w`, the first `w.length + m` bits are `w` followed
by `m` zeros. -/
theorem Tape.take_prepend_false (w : List Bool) (m : ℕ) :
    (Tape.prepend w fun _ => false).take (w.length + m) = w ++ List.replicate m false := by
  rw [Tape.take_prepend_add]
  congr 1
  exact Tape.take_eq_iff.2 ⟨by simp, fun i hi => by simp⟩

/-! ### Program-then-stream machines never stop depending only on their program -/

/-- For a program-then-stream machine the output read off a tape depends only on the program at
the start of the tape. -/
theorem IsProgramMachine.produces_iff {U : MonoMachine α} {D : Set (List Bool)}
    {out : List Bool → ℕ → List α} (hU : IsProgramMachine U D out) {q : List Bool} (hq : q ∈ D)
    {ω ω' : Tape} (h : ω.take q.length = q) (h' : ω'.take q.length = q) (x : List α) :
    (∃ n, x <+: U.run (ω.take n)) ↔ ∃ n, x <+: U.run (ω'.take n) := by
  have key : ∀ {ω ω' : Tape}, ω.take q.length = q → ω'.take q.length = q →
      (∃ n, x <+: U.run (ω.take n)) → ∃ n, x <+: U.run (ω'.take n) := by
    rintro ω ω' h h' ⟨n, hn⟩
    refine ⟨max n q.length, ?_⟩
    have hq₁ : q <+: ω.take (max n q.length) :=
      (Tape.prefix_take_iff (le_max_right _ _)).2 h
    have hq₂ : q <+: ω'.take (max n q.length) :=
      (Tape.prefix_take_iff (le_max_right _ _)).2 h'
    rw [(hU _).1 q hq hq₂, Tape.length_take, ← Tape.length_take ω (max n q.length),
      ← (hU _).1 q hq hq₁]
    exact hn.trans (U.run_take_prefix ω (le_max_left _ _))
  exact ⟨key h h', key h' h⟩

/-! ### No program-then-stream machine is universal -/

/-- The machine that copies its input, writing `f b` for each bit `b`. -/
def mapMachine (f : Bool → α) : MonoMachine α where
  run p := p.map f
  mono := by
    rintro p q ⟨t, rfl⟩
    exact ⟨t.map f, (List.map_append ..).symm⟩
  comp := (Primrec.list_map Primrec.id ((Primrec.dom_bool f).comp Primrec.snd).to₂).to_comp

/-- A program-then-stream machine simulates the copy machine after no prefix `c`: the copy
machine's output depends on every bit of the tape. -/
theorem IsProgramMachine.not_simulates_mapMachine {U : MonoMachine α} {D : Set (List Bool)}
    {out : List Bool → ℕ → List α} (hU : IsProgramMachine U D out) {a b : α} (hab : a ≠ b)
    (c : List Bool) : ¬ Simulates U (mapMachine fun x => bif x then a else b) c := by
  intro hc
  set f : Bool → α := fun x => bif x then a else b
  set ω : Tape := fun _ => false
  -- the copy machine outputs `[b]` on `ω`, so `U` reads a whole program `q` on `c ++ ω`
  obtain ⟨N, hN⟩ := (hc ω [b]).2 ⟨1, by simp [mapMachine, Tape.take, f, ω]⟩
  obtain ⟨q, hqD, hqN⟩ : ∃ q ∈ D, q <+: (Tape.prepend c ω).take N := by
    by_contra hcon
    push Not at hcon
    rw [(hU _).2 hcon] at hN
    simp at hN
  set L := q.length
  -- flip the bit of `ω` at position `L`: `U` cannot see it, the copy machine can
  set ω' : Tape := fun i => decide (i = L)
  have hL : L ≤ N := by simpa [L] using hqN.length_le
  have hq : (Tape.prepend c ω).take L = q := (Tape.prefix_take_iff hL).1 hqN
  have hq' : (Tape.prepend c ω').take L = q := by
    rw [← hq]
    refine Tape.take_eq_iff.2 ⟨by simp, fun i hi => ?_⟩
    simp only [Tape.length_take] at hi
    simp only [Tape.getElem_take, Tape.prepend, ω, ω']
    split_ifs <;> simp; omega
  set x := (ω.take (L + 1)).map f
  have hT : ∃ n, x <+: (mapMachine f).run (ω.take n) := ⟨L + 1, List.prefix_rfl⟩
  obtain ⟨n, hn⟩ := (hc ω' x).1 (((hU.produces_iff hqD hq hq' x)).1 ((hc ω x).2 hT))
  have hlen : L < n := by
    have := hn.length_le
    simp [x, mapMachine] at this
    omega
  have := hn.getElem (i := L) (by simp [x])
  simp [x, mapMachine, Tape.getElem_take, f, ω, ω'] at this
  exact hab this.symm

/-- **No program-then-stream machine is universal** (for an alphabet with two letters). -/
theorem IsProgramMachine.not_universal {U : MonoMachine α} {D : Set (List Bool)}
    {out : List Bool → ℕ → List α} (hU : IsProgramMachine U D out) {a b : α} (hab : a ≠ b) :
    ¬ Universal U := fun hUniv =>
  let ⟨c, hc⟩ := hUniv (mapMachine fun x => bif x then a else b)
  hU.not_simulates_mapMachine hab c hc

/-! ### Turning a monotone machine into a program-then-stream machine -/

/-- `firstOutputAux W p n`: the least `i < n` such that `W` outputs something on `p.take i`. -/
def firstOutputAux (W : MonoMachine α) (p : List Bool) : ℕ → Option ℕ
  | 0 => none
  | n + 1 => Option.casesOn (firstOutputAux W p n)
      (bif (W.run (p.take n)).head?.isSome then some n else none) some

theorem firstOutputAux_spec (W : MonoMachine α) (p : List Bool) (n : ℕ) :
    (firstOutputAux W p n = none ↔ ∀ j < n, W.run (p.take j) = []) ∧
      ∀ i, firstOutputAux W p n = some i ↔
        i < n ∧ W.run (p.take i) ≠ [] ∧ ∀ j < i, W.run (p.take j) = [] := by
  induction n with
  | zero => simp [firstOutputAux]
  | succ n ih =>
    rcases h : firstOutputAux W p n with - | i₀
    · have hall := ih.1.1 h
      by_cases hn : W.run (p.take n) = []
      · have hval : firstOutputAux W p (n + 1) = none := by
          simp [firstOutputAux, h, hn]
        refine ⟨⟨fun _ j hj => ?_, fun _ => hval⟩, fun i => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hall j hj
          · exact hn
        · rw [hval]
          simp only [reduceCtorEq, false_iff, not_and]
          intro hi hne _
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact hne (hall i hi)
          · exact hne hn
      · have hval : firstOutputAux W p (n + 1) = some n := by
          simp [firstOutputAux, h, hn]
        refine ⟨⟨fun h' => by simp [hval] at h', fun H => absurd (H n n.lt_succ_self) hn⟩,
          fun i => ?_⟩
        rw [hval, Option.some_inj]
        constructor
        · rintro rfl
          exact ⟨n.lt_succ_self, hn, hall⟩
        · rintro ⟨hi, hne, hlt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact absurd (hall i hi) hne
          · rfl
    · obtain ⟨hlt, hne, hmin⟩ := (ih.2 i₀).1 h
      have hval : firstOutputAux W p (n + 1) = some i₀ := by simp [firstOutputAux, h]
      refine ⟨⟨fun h' => by simp [hval] at h', fun H => absurd (H i₀ (by omega)) hne⟩,
        fun i => ?_⟩
      rw [hval, Option.some_inj]
      constructor
      · rintro rfl
        exact ⟨by omega, hne, hmin⟩
      · rintro ⟨_, hne', hmin'⟩
        rcases lt_trichotomy i i₀ with h1 | h1 | h1
        · exact absurd (hmin i h1) hne'
        · exact h1.symm
        · exact absurd (hmin' i₀ h1) hne

/-- The length of the shortest prefix of `p` on which `W` outputs something, if any. -/
def firstOutput (W : MonoMachine α) (p : List Bool) : Option ℕ :=
  firstOutputAux W p (p.length + 1)

theorem firstOutput_eq_none_iff {W : MonoMachine α} {p : List Bool} :
    firstOutput W p = none ↔ ∀ j ≤ p.length, W.run (p.take j) = [] := by
  rw [firstOutput, (firstOutputAux_spec W p _).1]
  simp only [Nat.lt_succ_iff]

theorem firstOutput_eq_some_iff {W : MonoMachine α} {p : List Bool} {i : ℕ} :
    firstOutput W p = some i ↔
      i ≤ p.length ∧ W.run (p.take i) ≠ [] ∧ ∀ j < i, W.run (p.take j) = [] := by
  rw [firstOutput, (firstOutputAux_spec W p _).2]
  simp only [Nat.lt_succ_iff]

/-- The programs of `progMachine W`: the shortest inputs on which `W` outputs something. -/
def firstOutputs (W : MonoMachine α) : Set (List Bool) :=
  {q | W.run q ≠ [] ∧ ∀ j < q.length, W.run (q.take j) = []}

theorem isPrefixFree_firstOutputs (W : MonoMachine α) : IsPrefixFree (firstOutputs W) := by
  intro x hx y hy hxy
  rcases (hxy.length_le).lt_or_eq with hlt | heq
  · have := hy.2 _ hlt
    rw [← List.prefix_iff_eq_take.1 hxy] at this
    exact absurd this hx.1
  · exact hxy.eq_of_length heq

theorem firstOutput_eq_length {W : MonoMachine α} {p q : List Bool} (hq : q ∈ firstOutputs W)
    (hqp : q <+: p) : firstOutput W p = some q.length := by
  have htake : p.take q.length = q := (List.prefix_iff_eq_take.1 hqp).symm
  refine firstOutput_eq_some_iff.2 ⟨hqp.length_le, by rw [htake]; exact hq.1, fun j hj => ?_⟩
  rw [← hq.2 j hj, ← htake, List.take_take, min_eq_left hj.le]

/-- The run function of `progMachine W`: nothing until `W`'s first output, on the shortest prefix
`q` of the input where it appears; from then on, `W` run on `q` followed by zeros, one zero per
further input bit. -/
def progRun (W : MonoMachine α) (p : List Bool) : List α :=
  Option.casesOn (firstOutput W p) [] fun i =>
    W.run (p.take i ++ List.replicate (p.length - i) false)

theorem progRun_of_firstOutput {W : MonoMachine α} {p : List Bool} {i : ℕ}
    (h : firstOutput W p = some i) :
    progRun W p = W.run (p.take i ++ List.replicate (p.length - i) false) := by
  rw [progRun, h]

theorem progRun_of_firstOutput_none {W : MonoMachine α} {p : List Bool}
    (h : firstOutput W p = none) : progRun W p = [] := by
  rw [progRun, h]

theorem replicate_prefix_replicate {β : Type*} (b : β) {m m' : ℕ} (h : m ≤ m') :
    List.replicate m b <+: List.replicate m' b :=
  ⟨List.replicate (m' - m) b, by rw [← List.replicate_add, Nat.add_sub_cancel' h]⟩

theorem progRun_mono (W : MonoMachine α) (p p' : List Bool) (h : p <+: p') :
    progRun W p <+: progRun W p' := by
  rcases hp : firstOutput W p with - | i
  · rw [progRun_of_firstOutput_none hp]; exact List.nil_prefix
  · obtain ⟨hi, hne, hmin⟩ := firstOutput_eq_some_iff.1 hp
    have htake : ∀ j ≤ p.length, p'.take j = p.take j := fun j hj => by
      rw [List.prefix_iff_eq_take.1 h, List.take_take, min_eq_left hj]
    have hp' : firstOutput W p' = some i := by
      refine firstOutput_eq_some_iff.2 ⟨hi.trans h.length_le, by rwa [htake i hi], fun j hj => ?_⟩
      rw [htake j (by omega)]; exact hmin j hj
    rw [progRun_of_firstOutput hp, progRun_of_firstOutput hp', htake i hi]
    exact W.mono _ _ ((List.prefix_append_right_inj _).2
      (replicate_prefix_replicate _ (Nat.sub_le_sub_right h.length_le _)))

theorem firstOutput_computable (W : MonoMachine α) : Computable (firstOutput W) := by
  have hstep : Computable₂ fun (p : List Bool) (s : ℕ × Option ℕ) =>
      (Option.casesOn s.2 (bif (W.run (p.take s.1)).head?.isSome then some s.1 else none) some :
        Option ℕ) := by
    refine Computable.option_casesOn (Computable.snd.comp Computable.snd)
      (Computable.cond ?_ (Computable.option_some.comp (Computable.fst.comp Computable.snd))
        (Computable.const none)) (Computable.option_some.comp Computable.snd).to₂
    exact (Primrec.option_isSome.comp Primrec.list_head?).to_comp.comp
      (W.comp.comp ((Primrec.list_take.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).to_comp))
  refine (Computable.nat_rec (Computable.succ.comp Computable.list_length) (Computable.const none)
    hstep).of_eq fun p => ?_
  rw [firstOutput, ← Nat.succ_eq_add_one]
  generalize p.length.succ = N
  induction N with
  | zero => rfl
  | succ n ih => simp only [firstOutputAux, ← ih]

theorem progRun_computable (W : MonoMachine α) : Computable (progRun W) := by
  have hzeros : Primrec fun n : ℕ => List.replicate n false :=
    (Primrec.list_map Primrec.list_range (Primrec.const false).to₂).of_eq fun n => by
      simp [List.map_const']
  have hin : Computable fun a : List Bool × ℕ =>
      a.1.take a.2 ++ List.replicate (a.1.length - a.2) false :=
    (Primrec.list_append.comp (Primrec.list_take.comp Primrec.snd Primrec.fst)
      (hzeros.comp (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.fst)
        Primrec.snd))).to_comp
  exact Computable.option_casesOn (firstOutput_computable W) (Computable.const [])
    (W.comp.comp hin).to₂

/-- **Program-then-stream form of a monotone machine.** It waits for `W`'s first output, takes
the input read so far as its program, and afterwards ignores the tape, feeding `W` zeros. -/
def progMachine (W : MonoMachine α) : MonoMachine α where
  run := progRun W
  mono := progRun_mono W
  comp := progRun_computable W

/-- `progMachine W` is a program-then-stream machine over the prefix-free set `firstOutputs W`;
program `q` streams `W`'s output on `q` followed by zeros. -/
theorem isProgramMachine_progMachine (W : MonoMachine α) :
    IsProgramMachine (progMachine W) (firstOutputs W)
      (fun q n => W.run (q ++ List.replicate n false)) := by
  intro p
  constructor
  · intro q hq hqp
    change progRun W p = _
    rw [progRun_of_firstOutput (firstOutput_eq_length hq hqp), ← List.prefix_iff_eq_take.1 hqp]
  · intro H
    change progRun W p = []
    rcases hp : firstOutput W p with - | i
    · exact progRun_of_firstOutput_none hp
    · exfalso
      obtain ⟨hi, hne, hmin⟩ := firstOutput_eq_some_iff.1 hp
      refine H (p.take i) ⟨hne, fun j hj => ?_⟩ (List.take_prefix _ _)
      rw [List.length_take, min_eq_left hi] at hj
      rw [List.take_take, min_eq_left hj.le]
      exact hmin j hj

/-- **`progMachine` keeps simulations of program-then-stream machines.** Suppose `W` simulates a
program-then-stream machine `T` after `c`, never outputs more on `c ++ w` than `T` does on `w`,
and outputs nothing on `c` itself. Then `progMachine W` simulates `T` after `c` too. -/
theorem progMachine_simulates {W T : MonoMachine α} {c : List Bool} {D : Set (List Bool)}
    {out : List Bool → ℕ → List α} (hT : IsProgramMachine T D out) (hWT : Simulates W T c)
    (hlag : ∀ w, W.run (c ++ w) <+: T.run w) (hc : W.run c = []) :
    Simulates (progMachine W) T c := by
  intro ω x
  set τ := Tape.prepend c ω
  by_cases hfire : ∃ n, W.run (τ.take n) ≠ []
  · classical
    set i := Nat.find hfire
    have hi : W.run (τ.take i) ≠ [] := Nat.find_spec hfire
    have hmin : ∀ j < i, W.run (τ.take j) = [] := fun j hj => by
      simpa using Nat.find_min hfire hj
    have hci : c.length ≤ i := by
      by_contra hlt
      push Not at hlt
      apply hi
      have := W.mono _ _ (τ.take_prefix_take hlt.le)
      rw [Tape.take_prepend, hc] at this
      exact List.prefix_nil.1 this
    obtain ⟨k, hk⟩ : ∃ k, i = c.length + k := ⟨i - c.length, by omega⟩
    set w₀ := ω.take k
    have hτi : τ.take i = c ++ w₀ := by rw [hk]; exact Tape.take_prepend_add c ω k
    -- `T` has read a whole program `q` within `w₀`
    obtain ⟨q, hqD, hqw⟩ : ∃ q ∈ D, q <+: w₀ := by
      by_contra hcon
      push Not at hcon
      apply hi
      rw [hτi]
      exact List.prefix_nil.1 ((hlag w₀).trans (by rw [(hT w₀).2 hcon]))
    set ω'' : Tape := Tape.prepend w₀ fun _ => false
    have hw₀ : w₀.length = k := Tape.length_take ω k
    have hq_len : q.length ≤ k := hw₀ ▸ hqw.length_le
    have hqω : ω.take q.length = q := (Tape.prefix_take_iff hq_len).1 hqw
    have hqω'' : ω''.take q.length = q := by
      refine (Tape.prefix_take_iff hq_len).1 ?_
      rw [← hw₀, Tape.take_prepend]; exact hqw
    -- after the first output, `progMachine W` on `τ` is `W` on `c` followed by `ω''`
    have hrun : ∀ m, (progMachine W).run (τ.take (i + m)) =
        W.run ((Tape.prepend c ω'').take (c.length + (k + m))) := by
      intro m
      have hfo : firstOutput W (τ.take (i + m)) = some i := by
        refine firstOutput_eq_some_iff.2 ⟨by simp, ?_, fun j hj => ?_⟩
        · rw [Tape.take_take _ (by omega)]; exact hi
        · rw [Tape.take_take _ (by omega)]; exact hmin j hj
      change progRun W _ = _
      rw [progRun_of_firstOutput hfo, Tape.take_take _ (by omega), hτi, Tape.length_take,
        Nat.add_sub_cancel_left, Tape.take_prepend_add, ← hw₀, Tape.take_prepend_false,
        List.append_assoc]
    rw [← hT.produces_iff hqD hqω'' hqω x, ← hWT ω'' x]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨c.length + (k + (max n i - i)), ?_⟩
      rw [← hrun, Nat.add_sub_cancel' (le_max_right n i)]
      exact hn.trans ((progMachine W).run_take_prefix τ (le_max_left n i))
    · rintro ⟨N, hN⟩
      refine ⟨i + N, ?_⟩
      rw [hrun]
      exact hN.trans (W.run_take_prefix _ (by omega))
  · push Not at hfire
    have hnil : ∀ n, (progMachine W).run (τ.take n) = [] := fun n =>
      progRun_of_firstOutput_none (firstOutput_eq_none_iff.2 fun j hj => by
        rw [Tape.length_take] at hj; rw [Tape.take_take _ hj]; exact hfire j)
    simp only [hnil, List.prefix_nil]
    constructor
    · rintro ⟨_, rfl⟩
      exact ⟨0, List.nil_prefix⟩
    · intro hT'
      obtain ⟨n, hn⟩ := (hWT ω x).2 hT'
      rw [hfire n, List.prefix_nil] at hn
      exact ⟨0, hn⟩

/-! ### The universal program-then-stream machine -/

/-- The universal program-then-stream machine: `progMachine` of `universalMachine α`. -/
def prefixUniversalMachine (α : Type) [Primcodable α] : MonoMachine α :=
  progMachine (universalMachine α)

/-- Its programs: Armstrong's universal prefix-free language `L`. -/
def prefixUniversalPrograms (α : Type) [Primcodable α] : Set (List Bool) :=
  firstOutputs (universalMachine α)

theorem isPrefixFree_prefixUniversalPrograms : IsPrefixFree (prefixUniversalPrograms α) :=
  isPrefixFree_firstOutputs _

theorem isProgramMachine_prefixUniversalMachine :
    IsProgramMachine (prefixUniversalMachine α) (prefixUniversalPrograms α)
      (fun q n => (universalMachine α).run (q ++ List.replicate n false)) :=
  isProgramMachine_progMachine _

/-- **Universality among program-then-stream machines.** `prefixUniversalMachine α` simulates,
on every tape, every program-then-stream machine. -/
theorem prefixUniversalMachine_simulates {T : MonoMachine α} {D : Set (List Bool)}
    {out : List Bool → ℕ → List α} (hT : IsProgramMachine T D out) :
    ∃ c, Simulates (prefixUniversalMachine α) T c := by
  obtain ⟨code, hcode⟩ := UMachine.exists_code T
  exact ⟨_, progMachine_simulates hT (universalMachine_simulates T hcode)
    (UMachine.sim_prefix hcode) (UMachine.urun_header _)⟩

open scoped Classical in
/-- **`P_L` for the universal language.** For nonempty `h`, `M` of the universal
program-then-stream machine is Armstrong's `Σ_{q ∈ L, q → h} 2^{-|q|}` over its prefix-free
program set `L = prefixUniversalPrograms α`. -/
theorem M_prefixUniversalMachine {h : List α} (hh : h ≠ []) :
    M (prefixUniversalMachine α) h = ∑' q : prefixUniversalPrograms α,
      if ∃ n, h <+: (universalMachine α).run (q ++ List.replicate n false) then
        (2⁻¹ : ENNReal) ^ (q : List Bool).length else 0 :=
  M_eq_tsum_of_programMachine isPrefixFree_prefixUniversalPrograms
    isProgramMachine_prefixUniversalMachine hh

/-- The universal `P_L` dominates `P_{L'}` of every program-then-stream machine. -/
theorem prefixUniversalMachine_dominates {T : MonoMachine α} {D : Set (List Bool)}
    {out : List Bool → ℕ → List α} (hT : IsProgramMachine T D out) :
    ∃ C : ENNReal, C ≠ 0 ∧ ∀ h, C * M T h ≤ M (prefixUniversalMachine α) h := by
  obtain ⟨c, hc⟩ := prefixUniversalMachine_simulates hT
  exact ⟨2⁻¹ ^ c.length, by simp, hc.dominates⟩

/-! ### Instances and the negative test -/

/-- The universal program-then-stream machine simulates lane A's `firstBit`. -/
example : ∃ c, Simulates (prefixUniversalMachine Bool) firstBit c :=
  prefixUniversalMachine_simulates isProgramMachine_firstBit

/-- It is not universal in the frozen sense: it cannot simulate the copy machine. -/
theorem prefixUniversalMachine_not_universal : ¬ Universal (prefixUniversalMachine Bool) :=
  isProgramMachine_prefixUniversalMachine.not_universal (by decide : true ≠ false)

/-- Concretely: no prefix makes it simulate the machine that copies its input. -/
example : ¬ ∃ c, Simulates (prefixUniversalMachine Bool)
    (mapMachine fun x => bif x then true else false) c := fun ⟨c, hc⟩ =>
  isProgramMachine_prefixUniversalMachine.not_simulates_mapMachine (by decide : true ≠ false) c hc

end SOA.Solomonoff
