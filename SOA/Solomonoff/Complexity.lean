import SOA.Solomonoff.Universal

/-!
# Description complexity on monotone machines

`Km U h` is the length of a shortest *cylinder program* for `h`: a bit string `q` such that on
every tape beginning with `q` the output of `U` eventually begins with `h` (`Describes U q h`).
For a single letter `x`, `KU U x := Km U [x]`. Cylinder programs for different letters are
incomparable, so the shortest ones form a prefix-free code: `KU` satisfies Kraft's inequality,
and for universal `U` it is bounded above by the prefix complexity `KP V` of every prefix
machine `V`, up to an additive constant (`Universal.KU_le_KP`). The converse bound
(`KP` of an optimal prefix machine `≤ KU U + c`) is proved in `SOA.Solomonoff.Coding`
(`Universal.KP_le_KU_and_KU_le_KP`), via the Kraft–Chaitin theorem.

## Main results

* `Simulates.Km_le`, `Universal.Km_le`: **invariance**. If `U` simulates `T` after `c`, then
  `Km U h ≤ Km T h + |c|`; so a universal `U` is optimal up to an additive constant among all
  monotone machines.
* `Universal.KU_map_le`: **computable maps** cost a constant: for computable `f : α → β` and
  universal `U`, `V`, `KU V (f x) ≤ KU U x + c_f`.
* `twoPowNeg_Km_le_M`: **link to `M`**: `2^{-Km U h} ≤ M U h`, with constant `1`.
* `tsum_twoPowNeg_KU_le_one`: **Kraft**: `Σ' x, 2^{-KU U x} ≤ 1`.
* `Universal.KU_lt_top`: for universal `U` every letter has finite complexity;
  `exists_lt_KU`: over an infinite alphabet the complexity is unbounded.
* `twoPowNeg_add`: `2^{-(a+b)} = 2^{-a} 2^{-b}`, which turns sums of complexities into products
  of weights; with `twoPowNeg_le_one`, `twoPowNeg_eq_zero_iff`, `two_pow_mul_twoPowNeg_add`.
* `PrefixMachine`, `PrefixMachine.KP`: prefix machines in the usual sense (a partial computable
  map on a prefix-free domain) and their complexity; `Universal.KU_le_KP`: for universal `U`,
  `KU U x ≤ KP V x + c_V` for every prefix machine `V`.

References: monotone machines, Zvonkin–Levin (1970).
-/

namespace SOA.Solomonoff

open MeasureTheory
open scoped ENNReal

variable {α β : Type} [Primcodable α] [Primcodable β]

/-! ### Cylinder programs and complexity -/

/-- `q` describes `h` for `U`: on every tape beginning with `q`, the output of `U` eventually
begins with `h`. -/
def Describes (U : MonoMachine α) (q : List Bool) (h : List α) : Prop :=
  ∀ ω : Tape, ω.take q.length = q → ∃ n, h <+: U.run (ω.take n)

/-- Description complexity: the length of a shortest cylinder program for `h` (`⊤` if none). -/
noncomputable def Km (U : MonoMachine α) (h : List α) : ℕ∞ :=
  sInf ((fun q : List Bool => (q.length : ℕ∞)) '' {q | Describes U q h})

/-- Complexity of a single letter. -/
noncomputable def KU (U : MonoMachine α) (x : α) : ℕ∞ := Km U [x]

/-- `2^{-k}` for `k : ℕ∞`, with `2^{-⊤} = 0`. -/
noncomputable def twoPowNeg : ℕ∞ → ℝ≥0∞
  | ⊤ => 0
  | (n : ℕ) => 2⁻¹ ^ n

@[simp] theorem twoPowNeg_top : twoPowNeg ⊤ = 0 := rfl

@[simp] theorem twoPowNeg_coe (n : ℕ) : twoPowNeg n = 2⁻¹ ^ n := rfl

theorem Km_le_of_describes {U : MonoMachine α} {q : List Bool} {h : List α}
    (hq : Describes U q h) : Km U h ≤ q.length :=
  csInf_le' ⟨q, hq, rfl⟩

/-- A shortest cylinder program exists whenever the complexity is finite. -/
theorem exists_describes_of_Km_ne_top {U : MonoMachine α} {h : List α} (hK : Km U h ≠ ⊤) :
    ∃ q, Describes U q h ∧ (q.length : ℕ∞) = Km U h := by
  have hne : ((fun q : List Bool => (q.length : ℕ∞)) '' {q | Describes U q h}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hK (by rw [Km, hempty, sInf_empty])
  obtain ⟨q, hq, hql⟩ := csInf_mem hne
  exact ⟨q, hq, hql⟩

/-! ### Invariance -/

/-- If `q` describes `h` for `T` and `U` simulates `T` after `c`, then `c ++ q` describes `h`
for `U`. -/
theorem Simulates.describes {U T : MonoMachine α} {c q : List Bool} {h : List α}
    (hs : Simulates U T c) (hq : Describes T q h) : Describes U (c ++ q) h := by
  intro ω hω
  have hc : ω.take c.length = c := by
    rw [← Tape.take_take ω (Nat.le_add_right c.length q.length), ← List.length_append, hω]
    simp
  have hshift : (Tape.shift c.length ω).take q.length = q := by
    refine Tape.take_eq_iff.2 ⟨rfl, fun i hi => ?_⟩
    have := (Tape.take_eq_iff.1 hω).2 (c.length + i) (by simp [hi])
    rw [Tape.shift_apply, Nat.add_comm, this, List.getElem_append_right (by omega)]
    simp
  have := (hs (Tape.shift c.length ω) h).2 (hq _ hshift)
  rwa [Tape.prepend_shift_of_take_eq hc] at this

/-- **Invariance.** Simulation after `c` costs at most `|c|` bits of complexity. -/
theorem Simulates.Km_le {U T : MonoMachine α} {c : List Bool} (hs : Simulates U T c)
    (h : List α) : Km U h ≤ Km T h + c.length := by
  by_cases hK : Km T h = ⊤
  · rw [hK, top_add]; exact le_top
  obtain ⟨q, hq, hql⟩ := exists_describes_of_Km_ne_top hK
  calc Km U h ≤ (c ++ q).length := Km_le_of_describes (hs.describes hq)
    _ = Km T h + c.length := by rw [← hql, List.length_append, add_comm]; push_cast; rfl

/-- **Invariance theorem.** A universal machine is optimal up to an additive constant. -/
theorem Universal.Km_le {U : MonoMachine α} (hU : Universal U) (T : MonoMachine α) :
    ∃ c : ℕ, ∀ h, Km U h ≤ Km T h + c := by
  obtain ⟨c, hc⟩ := hU T
  exact ⟨c.length, hc.Km_le⟩

theorem Universal.KU_le {U : MonoMachine α} (hU : Universal U) (T : MonoMachine α) :
    ∃ c : ℕ, ∀ x, KU U x ≤ KU T x + c :=
  let ⟨c, hc⟩ := hU.Km_le T
  ⟨c, fun x => hc [x]⟩

/-! ### The link to `M` and Kraft's inequality -/

/-- `2^{-Km U h} ≤ M U h`: the cylinder of a shortest program lies inside `Produces U h`. -/
theorem twoPowNeg_Km_le_M (U : MonoMachine α) (h : List α) : twoPowNeg (Km U h) ≤ M U h := by
  by_cases hK : Km U h = ⊤
  · rw [hK, twoPowNeg_top]; exact zero_le
  obtain ⟨q, hq, hql⟩ := exists_describes_of_Km_ne_top hK
  rw [← hql, twoPowNeg_coe, ← tapeMeasure_take_eq rfl]
  exact measure_mono fun ω hω => hq ω hω

/-- **Kraft's inequality** for single letters. -/
theorem tsum_twoPowNeg_KU_le_one (U : MonoMachine α) : ∑' x, twoPowNeg (KU U x) ≤ 1 := by
  refine (tsum_le_tsum fun x => twoPowNeg_Km_le_M U [x]).trans ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have := sum_M_append_singleton_le U [] s
  simp only [List.nil_append] at this
  exact this.trans (M_le_one U [])

/-! ### Finiteness and unboundedness -/

/-- The machine that outputs `h` on every input. -/
def MonoMachine.const (h : List α) : MonoMachine α :=
  ⟨fun _ => h, fun _ _ _ => List.prefix_rfl, Computable.const _⟩

theorem Km_const (h : List α) : Km (MonoMachine.const h) h = 0 :=
  le_antisymm (Km_le_of_describes (q := []) fun _ _ => ⟨0, List.prefix_rfl⟩) bot_le

/-- A universal machine gives every finite output finite complexity. -/
theorem Universal.Km_lt_top {U : MonoMachine α} (hU : Universal U) (h : List α) :
    Km U h < ⊤ := by
  obtain ⟨c, hc⟩ := hU.Km_le (MonoMachine.const h)
  refine (hc h).trans_lt ?_
  rw [Km_const, zero_add]
  exact ENat.natCast_lt_top c

theorem Universal.KU_lt_top {U : MonoMachine α} (hU : Universal U) (x : α) : KU U x < ⊤ :=
  hU.Km_lt_top [x]

theorem twoPowNeg_antitone {m n : ℕ∞} (h : m ≤ n) : twoPowNeg n ≤ twoPowNeg m := by
  induction n using ENat.recTopCoe with
  | top => rw [twoPowNeg_top]; exact zero_le
  | coe n =>
    induction m using ENat.recTopCoe with
    | top => exact absurd h (by simp)
    | coe m =>
      rw [twoPowNeg_coe, twoPowNeg_coe]
      exact pow_le_pow_right_of_le_one' (by norm_num) (by exact_mod_cast h)

/-- Over an infinite alphabet the complexity of letters is unbounded (by Kraft). -/
theorem exists_lt_KU [Infinite α] (U : MonoMachine α) (n : ℕ) : ∃ x, (n : ℕ∞) < KU U x := by
  by_contra H
  push Not at H
  have hle : ∑' _ : α, (2⁻¹ : ℝ≥0∞) ^ n ≤ ∑' x, twoPowNeg (KU U x) :=
    tsum_le_tsum fun x => by simpa using twoPowNeg_antitone (H x)
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (pow_ne_zero _ (by norm_num))] at hle
  exact absurd ((top_le_iff.1 hle) ▸ tsum_twoPowNeg_KU_le_one U) (by simp)

/-! ### Computable maps -/

theorem computable_list_map {f : α → β} (hf : Computable f) : Computable (List.map f) := by
  have hstep : Computable₂ fun (l : List α) (s : ℕ × List β) =>
      s.2 ++ (Option.casesOn (l[s.1]?) [] fun a => [f a] : List β) :=
    Computable.list_append.comp (Computable.snd.comp Computable.snd)
      (Computable.option_casesOn (Computable.list_getElem?.comp Computable.fst
        (Computable.fst.comp Computable.snd)) (Computable.const [])
        (Computable.list_cons.comp (hf.comp Computable.snd) (Computable.const [])).to₂)
  refine (Computable.nat_rec Computable.list_length (Computable.const []) hstep).of_eq
    fun l => ?_
  suffices ∀ k, Nat.rec (motive := fun _ => List β) [] (fun k acc =>
      acc ++ (Option.casesOn (l[k]?) [] fun a => [f a] : List β)) k = (l.take k).map f by
    simpa using this l.length
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.take_add_one, List.map_append, ← ih]
    change _ ++ _ = _
    congr 1
    rcases l[k]? with - | a <;> rfl

/-- Post-compose a machine with a computable map on letters. -/
def MonoMachine.map (f : α → β) (hf : Computable f) (U : MonoMachine α) : MonoMachine β where
  run p := (U.run p).map f
  mono p q h := (U.mono p q h).map f
  comp := (computable_list_map hf).comp U.comp

theorem MonoMachine.Km_map_le (U : MonoMachine α) (f : α → β) (hf : Computable f) (h : List α) :
    Km (U.map f hf) (h.map f) ≤ Km U h := by
  by_cases hK : Km U h = ⊤
  · rw [hK]; exact le_top
  obtain ⟨q, hq, hql⟩ := exists_describes_of_Km_ne_top hK
  rw [← hql]
  refine Km_le_of_describes fun ω hω => ?_
  obtain ⟨n, hn⟩ := hq ω hω
  exact ⟨n, hn.map f⟩

/-- **Computable maps cost a constant.** For universal `U` (alphabet `α`) and `V` (alphabet
`β`) and computable `f`, `Km V (h.map f) ≤ Km U h + c_f`. -/
theorem Universal.Km_map_le {U : MonoMachine α} {V : MonoMachine β} (hV : Universal V)
    (f : α → β) (hf : Computable f) : ∃ c : ℕ, ∀ h, Km V (h.map f) ≤ Km U h + c := by
  obtain ⟨c, hc⟩ := hV.Km_le (U.map f hf)
  exact ⟨c, fun h => (hc _).trans (add_le_add_left (U.Km_map_le f hf h) _)⟩

theorem Universal.KU_map_le {U : MonoMachine α} {V : MonoMachine β} (hV : Universal V)
    (f : α → β) (hf : Computable f) : ∃ c : ℕ, ∀ x, KU V (f x) ≤ KU U x + c :=
  let ⟨c, hc⟩ := hV.Km_map_le (U := U) f hf
  ⟨c, fun x => hc [x]⟩

/-! ### Prefix machines -/

open InformationTheory Nat.Partrec Encodable

/-- A prefix machine: a partial computable map on bit strings whose domain is prefix-free. -/
structure PrefixMachine (α : Type) [Primcodable α] where
  /-- The partial map from programs to outputs. -/
  run : List Bool →. α
  /-- No program is a proper prefix of another. -/
  prefixFree : IsPrefixFree {q | (run q).Dom}
  /-- The map is partial computable. -/
  comp : Partrec run

namespace PrefixMachine

variable (V : PrefixMachine α)

/-- Prefix complexity for `V`: the length of a shortest program with output `x`. -/
noncomputable def KP (x : α) : ℕ∞ :=
  sInf ((fun q : List Bool => (q.length : ℕ∞)) '' {q | x ∈ V.run q})

theorem KP_le {q : List Bool} {x : α} (h : x ∈ V.run q) : V.KP x ≤ q.length :=
  csInf_le' ⟨q, h, rfl⟩

theorem exists_eq_KP {x : α} (hK : V.KP x ≠ ⊤) :
    ∃ q, x ∈ V.run q ∧ (q.length : ℕ∞) = V.KP x := by
  have hne : ((fun q : List Bool => (q.length : ℕ∞)) '' {q | x ∈ V.run q}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hK (by rw [KP, hempty, sInf_empty])
  obtain ⟨q, hq, hql⟩ := csInf_mem hne
  exact ⟨q, hq, hql⟩

theorem exists_code : ∃ c : Code, ∀ q, Code.eval c (encode q) = (V.run q).map encode := by
  have hp : Partrec fun n : ℕ => (V.run ((decode (α := List Bool) n).getD [])).map encode :=
    Partrec.map (V.comp.comp (Computable.option_getD Computable.decode (Computable.const [])))
      (Computable.encode.comp Computable.snd).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hp)
  exact ⟨c, fun q => by rw [hc]; dsimp only; rw [encodek, Option.getD_some]⟩

/-- A code computing `V.run` on encoded inputs. -/
noncomputable def code : Code := Classical.choose V.exists_code

theorem eval_code (q : List Bool) : Code.eval V.code (encode q) = (V.run q).map encode :=
  Classical.choose_spec V.exists_code q

/-- Run `V` for `|p|` steps on the prefix `p.take j`. -/
noncomputable def cand (p : List Bool) (j : ℕ) : Option α :=
  (Code.evaln p.length V.code (encode (p.take j))).bind decode

theorem mem_of_cand {p : List Bool} {j : ℕ} {y : α} (h : V.cand p j = some y) :
    y ∈ V.run (p.take j) := by
  rw [cand, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, hy⟩ := h
  have := Code.evaln_sound hv
  rw [eval_code, Part.mem_map_iff] at this
  obtain ⟨y', hy', rfl⟩ := this
  rw [encodek] at hy
  obtain rfl := Option.some_injective _ hy
  exact hy'

/-- At most one prefix of `p` is a program. -/
theorem cand_unique {p : List Bool} {j j' : ℕ} {y y' : α} (hj : j ≤ p.length)
    (hj' : j' ≤ p.length) (h : V.cand p j = some y) (h' : V.cand p j' = some y') : j = j' := by
  have d : ∀ {k z}, V.cand p k = some z → p.take k ∈ {q | (V.run q).Dom} := fun hk =>
    Part.dom_iff_mem.2 ⟨_, V.mem_of_cand hk⟩
  have key : ∀ {k k'}, k ≤ k' → k' ≤ p.length → p.take k ∈ {q | (V.run q).Dom} →
      p.take k' ∈ {q | (V.run q).Dom} → k = k' := by
    intro k k' hkk hk' d1 d2
    have hpre : p.take k <+: p.take k' := by
      rw [show p.take k = (p.take k').take k by rw [List.take_take, min_eq_left hkk]]
      exact List.take_prefix _ _
    have := congrArg List.length (V.prefixFree _ d1 _ d2 hpre)
    simp only [List.length_take] at this
    omega
  rcases le_total j j' with hjj | hjj
  · exact key hjj hj' (d h) (d h')
  · exact (key hjj hj (d h') (d h)).symm

theorem cand_mono {p p' : List Bool} {j : ℕ} {y : α} (hj : j ≤ p.length) (hpp : p <+: p')
    (h : V.cand p j = some y) : V.cand p' j = some y := by
  have htake : p'.take j = p.take j := by
    conv_rhs => rw [List.prefix_iff_eq_take.1 hpp]
    rw [List.take_take, min_eq_left hj]
  rw [cand, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨v, hv, hy⟩ := h
  exact ⟨v, htake ▸ Code.evaln_mono hpp.length_le hv, hy⟩

/-- The last prefix length `≤ |p|` at which `V` halts within `|p|` steps. -/
noncomputable def idx (p : List Bool) : ℕ :=
  Nat.findGreatest (fun j => (V.cand p j).isSome) p.length

/-- The monotone machine of `V`: output `[V q]` once a program `q` has been read and has halted
within the number of bits read. -/
noncomputable def toMonoRun (p : List Bool) : List α := (V.cand p (V.idx p)).toList

theorem toMonoRun_of_cand {p : List Bool} {j : ℕ} {y : α} (hj : j ≤ p.length)
    (h : V.cand p j = some y) : V.toMonoRun p = [y] := by
  have hs : (V.cand p (V.idx p)).isSome := Nat.findGreatest_spec (P := fun j =>
    (V.cand p j).isSome) hj (by simp [h])
  obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 hs
  have hidx : V.idx p = j := V.cand_unique (Nat.findGreatest_le _) hj hy' h
  rw [toMonoRun, hidx, h]
  rfl

theorem toMonoRun_mono (p p' : List Bool) (hpp : p <+: p') :
    V.toMonoRun p <+: V.toMonoRun p' := by
  rcases h : V.cand p (V.idx p) with - | y
  · rw [toMonoRun, h]; exact List.nil_prefix
  · have hj : V.idx p ≤ p.length := Nat.findGreatest_le _
    rw [V.toMonoRun_of_cand hj h,
      V.toMonoRun_of_cand (hj.trans hpp.length_le) (V.cand_mono hj hpp h)]

theorem cand_primrec : Primrec fun a : List Bool × ℕ => V.cand a.1 a.2 :=
  Primrec.option_bind
    (Code.primrec_evaln.comp ((Primrec.pair (Primrec.list_length.comp Primrec.fst)
      (Primrec.const V.code)).pair (Primrec.encode.comp
        (Primrec.list_take.comp Primrec.snd Primrec.fst))))
    (Primrec.decode.comp Primrec.snd).to₂

theorem toMonoRun_primrec : Primrec V.toMonoRun := by
  have hidx : Primrec V.idx :=
    Primrec.nat_findGreatest Primrec.list_length
      (Primrec.primrecPred ((Primrec.option_isSome.comp V.cand_primrec).of_eq fun _ => by simp))
  refine (Primrec.option_casesOn (V.cand_primrec.comp (Primrec.id.pair hidx)) (Primrec.const [])
    (Primrec.list_cons.comp Primrec.snd (Primrec.const [])).to₂).of_eq fun p => ?_
  rw [toMonoRun]
  dsimp only [id]
  rcases V.cand p (V.idx p) <;> rfl

/-- `V` as a monotone machine. -/
noncomputable def toMono : MonoMachine α where
  run := V.toMonoRun
  mono := V.toMonoRun_mono
  comp := V.toMonoRun_primrec.to_comp

/-- A program of `V` for `x` is a cylinder program for `x` on `V.toMono`. -/
theorem describes_toMono {q : List Bool} {x : α} (h : x ∈ V.run q) :
    Describes V.toMono q [x] := by
  intro ω hω
  have hmem : encode x ∈ Code.eval V.code (encode q) := by
    rw [eval_code]; exact Part.mem_map _ h
  obtain ⟨s, hs⟩ := Code.evaln_complete.1 hmem
  refine ⟨max s q.length, ?_⟩
  have hpl : (ω.take (max s q.length)).length = max s q.length := Tape.length_take _ _
  have htake : (ω.take (max s q.length)).take q.length = q := by
    rw [Tape.take_take _ (le_max_right _ _), hω]
  have hc : V.cand (ω.take (max s q.length)) q.length = some x := by
    rw [cand, hpl, htake, Option.bind_eq_some_iff]
    exact ⟨_, Code.evaln_mono (le_max_left _ _) hs, encodek _⟩
  change [x] <+: V.toMonoRun _
  rw [V.toMonoRun_of_cand (by rw [hpl]; exact le_max_right _ _) hc]

theorem KU_toMono_le (x : α) : KU V.toMono x ≤ V.KP x := by
  by_cases hK : V.KP x = ⊤
  · rw [hK]; exact le_top
  obtain ⟨q, hq, hql⟩ := V.exists_eq_KP hK
  rw [← hql]
  exact Km_le_of_describes (V.describes_toMono hq)

/-- The prefix machine with the single program `[]`, which outputs `a`. -/
def pure (a : α) : PrefixMachine α where
  run q := ((if q = [] then some a else none : Option α) : Part α)
  prefixFree := by
    intro x hx y hy _
    simp only [Set.mem_ofPred_eq] at hx hy
    split_ifs at hx hy with h1 h2 <;> simp_all
  comp := Computable.ofOption (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const []))
    (Primrec.const (some a)) (Primrec.const none)).to_comp

theorem KP_pure (a : α) : (pure a).KP a = 0 :=
  le_antisymm ((pure a).KP_le (q := []) (by simp [pure])) bot_le

end PrefixMachine

/-- **Invariance against prefix machines.** For universal `U` and any prefix machine `V`,
`KU U x ≤ KP V x + c_V`. -/
theorem Universal.KU_le_KP {U : MonoMachine α} (hU : Universal U) (V : PrefixMachine α) :
    ∃ c : ℕ, ∀ x, KU U x ≤ V.KP x + c := by
  obtain ⟨c, hc⟩ := hU.KU_le V.toMono
  exact ⟨c, fun x => (hc x).trans (add_le_add_left (V.KU_toMono_le x) _)⟩

/-! ### Instances -/

/-- With the reference machine `universalMachine`, every letter has finite complexity... -/
example (x : α) : KU (universalMachine α) x < ⊤ := (universalMachine_universal α).KU_lt_top x

/-- ...and over `ℕ` the complexity is unbounded. -/
example (n : ℕ) : ∃ x : ℕ, (n : ℕ∞) < KU (universalMachine ℕ) x := exists_lt_KU _ n

/-- Invariance applied to the one-program prefix machine. -/
example (a : α) : ∃ c : ℕ, KU (universalMachine α) a ≤ c := by
  obtain ⟨c, hc⟩ := (universalMachine_universal α).KU_le_KP (PrefixMachine.pure a)
  exact ⟨c, by simpa [PrefixMachine.KP_pure] using hc a⟩

/-! ### Arithmetic of `twoPowNeg` -/

@[simp] theorem twoPowNeg_zero : twoPowNeg 0 = 1 := by
  rw [← Nat.cast_zero, twoPowNeg_coe, pow_zero]

/-- `2^{-(a+b)} = 2^{-a} * 2^{-b}`. -/
theorem twoPowNeg_add (a b : ℕ∞) : twoPowNeg (a + b) = twoPowNeg a * twoPowNeg b := by
  induction a using ENat.recTopCoe with
  | top => simp
  | coe m =>
    induction b using ENat.recTopCoe with
    | top => simp
    | coe n => rw [← Nat.cast_add, twoPowNeg_coe, twoPowNeg_coe, twoPowNeg_coe, pow_add]

theorem twoPowNeg_le_one (k : ℕ∞) : twoPowNeg k ≤ 1 := by
  simpa using twoPowNeg_antitone (zero_le (a := k))

theorem twoPowNeg_ne_top (k : ℕ∞) : twoPowNeg k ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (twoPowNeg_le_one k)

@[simp] theorem twoPowNeg_eq_zero_iff {k : ℕ∞} : twoPowNeg k = 0 ↔ k = ⊤ := by
  induction k using ENat.recTopCoe with
  | top => simp
  | coe n => simp

/-- Multiplying by `2 ^ c` undoes adding `c` to the exponent. -/
theorem two_pow_mul_twoPowNeg_add (k : ℕ∞) (c : ℕ) :
    2 ^ c * twoPowNeg (k + c) = twoPowNeg k := by
  rw [twoPowNeg_add, twoPowNeg_coe, mul_comm, mul_assoc, ← mul_pow,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_pow, mul_one]

end SOA.Solomonoff
