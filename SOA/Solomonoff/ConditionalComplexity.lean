import SOA.Solomonoff.DiscreteSemimeasure

/-!
# Conditional prefix complexity

A *conditional prefix machine* is a partial computable map `run : γ → List Bool →. β` whose
domain is prefix-free for each condition `z : γ`. `W.K z y` is the length of a shortest program
`q` with `W.run z q = y`: the prefix complexity of `y` given `z`.

## Main definitions

* `CondPrefixMachine γ β`, `CondPrefixMachine.K`, `CondPrefixMachine.Optimal`.
* `CondPrefixMachine.universal γ β`: programs `0ⁿ1q` run the `n`-th partial recursive function on
  `(z, q)`, *trimmed* to a prefix-free domain: `q` is accepted at a stage where it has halted and
  no word comparable with `q` has (`CondPrefixMachine.Trim.stage`). Trimming changes nothing when
  the function already has prefix-free domains, and always yields prefix-free domains.
* `CondPrefixMachine.ofRequests`: the Kraft–Chaitin machine of a request stream that depends
  computably on the condition.
* `PrefixMachine.toCond`: a prefix machine, ignoring the condition.

## Main results

* `CondPrefixMachine.universal_optimal`: an optimal conditional prefix machine exists.
* `CondPrefixMachine.K_ofRequests_le`: conditional Kraft–Chaitin. For each condition whose
  requests have total weight at most `1`, every request `(k, y)` gives `K z y ≤ k`. Conditions
  whose requests overflow are harmless: the allocator refuses what does not fit.
* `CondPrefixMachine.Optimal.K_le_KP`: conditioning does not increase complexity, up to a
  constant. `CondPrefixMachine.Optimal.K_lt_top`.
-/

namespace SOA.Solomonoff

open scoped ENNReal
open Encodable Nat.Partrec InformationTheory KraftChaitin Denumerable

/-- A conditional prefix machine: a partial computable map from a condition and a program to an
output, whose domain is prefix-free for each condition. -/
structure CondPrefixMachine (γ β : Type) [Primcodable γ] [Primcodable β] where
  /-- The partial map from a condition and a program to an output. -/
  run : γ → List Bool →. β
  /-- For each condition, no program is a proper prefix of another. -/
  prefixFree : ∀ z, IsPrefixFree {q | (run z q).Dom}
  /-- The map is partial computable. -/
  comp : Partrec₂ run

variable {γ β : Type} [Primcodable γ] [Primcodable β]

namespace CondPrefixMachine

variable (W : CondPrefixMachine γ β)

/-- The prefix machine obtained by fixing the condition. -/
def fix (z : γ) : PrefixMachine β where
  run := W.run z
  prefixFree := W.prefixFree z
  comp := W.comp.comp (Computable.const z) Computable.id

/-- Conditional prefix complexity: the length of a shortest program producing `y` under the
condition `z`. -/
noncomputable def K (z : γ) (y : β) : ℕ∞ := (W.fix z).KP y

variable {W}

theorem K_le {z : γ} {q : List Bool} {y : β} (h : y ∈ W.run z q) : W.K z y ≤ q.length :=
  (W.fix z).KP_le h

theorem exists_eq_K {z : γ} {y : β} (hK : W.K z y ≠ ⊤) :
    ∃ q, y ∈ W.run z q ∧ (q.length : ℕ∞) = W.K z y :=
  (W.fix z).exists_eq_KP hK

variable (W)

/-- A conditional prefix machine is *optimal* when its complexity is, up to an additive constant,
at most that of every conditional prefix machine. -/
def Optimal : Prop := ∀ W' : CondPrefixMachine γ β, ∃ c : ℕ, ∀ z y, W.K z y ≤ W'.K z y + c

/-! ### Trimming a partial recursive function to prefix-free domains -/

namespace Trim

theorem primrec_decide_prefix : Primrec₂ fun (h l : List Bool) => decide (h <+: l) :=
  (Primrec.eq.decide.comp₂ Primrec₂.left
    (Primrec.list_take.comp₂ (Primrec.list_length.comp₂ Primrec₂.left) Primrec₂.right)).of_eq
    fun _ _ => decide_eq_decide.2 List.prefix_iff_eq_take.symm

/-- The word `q'` is comparable with `q`, different from it, and has halted (as input `(z, q')`
of the code `c`) within `s` steps. -/
def clashAt (c : Code) (s : ℕ) (z : γ) (q q' : List Bool) : Bool :=
  !decide (q' = q) && ((decide (q' <+: q) || decide (q <+: q')) &&
    (Code.evaln s c (encode (z, q'))).isSome)

/-- Some word comparable with `q` and different from it has halted (as input `(z, ·)` of the code
`c`) within `s` steps. -/
def clash (c : Code) (s : ℕ) (z : γ) (q : List Bool) : Bool :=
  (List.range s).any fun i => (decode (α := List Bool) i).elim false (clashAt c s z q)

/-- The output of `c` on `(z, q)` after `s` steps, provided no comparable word has halted. -/
def stage (c : Code) (s : ℕ) (z : γ) (q : List Bool) : Option β :=
  bif clash c s z q then none else (Code.evaln s c (encode (z, q))).bind decode

theorem clash_eq_true {c : Code} {s : ℕ} {z : γ} {q q' : List Bool} {v : ℕ}
    (hv : Code.evaln s c (encode (z, q')) = some v) (hne : q' ≠ q)
    (hcmp : q' <+: q ∨ q <+: q') : clash c s z q = true := by
  rw [clash, List.any_eq_true]
  refine ⟨encode q', List.mem_range.2 ?_, ?_⟩
  · refine lt_of_le_of_lt ?_ (Code.evaln_bound hv)
    rw [Encodable.encode_prod_val]
    exact Nat.right_le_pair _ _
  · rw [encodek, Option.elim_some, clashAt, hv]
    simp [hne, hcmp]

theorem stage_eq_some {c : Code} {s : ℕ} {z : γ} {q : List Bool} {y : β} :
    stage (β := β) c s z q = some y ↔
      clash c s z q = false ∧ ∃ v, Code.evaln s c (encode (z, q)) = some v ∧ decode v = some y := by
  rw [stage]
  rcases clash c s z q with - | -
  · simp [Option.bind_eq_some_iff]
  · simp

theorem stage_unique {c : Code} {s s' : ℕ} {z : γ} {q : List Bool} {y y' : β}
    (h : stage c s z q = some y) (h' : stage c s' z q = some y') : y = y' := by
  obtain ⟨-, v, hv, hy⟩ := stage_eq_some.1 h
  obtain ⟨-, v', hv', hy'⟩ := stage_eq_some.1 h'
  obtain rfl := Part.mem_unique (Code.evaln_sound hv) (Code.evaln_sound hv')
  exact Option.some_injective _ (hy.symm.trans hy')

/-- The trimmed function: `q ↦ y` if at some stage `c` has output `y` on `(z, q)` and no word
comparable with `q` has halted. -/
def run (c : Code) (z : γ) (q : List Bool) : Part β := Nat.rfindOpt fun s => stage c s z q

theorem mem_run {c : Code} {z : γ} {q : List Bool} {y : β} :
    y ∈ run c z q ↔ ∃ s, stage c s z q = some y :=
  mem_rfindOpt_of_unique fun h h' => stage_unique h h'

/-- Trimming always yields a prefix-free domain. -/
theorem isPrefixFree_dom_run (c : Code) (z : γ) :
    IsPrefixFree {q | (run (β := β) c z q).Dom} := by
  intro q hq q' hq' hpre
  by_contra hne
  obtain ⟨s, hs⟩ := mem_run.1 (Part.get_mem hq)
  obtain ⟨s', hs'⟩ := mem_run.1 (Part.get_mem hq')
  obtain ⟨hc, v, hv, -⟩ := stage_eq_some.1 hs
  obtain ⟨hc', v', hv', -⟩ := stage_eq_some.1 hs'
  rcases le_total s s' with hss | hss
  · rw [clash_eq_true (Code.evaln_mono hss hv) hne (.inl hpre)] at hc'
    exact Bool.noConfusion hc'
  · rw [clash_eq_true (Code.evaln_mono hss hv') (Ne.symm hne) (.inr hpre)] at hc
    exact Bool.noConfusion hc

/-- Trimming keeps every program of a function that already has prefix-free domains. -/
theorem mem_run_of_code {W : CondPrefixMachine γ β} {c : Code}
    (hc : ∀ a : γ × List Bool, Code.eval c (encode a) = (W.run a.1 a.2).map encode) {z : γ}
    {q : List Bool} {y : β} (h : y ∈ W.run z q) : y ∈ run c z q := by
  have hmem : encode y ∈ Code.eval c (encode (z, q)) := by
    rw [hc]; exact Part.mem_map _ h
  obtain ⟨s, hs⟩ := Code.evaln_complete.1 hmem
  refine mem_run.2 ⟨s, stage_eq_some.2 ⟨?_, _, hs, encodek _⟩⟩
  by_contra hcl
  rw [Bool.not_eq_false, clash, List.any_eq_true] at hcl
  obtain ⟨i, -, hi⟩ := hcl
  revert hi
  rcases decode (α := List Bool) i with - | q'
  · simp
  · intro hi
    simp only [Option.elim_some, clashAt, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq,
      Option.isSome_iff_exists] at hi
    obtain ⟨hne, hcmp, v, hv⟩ := hi
    have hdom : q' ∈ {q | (W.run z q).Dom} := by
      have := Code.evaln_sound hv
      rw [hc, Part.mem_map_iff] at this
      obtain ⟨y', hy', -⟩ := this
      exact Part.dom_iff_mem.2 ⟨y', hy'⟩
    have hdomq : q ∈ {q | (W.run z q).Dom} := Part.dom_iff_mem.2 ⟨y, h⟩
    rcases hcmp with hp | hp
    · exact hne (W.prefixFree z _ hdom _ hdomq hp)
    · exact hne (W.prefixFree z _ hdomq _ hdom hp).symm

theorem primrec_clashAt : Primrec fun d : ((Code × ℕ × γ × List Bool) × ℕ) × List Bool =>
    clashAt d.1.1.1 d.1.1.2.1 d.1.1.2.2.1 d.1.1.2.2.2 d.2 := by
  have hQ : Primrec fun d : ((Code × ℕ × γ × List Bool) × ℕ) × List Bool => d.1.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hZ : Primrec fun d : ((Code × ℕ × γ × List Bool) × ℕ) × List Bool => d.1.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hS : Primrec fun d : ((Code × ℕ × γ × List Bool) × ℕ) × List Bool => d.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hC : Primrec fun d : ((Code × ℕ × γ × List Bool) × ℕ) × List Bool => d.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have h1 : Primrec fun d : ((Code × ℕ × γ × List Bool) × ℕ) × List Bool =>
      !decide (d.2 = d.1.1.2.2.2) :=
    Primrec.not.comp (Primrec.eq.decide.comp Primrec.snd hQ)
  have h2 : Primrec fun d : ((Code × ℕ × γ × List Bool) × ℕ) × List Bool =>
      (decide (d.2 <+: d.1.1.2.2.2) || decide (d.1.1.2.2.2 <+: d.2)) :=
    Primrec.or.comp (primrec_decide_prefix.comp Primrec.snd hQ)
      (primrec_decide_prefix.comp hQ Primrec.snd)
  have hn : Primrec fun d : ((Code × ℕ × γ × List Bool) × ℕ) × List Bool =>
      encode (d.1.1.2.2.1, d.2) := Primrec.encode.comp (hZ.pair Primrec.snd)
  have h3 : Primrec fun d : ((Code × ℕ × γ × List Bool) × ℕ) × List Bool =>
      (Code.evaln d.1.1.2.1 d.1.1.1 (encode (d.1.1.2.2.1, d.2))).isSome :=
    Primrec.option_isSome.comp (Code.primrec_evaln.comp ((hS.pair hC).pair hn))
  exact Primrec.and.comp h1 (Primrec.and.comp h2 h3)

theorem primrec_clash : Primrec fun a : Code × ℕ × γ × List Bool =>
    clash a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  have hp : Primrec fun b : (Code × ℕ × γ × List Bool) × ℕ =>
      (decode (α := List Bool) b.2).elim false (clashAt b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2) := by
    refine (Primrec.option_casesOn
      (o := fun b : (Code × ℕ × γ × List Bool) × ℕ => decode (α := List Bool) b.2)
      (Primrec.decode.comp Primrec.snd) (Primrec.const false)
      primrec_clashAt.to₂).of_eq fun b => ?_
    rcases decode (α := List Bool) b.2 with - | q' <;> rfl
  exact Primrec.list_any (f := fun a : Code × ℕ × γ × List Bool => List.range a.2.1)
    (p := fun a i => (decode (α := List Bool) i).elim false (clashAt a.1 a.2.1 a.2.2.1 a.2.2.2))
    (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) hp.to₂

theorem primrec_stage : Primrec fun a : Code × ℕ × γ × List Bool =>
    stage (β := β) a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  have hn : Primrec fun a : Code × ℕ × γ × List Bool => encode (a.2.2.1, a.2.2.2) :=
    Primrec.encode.comp (Primrec.snd.comp Primrec.snd)
  have hev : Primrec fun a : Code × ℕ × γ × List Bool =>
      Code.evaln a.2.1 a.1 (encode (a.2.2.1, a.2.2.2)) :=
    Code.primrec_evaln.comp (((Primrec.fst.comp Primrec.snd).pair Primrec.fst).pair hn)
  exact Primrec.cond primrec_clash (Primrec.const none)
    (Primrec.option_bind hev (Primrec.decode.comp Primrec.snd).to₂)

end Trim

/-! ### A universal conditional prefix machine -/

/-- Stage `s` of the universal machine on the program `p = 0ⁿ1q`: the trimmed `n`-th partial
recursive function on `(z, q)`. -/
def univStage (zp : γ × List Bool) (s : ℕ) : Option β :=
  bif decide (zp.2.findIdx id < zp.2.length) then
    Trim.stage (ofNat Code (zp.2.findIdx id)) s zp.1 (zp.2.drop (zp.2.findIdx id + 1))
  else none

theorem computable₂_univStage : Computable₂ (univStage (γ := γ) (β := β)) := by
  have hidx : Primrec fun a : (γ × List Bool) × ℕ => a.1.2.findIdx id :=
    Primrec.list_findIdx (Primrec.snd.comp Primrec.fst) Primrec.snd.to₂
  have h : Primrec fun a : (γ × List Bool) × ℕ => univStage (β := β) a.1 a.2 :=
    Primrec.cond
      (Primrec.nat_lt.decide.comp hidx (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
      (Trim.primrec_stage.comp (Primrec.pair ((Primrec.ofNat Code).comp hidx)
        (Primrec.pair Primrec.snd (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.list_drop.comp (Primrec.succ.comp hidx) (Primrec.snd.comp Primrec.fst))))))
      (Primrec.const none)
  exact h.to_comp

/-- The run of the universal conditional machine. -/
def univRun (z : γ) (p : List Bool) : Part β := Nat.rfindOpt (univStage (z, p))

theorem mem_univRun {z : γ} {p : List Bool} {y : β} :
    y ∈ univRun z p ↔ p.findIdx id < p.length ∧
      y ∈ Trim.run (ofNat Code (p.findIdx id)) z (p.drop (p.findIdx id + 1)) := by
  by_cases h : p.findIdx id < p.length
  · have hfun : univStage (β := β) (z, p) = fun s =>
        Trim.stage (ofNat Code (p.findIdx id)) s z (p.drop (p.findIdx id + 1)) := by
      funext s
      simp [univStage, h]
    rw [univRun, hfun]
    exact ⟨fun hy => ⟨h, hy⟩, fun hy => hy.2⟩
  · simp only [h, false_and, iff_false]
    intro hy
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hy
    simp [univStage, h] at hs

theorem findIdx_replicate_false_append (n : ℕ) (q : List Bool) :
    (List.replicate n false ++ true :: q).findIdx id = n := by
  induction n with
  | zero => simp [List.findIdx_cons]
  | succ n ih => simp [List.replicate_succ, List.findIdx_cons, ih]

theorem isPrefixFree_dom_univRun (z : γ) : IsPrefixFree {p | (univRun (β := β) z p).Dom} := by
  intro p hp p' hp' hpre
  obtain ⟨hlt, hy⟩ := mem_univRun.1 (Part.get_mem hp)
  obtain ⟨-, hy'⟩ := mem_univRun.1 (Part.get_mem hp')
  obtain ⟨t, rfl⟩ := hpre
  rw [List.findIdx_append, ite_eq_left hlt, List.drop_append_of_le_length hlt] at hy'
  have := Trim.isPrefixFree_dom_run _ z _ (Part.dom_iff_mem.2 ⟨_, hy⟩) _
    (Part.dom_iff_mem.2 ⟨_, hy'⟩) (List.prefix_append _ _)
  have ht : t = [] := List.self_eq_append_right.1 this
  rw [ht, List.append_nil]

/-- The universal conditional prefix machine: the program `0ⁿ1q` runs the `n`-th partial recursive
function on `(z, q)`, trimmed to a prefix-free domain. -/
def universal (γ β : Type) [Primcodable γ] [Primcodable β] : CondPrefixMachine γ β where
  run := univRun
  prefixFree := isPrefixFree_dom_univRun
  comp := Partrec.rfindOpt computable₂_univStage

/-- **An optimal conditional prefix machine exists.** -/
theorem universal_optimal (γ β : Type) [Primcodable γ] [Primcodable β] :
    (universal γ β).Optimal := by
  intro W'
  obtain ⟨c, hc⟩ := Partrec.exists_code_eval W'.comp
  refine ⟨encode c + 1, fun z y => ?_⟩
  by_cases hK : W'.K z y = ⊤
  · rw [hK, top_add]; exact le_top
  obtain ⟨q, hq, hql⟩ := exists_eq_K hK
  have hmem : y ∈ (universal γ β).run z (List.replicate (encode c) false ++ true :: q) := by
    refine mem_univRun.2 ⟨by simp [findIdx_replicate_false_append], ?_⟩
    have hdrop : (List.replicate (encode c) false ++ true :: q).drop (encode c + 1) = q := by
      rw [show List.replicate (encode c) false ++ true :: q =
        (List.replicate (encode c) false ++ [true]) ++ q by simp]
      exact List.drop_left' (by simp)
    rw [findIdx_replicate_false_append, ofNat_encode, hdrop]
    exact Trim.mem_run_of_code hc hq
  refine (K_le hmem).trans (le_of_eq ?_)
  rw [← hql]
  simp only [List.length_append, List.length_replicate, List.length_cons]
  push_cast
  ring

theorem exists_optimal (γ β : Type) [Primcodable γ] [Primcodable β] :
    ∃ W : CondPrefixMachine γ β, W.Optimal :=
  ⟨_, universal_optimal γ β⟩

/-! ### Conditional Kraft–Chaitin -/

theorem computable₂_free {R : γ → ℕ → Option ℕ} (hR : Computable₂ R) :
    Computable₂ fun z n => free (R z) n := by
  have hh : Computable₂ fun (a : γ × ℕ) (p : ℕ × List (List Bool)) =>
      (step p.2 (R a.1 p.1)).2 :=
    Computable.snd.comp (primrec_step.to_comp.comp (Computable.snd.comp Computable.snd)
      (hR.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec Computable.snd (Computable.const [[]]) hh).of_eq fun a => ?_
  rcases a with ⟨z, n⟩
  induction n with
  | zero => rfl
  | succ n ih => simp only [free] at ih ⊢; rw [← ih]

/-- The Kraft–Chaitin allocation is computable uniformly in a parameter of the request stream. -/
theorem computable₂_code {R : γ → ℕ → Option ℕ} (hR : Computable₂ R) :
    Computable₂ fun z n => code (R z) n :=
  Computable.fst.comp (primrec_step.to_comp.comp (computable₂_free hR) hR)

/-- The conditional prefix machine of a request stream depending computably on the condition:
under the condition `z` it is the Kraft–Chaitin machine of the requests `r z`. -/
def ofRequests (r : γ → ℕ → Option (ℕ × β)) (hr : Computable₂ r) : CondPrefixMachine γ β where
  run z := requestRun (r z)
  prefixFree z := isPrefixFree_dom_requestRun (r z)
  comp := by
    have hcode : Computable₂ fun z n => code (lengths (r z)) n :=
      computable₂_code (Computable.option_map hr (Computable.fst.comp Computable.snd).to₂)
    have hf : Computable₂ fun (a : γ × List Bool) (n : ℕ) =>
        if code (lengths (r a.1)) n = some a.2 then (r a.1 n).map Prod.snd else none := by
      refine (Computable.cond
        (c := fun a : (γ × List Bool) × ℕ => decide (code (lengths (r a.1.1)) a.2 = some a.1.2))
        (Primrec.eq.decide.to_comp.comp
          (hcode.comp (Computable.fst.comp Computable.fst) Computable.snd)
          (Computable.option_some.comp (Computable.snd.comp Computable.fst)))
        (Computable.option_map
          (hr.comp (Computable.fst.comp Computable.fst) Computable.snd)
          (Computable.snd.comp Computable.snd).to₂)
        (Computable.const none)).of_eq fun a => ?_
      simp only [Bool.cond_decide]
    exact Partrec.rfindOpt hf

/-- **Conditional Kraft–Chaitin.** Under a condition `z` whose requests have total weight at most
`1`, every request `(k, y)` is honoured: `K z y ≤ k`. -/
theorem K_ofRequests_le {r : γ → ℕ → Option (ℕ × β)} (hr : Computable₂ r) {z : γ}
    (hsum : ∑' i, reqWeight (lengths (r z) i) ≤ 1) {n k : ℕ} {y : β} (h : r z n = some (k, y)) :
    (ofRequests r hr).K z y ≤ k :=
  PrefixMachine.KP_ofRequests_le (r := r z) (hr.comp (Computable.const z) Computable.id) hsum h

end CondPrefixMachine

/-! ### Conditioning does not hurt -/

/-- A prefix machine as a conditional prefix machine that ignores its condition. -/
def PrefixMachine.toCond (V : PrefixMachine β) (γ : Type) [Primcodable γ] :
    CondPrefixMachine γ β where
  run _ := V.run
  prefixFree _ := V.prefixFree
  comp := V.comp.comp Computable.snd

namespace CondPrefixMachine.Optimal

variable {W : CondPrefixMachine γ β}

/-- **Conditioning does not increase complexity**, up to an additive constant. -/
theorem K_le_KP (hW : W.Optimal) (V : PrefixMachine β) : ∃ c : ℕ, ∀ z y, W.K z y ≤ V.KP y + c :=
  hW (V.toCond γ)

/-- An optimal conditional machine has a program for every output under every condition. -/
theorem K_lt_top (hW : W.Optimal) (z : γ) (y : β) : W.K z y < ⊤ := by
  obtain ⟨c, hc⟩ := hW.K_le_KP (PrefixMachine.pure y)
  refine (hc z y).trans_lt ?_
  rw [PrefixMachine.KP_pure, zero_add]
  exact ENat.natCast_lt_top c

end CondPrefixMachine.Optimal

/-! ### Conditions matter -/

/-- **`K(z | z) = O(1)`**: given `z`, an optimal conditional machine needs boundedly many bits to
output `z`. -/
theorem CondPrefixMachine.Optimal.K_self_le {W : CondPrefixMachine γ γ} (hW : W.Optimal) :
    ∃ c : ℕ, ∀ z, W.K z z ≤ c := by
  have hr : Computable₂ fun (z : γ) (n : ℕ) => if n = 0 then some (0, z) else none :=
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      (Primrec.option_some.comp ((Primrec.const 0).pair Primrec.fst))
      (Primrec.const none)).to_comp
  obtain ⟨c, hc⟩ := hW (.ofRequests _ hr)
  refine ⟨c, fun z => (hc z z).trans ?_⟩
  have := CondPrefixMachine.K_ofRequests_le hr (z := z) (n := 0) (k := 0) (y := z) (by
    rw [tsum_eq_single 0 fun n hn => by simp [lengths, hn]]
    simp [lengths]) (by simp)
  exact add_le_add_left this _ |>.trans (by simp)

/-- Unconditional prefix complexity is unbounded on an infinite alphabet (by Kraft), in contrast
with `CondPrefixMachine.Optimal.K_self_le`. -/
theorem PrefixMachine.exists_lt_KP [Infinite β] (V : PrefixMachine β) (n : ℕ) :
    ∃ y, (n : ℕ∞) < V.KP y :=
  let ⟨y, hy⟩ := exists_lt_KU V.toMono n
  ⟨y, hy.trans_le (V.KU_toMono_le y)⟩

/-- The two statements side by side, for optimal machines on `ℕ`: `K(z | z)` is bounded and
`K(z)` is not, so the condition is really used. -/
example {W : CondPrefixMachine ℕ ℕ} (hW : W.Optimal) (V : PrefixMachine ℕ) :
    ∃ c : ℕ, (∀ z, W.K z z ≤ c) ∧ ∃ z, (c : ℕ∞) < V.KP z :=
  let ⟨c, hc⟩ := hW.K_self_le
  ⟨c, hc, V.exists_lt_KP c⟩

end SOA.Solomonoff

#print axioms SOA.Solomonoff.CondPrefixMachine.universal_optimal
#print axioms SOA.Solomonoff.CondPrefixMachine.K_ofRequests_le
