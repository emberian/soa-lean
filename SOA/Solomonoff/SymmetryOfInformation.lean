import SOA.Solomonoff.ConditionalComplexity

/-!
# Symmetry of information

For optimal prefix machines `P` (for pairs), `V` (for the first component) and an optimal
conditional prefix machine `W` (conditions: a first component together with a number),

  `K(x, y) = K(x) + K(y | x, K(x)) + O(1)`

(`symmetry_of_information`; Levin, Gács, Chaitin). The condition is `x` *together with its
complexity*; this is the form in which the identity holds with an additive constant.

## The easy direction

Concatenate a program `p` for `x` with a program for `y` given `(x, p)`
(`PrefixMachine.pairWith`): `K(x, y) ≤ |p| + K(y | x, p) + c` for every program `p` of `x`
(`PrefixMachine.Optimal.KP_pair_le`), in particular for a shortest one. Conditioning on
`(x, |p|)` instead is the special case `PrefixMachine.Optimal.KP_pair_le_length`.

## The hard direction

By the coding theorem in sum form (`PrefixMachine.Optimal.tsum_programs_le`), the programs `r`
of `P` whose output has first component `x` have total weight at most `2 ^ c * 2^{-K(x)}`. Under
the condition `(x, k)`, request a program of length `|r| + c - k` for `y` whenever `P` is seen
to halt on `r` with output `(x, y)` (`SymmetryOfInformation.requests`). For `k = K(x)` the
requests weigh at most `1`, so conditional Kraft–Chaitin (`CondPrefixMachine.K_ofRequests_le`)
honours all of them: `K(x) + K(y | x, K(x)) ≤ K(x, y) + c`
(`PrefixMachine.Optimal.exists_condPrefixMachine`). For other `k` the requests may overflow,
which the allocator tolerates.

## Main results

* `PrefixMachine.Optimal.KP_pair_le`, `PrefixMachine.Optimal.KP_pair_le_length`: easy direction.
* `PrefixMachine.Optimal.exists_condPrefixMachine`: hard direction.
* `symmetry_of_information`: both, for optimal machines.
-/

namespace SOA.Solomonoff

open scoped ENNReal
open Encodable InformationTheory KraftChaitin

variable {α β γ γ' : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable γ']

/-! ### Maps of machines -/

/-- Post-compose a prefix machine with a computable map. -/
def PrefixMachine.map (V : PrefixMachine α) (f : α → β) (hf : Computable f) : PrefixMachine β where
  run q := (V.run q).map f
  prefixFree := V.prefixFree
  comp := V.comp.map (hf.comp Computable.snd).to₂

/-- Pre-compose a conditional prefix machine with a computable map of conditions. -/
def CondPrefixMachine.comap (W : CondPrefixMachine γ β) (g : γ' → γ) (hg : Computable g) :
    CondPrefixMachine γ' β where
  run z := W.run (g z)
  prefixFree z := W.prefixFree (g z)
  comp := W.comp.comp (hg.comp Computable.fst) Computable.snd

@[simp] theorem CondPrefixMachine.K_comap (W : CondPrefixMachine γ β) (g : γ' → γ)
    (hg : Computable g) (z : γ') (y : β) : (W.comap g hg).K z y = W.K (g z) y := rfl

/-! ### The pairing machine -/

namespace PrefixMachine

variable (V : PrefixMachine α) (W : CondPrefixMachine (α × List Bool) β)

/-- `r` splits as a `V`-program `p` for `x` followed by a `W`-program for `y` given `(x, p)`. -/
def Splits (r : List Bool) (x : α) (y : β) : Prop :=
  ∃ j ≤ r.length, x ∈ V.run (r.take j) ∧ y ∈ W.run (x, r.take j) (r.drop j)

variable {V W}

theorem Splits.unique {r : List Bool} {x x' : α} {y y' : β} (h : Splits V W r x y)
    (h' : Splits V W r x' y') : (x, y) = (x', y') := by
  obtain ⟨j, hj, hx, hy⟩ := h
  obtain ⟨j', hj', hx', hy'⟩ := h'
  have hd : r.take j ∈ {q | (V.run q).Dom} := Part.dom_iff_mem.2 ⟨x, hx⟩
  have hd' : r.take j' ∈ {q | (V.run q).Dom} := Part.dom_iff_mem.2 ⟨x', hx'⟩
  have htake : r.take j = r.take j' := by
    rcases List.prefix_or_prefix_of_prefix (List.take_prefix j r) (List.take_prefix j' r) with
      hp | hp
    · exact V.prefixFree _ hd _ hd' hp
    · exact (V.prefixFree _ hd' _ hd hp).symm
  have hjj : j = j' := by
    have := congrArg List.length htake
    simp only [List.length_take] at this
    omega
  subst hjj
  obtain rfl := Part.mem_unique hx hx'
  obtain rfl := Part.mem_unique hy hy'
  rfl

variable (V W)

/-- The last prefix length of `r` at which `V` has halted within `s` steps. -/
noncomputable def pairIdx (r : List Bool) (s : ℕ) : ℕ :=
  Nat.findGreatest (fun j => (stageEval V.comp s (r.take j)).isSome) r.length

/-- Stage `s` of the pairing machine. -/
noncomputable def pairStage (r : List Bool) (s : ℕ) : Option (α × β) :=
  (stageEval V.comp s (r.take (V.pairIdx r s))).bind fun x =>
    (stageEval W.comp s ((x, r.take (V.pairIdx r s)), r.drop (V.pairIdx r s))).map fun y => (x, y)

variable {V W}

theorem pairStage_sound {r : List Bool} {s : ℕ} {x : α} {y : β}
    (h : pairStage V W r s = some (x, y)) : Splits V W r x y := by
  rw [pairStage, Option.bind_eq_some_iff] at h
  obtain ⟨x', hx', h⟩ := h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨y', hy', hxy⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
  exact ⟨V.pairIdx r s, Nat.findGreatest_le _, stageEval_sound hx',
    stageEval_sound (hf := W.comp) hy'⟩

theorem pairStage_complete {r : List Bool} {x : α} {y : β} (h : Splits V W r x y) :
    ∃ s, pairStage V W r s = some (x, y) := by
  obtain ⟨j, hj, hx, hy⟩ := h
  obtain ⟨s₁, hs₁⟩ := stageEval_complete (hf := V.comp) hx
  obtain ⟨s₂, hs₂⟩ := stageEval_complete (hf := W.comp) (a := ((x, r.take j), r.drop j)) hy
  refine ⟨max s₁ s₂, ?_⟩
  have hV := stageEval_mono (le_max_left s₁ s₂) hs₁
  have hW := stageEval_mono (le_max_right s₁ s₂) hs₂
  have hidx : V.pairIdx r (max s₁ s₂) = j := by
    have hspec : (stageEval V.comp (max s₁ s₂) (r.take (V.pairIdx r (max s₁ s₂)))).isSome :=
      Nat.findGreatest_spec (P := fun j => (stageEval V.comp (max s₁ s₂) (r.take j)).isSome) hj
        (by simp [hV])
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 hspec
    have hle : V.pairIdx r (max s₁ s₂) ≤ r.length := Nat.findGreatest_le _
    have hd : r.take j ∈ {q | (V.run q).Dom} := Part.dom_iff_mem.2 ⟨x, hx⟩
    have hd' : r.take (V.pairIdx r (max s₁ s₂)) ∈ {q | (V.run q).Dom} :=
      Part.dom_iff_mem.2 ⟨x', stageEval_sound hx'⟩
    have htake : r.take (V.pairIdx r (max s₁ s₂)) = r.take j := by
      rcases List.prefix_or_prefix_of_prefix (List.take_prefix (V.pairIdx r (max s₁ s₂)) r)
        (List.take_prefix j r) with hp | hp
      · exact V.prefixFree _ hd' _ hd hp
      · exact (V.prefixFree _ hd _ hd' hp).symm
    have := congrArg List.length htake
    simp only [List.length_take] at this
    omega
  rw [pairStage, hidx, hV, Option.bind_some, hW, Option.map_some]

variable (V W)

theorem primrec_pairStage : Primrec₂ (pairStage V W) := by
  have hsome : Primrec fun b : (List Bool × ℕ) × ℕ =>
      (stageEval V.comp b.1.2 (b.1.1.take b.2)).isSome :=
    Primrec.option_isSome.comp ((primrec_stageEval V.comp).comp (Primrec.snd.comp Primrec.fst)
      (Primrec.list_take.comp Primrec.snd (Primrec.fst.comp Primrec.fst)))
  have hidx : Primrec fun a : List Bool × ℕ => V.pairIdx a.1 a.2 :=
    Primrec.nat_findGreatest (Primrec.list_length.comp Primrec.fst)
      (Primrec.primrecPred (hsome.of_eq fun _ => by simp))
  have hx : Primrec fun a : List Bool × ℕ =>
      stageEval V.comp a.2 (a.1.take (V.pairIdx a.1 a.2)) :=
    (primrec_stageEval V.comp).comp Primrec.snd (Primrec.list_take.comp hidx Primrec.fst)
  have hidx' : Primrec fun b : (List Bool × ℕ) × α => V.pairIdx b.1.1 b.1.2 :=
    hidx.comp Primrec.fst
  have hr : Primrec fun b : (List Bool × ℕ) × α => b.1.1 := Primrec.fst.comp Primrec.fst
  have hy : Primrec fun b : (List Bool × ℕ) × α =>
      stageEval W.comp b.1.2 ((b.2, b.1.1.take (V.pairIdx b.1.1 b.1.2)),
        b.1.1.drop (V.pairIdx b.1.1 b.1.2)) :=
    (primrec_stageEval W.comp).comp (Primrec.snd.comp Primrec.fst)
      (Primrec.pair (Primrec.pair Primrec.snd (Primrec.list_take.comp hidx' hr))
        (Primrec.list_drop.comp hidx' hr))
  have hmap : Primrec fun b : (List Bool × ℕ) × α =>
      (stageEval W.comp b.1.2 ((b.2, b.1.1.take (V.pairIdx b.1.1 b.1.2)),
        b.1.1.drop (V.pairIdx b.1.1 b.1.2))).map fun y => (b.2, y) :=
    Primrec.option_map hy (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  exact Primrec.option_bind hx hmap.to₂

/-- The pairing machine: on `p ++ q` with `V p = x` and `W (x, p) q = y`, output `(x, y)`. -/
noncomputable def pairWith : PrefixMachine (α × β) where
  run r := Nat.rfindOpt (pairStage V W r)
  prefixFree := by
    have hmem : ∀ {r : List Bool} {xy : α × β}, xy ∈ Nat.rfindOpt (pairStage V W r) →
        Splits V W r xy.1 xy.2 := fun h =>
      let ⟨_, hs⟩ := Nat.rfindOpt_spec h
      pairStage_sound hs
    intro r hr r' hr' hpre
    have h1 := hmem (Part.get_mem hr)
    have h2 := hmem (Part.get_mem hr')
    generalize (Nat.rfindOpt (pairStage V W r)).get hr = xy at h1
    generalize (Nat.rfindOpt (pairStage V W r')).get hr' = xy' at h2
    obtain ⟨x, y⟩ := xy
    obtain ⟨x', y'⟩ := xy'
    obtain ⟨j, hj, hx, hy⟩ := h1
    obtain ⟨j', hj', hx', hy'⟩ := h2
    obtain ⟨t, rfl⟩ := hpre
    have hd : r.take j ∈ {q | (V.run q).Dom} := Part.dom_iff_mem.2 ⟨_, hx⟩
    have hd' : (r ++ t).take j' ∈ {q | (V.run q).Dom} := Part.dom_iff_mem.2 ⟨_, hx'⟩
    have htake : r.take j = (r ++ t).take j' := by
      rcases List.prefix_or_prefix_of_prefix
        ((List.take_prefix j r).trans (List.prefix_append r t))
        (List.take_prefix j' (r ++ t)) with hp | hp
      · exact V.prefixFree _ hd _ hd' hp
      · exact (V.prefixFree _ hd' _ hd hp).symm
    have hjj : j' = j := by
      have := congrArg List.length htake
      simp only [List.length_take, List.length_append] at this hj'
      omega
    subst hjj
    rw [← htake] at hx' hy'
    obtain rfl := Part.mem_unique hx hx'
    rw [List.drop_append_of_le_length hj] at hy'
    have := W.prefixFree _ _ (Part.dom_iff_mem.2 ⟨_, hy⟩) _ (Part.dom_iff_mem.2 ⟨_, hy'⟩)
      (List.prefix_append _ _)
    rw [List.self_eq_append_right.1 this, List.append_nil]
  comp := Partrec.rfindOpt (primrec_pairStage V W).to_comp

theorem mem_run_pairWith {r : List Bool} {x : α} {y : β} :
    (x, y) ∈ (V.pairWith W).run r ↔ Splits V W r x y := by
  refine (mem_rfindOpt_of_unique fun {m n a b} h h' => ?_).trans
    ⟨fun ⟨_, hs⟩ => pairStage_sound hs, pairStage_complete⟩
  exact (pairStage_sound (x := a.1) (y := a.2) h).unique (pairStage_sound (x := b.1) (y := b.2) h')

/-- A program for `x` followed by a program for `y` given `x` and that program is a program for
the pair. -/
theorem KP_pairWith_le {p q : List Bool} {x : α} {y : β} (hx : x ∈ V.run p)
    (hy : y ∈ W.run (x, p) q) : (V.pairWith W).KP (x, y) ≤ (p.length + q.length : ℕ) := by
  have hs : Splits V W (p ++ q) x y :=
    ⟨p.length, by simp, by simpa using hx, by simpa using hy⟩
  simpa using KP_le _ ((mem_run_pairWith V W).2 hs)

end PrefixMachine

/-! ### The easy direction -/

/-- **Symmetry of information, easy direction.** For an optimal prefix machine `P` on pairs:
`K(x, y) ≤ |p| + K(y | x, p) + c` for every `V`-program `p` of `x`. -/
theorem PrefixMachine.Optimal.KP_pair_le {P : PrefixMachine (α × β)} (hP : P.Optimal)
    (V : PrefixMachine α) (W : CondPrefixMachine (α × List Bool) β) :
    ∃ c : ℕ, ∀ (x : α) (y : β) (p : List Bool), x ∈ V.run p →
      P.KP (x, y) ≤ p.length + W.K (x, p) y + c := by
  obtain ⟨c, hc⟩ := hP (V.pairWith W)
  refine ⟨c, fun x y p hx => ?_⟩
  by_cases hK : W.K (x, p) y = ⊤
  · rw [hK, add_top, top_add]; exact le_top
  obtain ⟨q, hq, hql⟩ := CondPrefixMachine.exists_eq_K hK
  refine (hc (x, y)).trans (add_le_add_left ?_ _)
  rw [← hql]
  exact_mod_cast PrefixMachine.KP_pairWith_le V W hx hq

/-- **Symmetry of information, easy direction**, conditioning on `x` and the length of its
program: `K(x, y) ≤ K(x) + K(y | x, K(x)) + c`. -/
theorem PrefixMachine.Optimal.KP_pair_le_length {P : PrefixMachine (α × β)} (hP : P.Optimal)
    (V : PrefixMachine α) (W : CondPrefixMachine (α × ℕ) β) :
    ∃ c : ℕ, ∀ (x : α) (y : β) (k : ℕ), V.KP x = k → P.KP (x, y) ≤ k + W.K (x, k) y + c := by
  have hg : Computable fun a : α × List Bool => (a.1, a.2.length) :=
    Computable.fst.pair (Computable.list_length.comp Computable.snd)
  obtain ⟨c, hc⟩ := hP.KP_pair_le V (W.comap _ hg)
  refine ⟨c, fun x y k hk => ?_⟩
  obtain ⟨p, hp, hpl⟩ := V.exists_eq_KP (by rw [hk]; exact ENat.natCast_ne_top k)
  have hlen : p.length = k := by exact_mod_cast hpl.trans hk
  have := hc x y p hp
  rwa [CondPrefixMachine.K_comap, hlen] at this

/-! ### The hard direction -/

namespace SymmetryOfInformation

variable (P : PrefixMachine (α × β)) (c : ℕ)

/-- `s` is the first stage at which `P` is seen to halt on `r`. -/
noncomputable def firstHalt (s : ℕ) (r : List Bool) : Bool :=
  (stageEval P.comp s r).isSome && (s == 0 || !(stageEval P.comp (s - 1) r).isSome)

/-- The request made at stage `⟨r, s⟩` under the condition `(x, k)`, given that `P` outputs `xy`
on `r`. -/
noncomputable def requestAt (xk : α × ℕ) (s : ℕ) (r : List Bool) (xy : α × β) : Option (ℕ × β) :=
  bif firstHalt P s r && (decide (encode xy.1 = encode xk.1) && decide (xk.2 ≤ r.length + c)) then
    some (r.length + c - xk.2, xy.2)
  else none

/-- The requests under the condition `(x, k)`: a program of length `|r| + c - k` for `y`, for
each program `r` of `P` with output `(x, y)`, issued at the stage where `r` first halts. -/
noncomputable def requests (xk : α × ℕ) (n : ℕ) : Option (ℕ × β) :=
  (decode₂ (List Bool) n.unpair.1).bind fun r =>
    (stageEval P.comp n.unpair.2 r).bind (requestAt P c xk n.unpair.2 r)

theorem computable₂_requests : Computable₂ (requests P c) := by
  have hfirst : Primrec fun d : (((α × ℕ) × ℕ) × List Bool) × α × β =>
      firstHalt P d.1.1.2.unpair.2 d.1.2 := by
    have hS : Primrec fun d : (((α × ℕ) × ℕ) × List Bool) × α × β => d.1.1.2.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    have hR : Primrec fun d : (((α × ℕ) × ℕ) × List Bool) × α × β => d.1.2 :=
      Primrec.snd.comp Primrec.fst
    have h1 : Primrec fun d : (((α × ℕ) × ℕ) × List Bool) × α × β =>
        (stageEval P.comp d.1.1.2.unpair.2 d.1.2).isSome :=
      Primrec.option_isSome.comp ((primrec_stageEval P.comp).comp hS hR)
    have h2 : Primrec fun d : (((α × ℕ) × ℕ) × List Bool) × α × β =>
        (d.1.1.2.unpair.2 == 0) := Primrec.beq.comp hS (Primrec.const 0)
    have h3 : Primrec fun d : (((α × ℕ) × ℕ) × List Bool) × α × β =>
        !(stageEval P.comp (d.1.1.2.unpair.2 - 1) d.1.2).isSome :=
      Primrec.not.comp (Primrec.option_isSome.comp ((primrec_stageEval P.comp).comp
        (Primrec.nat_sub.comp hS (Primrec.const 1)) hR))
    exact Primrec.and.comp h1 (Primrec.or.comp h2 h3)
  have hK : Primrec fun d : (((α × ℕ) × ℕ) × List Bool) × α × β => d.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hL : Primrec fun d : (((α × ℕ) × ℕ) × List Bool) × α × β => d.1.2.length + c :=
    Primrec.nat_add.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.const c)
  have heq : Primrec fun d : (((α × ℕ) × ℕ) × List Bool) × α × β =>
      decide (encode d.2.1 = encode d.1.1.1.1) :=
    Primrec.eq.decide.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.encode.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  have hle : Primrec fun d : (((α × ℕ) × ℕ) × List Bool) × α × β =>
      decide (d.1.1.1.2 ≤ d.1.2.length + c) := Primrec.nat_le.decide.comp hK hL
  have hat : Primrec fun d : (((α × ℕ) × ℕ) × List Bool) × α × β =>
      requestAt P c d.1.1.1 d.1.1.2.unpair.2 d.1.2 d.2 :=
    Primrec.cond (Primrec.and.comp hfirst (Primrec.and.comp heq hle))
      (Primrec.option_some.comp (Primrec.pair (Primrec.nat_sub.comp hL hK)
        (Primrec.snd.comp Primrec.snd)))
      (Primrec.const none)
  have hin : Primrec fun b : ((α × ℕ) × ℕ) × List Bool =>
      (stageEval P.comp b.1.2.unpair.2 b.2).bind (requestAt P c b.1.1 b.1.2.unpair.2 b.2) :=
    Primrec.option_bind ((primrec_stageEval P.comp).comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd)
      hat.to₂
  have h : Primrec fun a : (α × ℕ) × ℕ => requests P c a.1 a.2 :=
    Primrec.option_bind (Primrec.decode₂.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
      hin.to₂
  exact h.to_comp

variable {P c}

theorem firstHalt_unique {s s' : ℕ} {r : List Bool} (h : firstHalt P s r = true)
    (h' : firstHalt P s' r = true) : s = s' := by
  have key : ∀ {s s' : ℕ}, s < s' → firstHalt P s r = true → firstHalt P s' r = true → False := by
    intro s s' hlt h h'
    simp only [firstHalt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
      ← Bool.not_eq_true] at h h'
    rcases h'.2 with h0 | hn
    · omega
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h.1
      exact hn (by rw [stageEval_mono (by omega : s ≤ s' - 1) hv]; rfl)
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · exact (key hlt h h').elim
  · exact heq
  · exact (key hgt h' h).elim

/-- Every program `r` of `P` with output `(x, y)` and `k ≤ |r| + c` triggers a request. -/
theorem exists_requests_eq {r : List Bool} {x : α} {y : β} {k : ℕ} (hr : (x, y) ∈ P.run r)
    (hk : k ≤ r.length + c) : ∃ n, requests P c (x, k) n = some (r.length + c - k, y) := by
  obtain ⟨s₀, hs₀⟩ := stageEval_complete (hf := P.comp) hr
  have hex : ∃ s, (stageEval P.comp s r).isSome = true := ⟨s₀, by rw [hs₀]; rfl⟩
  classical
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hex)
  obtain rfl : v = (x, y) := Part.mem_unique (stageEval_sound hv) hr
  have hfirst : firstHalt P (Nat.find hex) r = true := by
    simp only [firstHalt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
      ← Bool.not_eq_true]
    refine ⟨Nat.find_spec hex, ?_⟩
    by_cases h0 : Nat.find hex = 0
    · exact .inl h0
    · exact .inr (Nat.find_min hex (by omega))
  refine ⟨Nat.pair (encode r) (Nat.find hex), ?_⟩
  simp [requests, requestAt, hv, hfirst, hk]

theorem inv_two_pow_sub {m k : ℕ} (c : ℕ) (h : k ≤ m + c) :
    (2⁻¹ : ℝ≥0∞) ^ (m + c - k) = 2 ^ k * 2⁻¹ ^ c * 2⁻¹ ^ m := by
  obtain ⟨d, hd⟩ : ∃ d, m + c = k + d := ⟨m + c - k, by omega⟩
  rw [mul_assoc, ← pow_add, add_comm c m, hd, Nat.add_sub_cancel_left, pow_add, ← mul_assoc,
    ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul]

open Classical in
/-- The requests under the condition `(x, k)` weigh at most `2 ^ k * 2^{-c}` times the total
weight of the programs of `P` whose output has first component `x`. -/
theorem tsum_reqWeight_requests_le (x : α) (k : ℕ) :
    ∑' n, reqWeight (lengths (requests P c (x, k)) n) ≤
      2 ^ k * 2⁻¹ ^ c * ∑' r : List Bool,
        (if x ∈ (P.map Prod.fst Computable.fst).run r then (2⁻¹ : ℝ≥0∞) ^ r.length else 0) := by
  have hterm : ∀ (r : List Bool) (s : ℕ),
      reqWeight (((stageEval P.comp s r).bind (requestAt P c (x, k) s r)).map Prod.fst) ≤
        if firstHalt P s r = true then
          2 ^ k * 2⁻¹ ^ c * (if x ∈ (P.map Prod.fst Computable.fst).run r then
            (2⁻¹ : ℝ≥0∞) ^ r.length else 0)
        else 0 := by
    intro r s
    rcases hv : stageEval P.comp s r with - | xy
    · simp
    · rw [Option.bind_some, requestAt]
      by_cases hf : firstHalt P s r = true
      · by_cases hx : encode xy.1 = encode x
        · by_cases hk : k ≤ r.length + c
          · have hmem : x ∈ (P.map Prod.fst Computable.fst).run r :=
              (Part.mem_map_iff _).2 ⟨xy, stageEval_sound hv, encode_injective hx⟩
            simp [hf, hx, hk, hmem, inv_two_pow_sub c hk]
          · simp [hf, hx, hk]
        · simp [hf, hx]
      · simp [hf]
  have hsum : ∀ r : List Bool,
      ∑' s, reqWeight (((stageEval P.comp s r).bind (requestAt P c (x, k) s r)).map Prod.fst) ≤
        2 ^ k * 2⁻¹ ^ c * (if x ∈ (P.map Prod.fst Computable.fst).run r then
          (2⁻¹ : ℝ≥0∞) ^ r.length else 0) := by
    intro r
    refine (tsum_le_tsum (hterm r)).trans ?_
    by_cases h : ∃ s, firstHalt P s r = true
    · obtain ⟨s₀, hs₀⟩ := h
      rw [tsum_eq_single s₀ fun s hs => ite_eq_right fun hi => hs (firstHalt_unique hi hs₀),
        ite_eq_left hs₀]
    · have : ∀ s : ℕ, (if firstHalt P s r = true then
          2 ^ k * 2⁻¹ ^ c * (if x ∈ (P.map Prod.fst Computable.fst).run r then
            (2⁻¹ : ℝ≥0∞) ^ r.length else 0) else 0) = 0 :=
        fun s => ite_eq_right fun hs => h ⟨s, hs⟩
      simp only [this, tsum_zero, zero_le]
  calc ∑' n, reqWeight (lengths (requests P c (x, k)) n)
      = ∑' (i : ℕ) (s : ℕ), (decode₂ (List Bool) i).elim 0 fun r =>
          reqWeight (((stageEval P.comp s r).bind (requestAt P c (x, k) s r)).map Prod.fst) := by
        rw [← tsum_unpair]
        refine tsum_congr fun n => ?_
        rw [lengths, requests]
        rcases decode₂ (List Bool) n.unpair.1 with - | r <;> rfl
    _ ≤ ∑' i : ℕ, (decode₂ (List Bool) i).elim 0 fun r => 2 ^ k * 2⁻¹ ^ c *
          (if x ∈ (P.map Prod.fst Computable.fst).run r then (2⁻¹ : ℝ≥0∞) ^ r.length else 0) := by
        refine tsum_le_tsum fun i => ?_
        rcases decode₂ (List Bool) i with - | r
        · simp
        · exact hsum r
    _ = _ := by rw [tsum_decode₂_elim, ENNReal.tsum_mul_left]

end SymmetryOfInformation

open SymmetryOfInformation in
/-- **Symmetry of information, hard direction.** For an optimal prefix machine `V` and any
prefix machine `P` on pairs there is a conditional prefix machine `W₀` with
`K(x) + K_{W₀}(y | x, K(x)) ≤ K_P(x, y) + c`. -/
theorem PrefixMachine.Optimal.exists_condPrefixMachine {V : PrefixMachine α} (hV : V.Optimal)
    (P : PrefixMachine (α × β)) :
    ∃ (W₀ : CondPrefixMachine (α × ℕ) β) (c : ℕ), ∀ (x : α) (y : β) (k : ℕ), V.KP x = k →
      k + W₀.K (x, k) y ≤ P.KP (x, y) + c := by
  classical
  obtain ⟨c, hc⟩ := hV.tsum_programs_le (P.map Prod.fst Computable.fst)
  refine ⟨.ofRequests (requests P c) (computable₂_requests P c), c, fun x y k hk => ?_⟩
  have hbound := hc x
  rw [hk, twoPowNeg_coe] at hbound
  by_cases hK : P.KP (x, y) = ⊤
  · rw [hK, top_add]; exact le_top
  obtain ⟨r, hr, hrl⟩ := P.exists_eq_KP hK
  -- the single program `r` already forces `k ≤ |r| + c`
  have hkr : k ≤ r.length + c := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : (2⁻¹ : ℝ≥0∞) ^ r.length ≤ 2 ^ c * 2⁻¹ ^ k := by
      have hm : x ∈ (P.map Prod.fst Computable.fst).run r :=
        (Part.mem_map_iff _).2 ⟨(x, y), hr, rfl⟩
      refine le_trans ?_ hbound
      refine le_trans (le_of_eq ?_) (le_tsum _ r)
      simp only [hm, ↓reduceIte]
    obtain ⟨d, rfl⟩ : ∃ d, k = c + (r.length + 1 + d) := ⟨k - (r.length + c + 1), by omega⟩
    rw [pow_add (2⁻¹ : ℝ≥0∞) c, ← mul_assoc, ← mul_pow,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul] at h1
    have h2 : (2⁻¹ : ℝ≥0∞) ^ (r.length + 1 + d) ≤ 2⁻¹ ^ (r.length + 1) :=
      pow_le_pow_right_of_le_one' (by norm_num) (Nat.le_add_right _ _)
    have h3 : (2⁻¹ : ℝ≥0∞) ^ (r.length + 1) < 2⁻¹ ^ r.length := by
      rw [← inv_two_pow_succ_add_self r.length]
      exact ENNReal.lt_add_right (by simp) (by simp)
    exact absurd (h1.trans h2) (not_le.2 h3)
  obtain ⟨n, hn⟩ := exists_requests_eq (c := c) hr hkr
  have hsum : ∑' i, reqWeight (lengths (requests P c (x, k)) i) ≤ 1 := by
    refine (tsum_reqWeight_requests_le x k).trans ?_
    refine (mul_le_mul_right hbound _).trans (le_of_eq ?_)
    rw [mul_assoc, ← mul_assoc ((2⁻¹ : ℝ≥0∞) ^ c), ← mul_pow,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_pow, one_mul, ← mul_pow,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]
  have hKW := CondPrefixMachine.K_ofRequests_le (computable₂_requests P c) hsum hn
  calc (k : ℕ∞) + (CondPrefixMachine.ofRequests (requests P c) (computable₂_requests P c)).K
        (x, k) y ≤ k + (r.length + c - k : ℕ) := add_le_add_right hKW _
    _ = P.KP (x, y) + c := by
        rw [← hrl]
        exact_mod_cast Nat.add_sub_cancel' hkr

/-! ### Symmetry of information -/

/-- **Symmetry of information** (Kolmogorov–Levin; Gács, Chaitin for prefix complexity). For
optimal prefix machines `P` on pairs and `V` on first components, and an optimal conditional
prefix machine `W`:

  `K(x, y) = K(x) + K(y | x, K(x)) + O(1)`. -/
theorem symmetry_of_information {P : PrefixMachine (α × β)} (hP : P.Optimal)
    {V : PrefixMachine α} (hV : V.Optimal) {W : CondPrefixMachine (α × ℕ) β} (hW : W.Optimal) :
    ∃ c : ℕ, ∀ (x : α) (y : β),
      P.KP (x, y) ≤ V.KP x + W.K (x, (V.KP x).toNat) y + c ∧
        V.KP x + W.K (x, (V.KP x).toNat) y ≤ P.KP (x, y) + c := by
  obtain ⟨c₁, h₁⟩ := hP.KP_pair_le_length V W
  obtain ⟨W₀, c₂, h₂⟩ := hV.exists_condPrefixMachine P
  obtain ⟨c₃, h₃⟩ := hW W₀
  refine ⟨max c₁ (c₂ + c₃), fun x y => ?_⟩
  have hk : V.KP x = ((V.KP x).toNat : ℕ∞) := (ENat.natCast_toNat (hV.KP_lt_top x).ne).symm
  generalize (V.KP x).toNat = k at hk ⊢
  rw [hk]
  constructor
  · exact (h₁ x y k hk).trans (add_le_add_right (by exact_mod_cast le_max_left c₁ (c₂ + c₃)) _)
  · calc (k : ℕ∞) + W.K (x, k) y ≤ k + (W₀.K (x, k) y + c₃) := add_le_add_right (h₃ _ _) _
      _ = k + W₀.K (x, k) y + c₃ := (add_assoc _ _ _).symm
      _ ≤ P.KP (x, y) + c₂ + c₃ := add_le_add_left (h₂ x y k hk) _
      _ = P.KP (x, y) + (c₂ + c₃ : ℕ) := by rw [add_assoc, Nat.cast_add]
      _ ≤ P.KP (x, y) + (max c₁ (c₂ + c₃) : ℕ) :=
        add_le_add_right (by exact_mod_cast le_max_right c₁ (c₂ + c₃)) _

/-- Optimal machines of all three kinds exist, so `symmetry_of_information` is not vacuous. -/
example (α β : Type) [Primcodable α] [Primcodable β] :
    ∃ (P : PrefixMachine (α × β)) (V : PrefixMachine α) (W : CondPrefixMachine (α × ℕ) β)
      (c : ℕ), ∀ (x : α) (y : β),
        P.KP (x, y) ≤ V.KP x + W.K (x, (V.KP x).toNat) y + c ∧
          V.KP x + W.K (x, (V.KP x).toNat) y ≤ P.KP (x, y) + c := by
  obtain ⟨P, hP⟩ := PrefixMachine.exists_optimal (α × β)
  obtain ⟨V, hV⟩ := PrefixMachine.exists_optimal α
  obtain ⟨W, hW⟩ := CondPrefixMachine.exists_optimal (α × ℕ) β
  exact ⟨P, V, W, symmetry_of_information hP hV hW⟩

end SOA.Solomonoff

#print axioms SOA.Solomonoff.PrefixMachine.Optimal.KP_pair_le
#print axioms SOA.Solomonoff.PrefixMachine.Optimal.exists_condPrefixMachine
#print axioms SOA.Solomonoff.symmetry_of_information
