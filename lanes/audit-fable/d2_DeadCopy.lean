import SOA.Papers.Armstrong.Impossibility

open Finset SOA.Papers.Armstrong.Impossibility

namespace AuditD2

/-- World `true`: lives `[0]` (a copy that dies), `[0,1,2]`, `[0,1,3]`; world `false`: `[0,1,2]`.
Every history has at most one agent-stage in each world. -/
def lives : Bool → Fin 3 → List ℕ
  | true, 0 => [0]
  | true, 1 => [0,1,2]
  | true, 2 => [0,1,3]
  | false, _ => [0,1,2]

def pres : Bool → Finset (Fin 3)
  | true => univ
  | false => {1}

noncomputable def S : Setup Bool (Fin 3) ℕ where
  prior _ := 1 / 2
  prior_pos _ := by norm_num
  sum_prior := by norm_num
  present := pres
  life := lives
  count w h := if ∃ o ∈ pres w, h <+: lives w o then 1 else 0
  coherent w h := by split_ifs with hh <;> simp [hh]

theorem count_eq (w : Bool) (h : List ℕ) :
    S.count w h = if ∃ o ∈ pres w, h <+: lives w o then 1 else 0 := rfl

theorem prior_eq (w : Bool) : S.prior w = 1 / 2 := rfl

theorem nonAnthropic (h : List ℕ) : S.NonAnthropic h := fun w => by
  show (if _ then 1 else 0) ≤ 1; split_ifs <;> omega

/-- The formal desiderata are satisfiable (the characterisation, with `v = 1`). -/
theorem satisfiable : ∃ Q : Theory Bool ℕ, Desiderata S Q ∧ ∀ E h, 0 ≤ Q E h := by
  refine exists_desiderata_iff.2 ⟨⟨false, ⟨1, by simp [S, pres]⟩⟩, fun _ _ => 1, fun _ _ _ => one_pos, ?_⟩
  intro h _ w w' hw hw'
  have hm : ∀ u, ∃ ℓ, S.minLives u = {ℓ} := fun u => by
    cases u
    · exact ⟨[0,1,2], by decide⟩
    · exact ⟨[0], by decide⟩
  have key : ∀ u, h ∈ S.inner u → S.mass (fun _ _ => (1:ℝ)) u h = 1 := fun u hu => by
    obtain ⟨ℓ, hℓ⟩ := hm u
    obtain ⟨ℓ', hℓ', hp⟩ := Setup.mem_inner.1 hu
    rw [hℓ, mem_singleton] at hℓ'; subst hℓ'
    rw [Setup.mass, hℓ, sum_singleton, ite_eq_left hp]
  rw [key w hw, key w' hw']

/-- But every such theory violates finite additivity on the centred events of world `true`: the
copy that reaches `[0,1]` goes on to exactly one of `[0,1,2]`, `[0,1,3]`, yet
`Q(true, [0,1,2]) + Q(true, [0,1,3]) > Q(true, [0,1])`. -/
theorem not_additive {Q : Theory Bool ℕ} (hQ : Desiderata S Q) (hnn : ∀ E h, 0 ≤ Q E h) :
    Q {true} [0,1] < Q {true} [0,1,2] + Q {true} [0,1,3] := by
  obtain ⟨hSB, hReg, -, -, hLTP⟩ := hQ
  have hp : ∀ h, h <+: [0,1,2] → S.Possible h := fun h hh => ⟨false, by
    rw [count_eq, ite_eq_left ⟨1, by simp [pres], hh⟩]; omega⟩
  have hb : ∀ h, h <+: [0,1,2] → ∀ u, S.bayes {u} h = 1 / 2 := fun h hh u => by
    have hocc : ∀ u, S.occurs u h = 1 := fun u => Setup.occurs_eq_one (by
      rw [count_eq, ite_eq_left]; · omega
      cases u
      · exact ⟨1, by simp [pres], hh⟩
      · exact ⟨1, by simp [pres], hh⟩)
    simp only [Setup.bayes, Setup.evidence, hocc, prior_eq, sum_singleton, Fintype.univ_bool,
      mem_singleton, Bool.true_eq_false, not_false_eq_true, sum_insert]
    norm_num
  have part : ∀ h, h <+: [0,1,2] → S.IsPartitionOn {false} {h} := fun h hh =>
    ⟨by simp, fun w hw o ho => by
      rw [mem_singleton] at hw; subst hw
      exact ⟨h, mem_singleton_self _, by simpa [S, lives] using hh⟩⟩
  have e1 := hLTP _ _ (part [0,1] (by decide))
  have e2 := hLTP _ _ (part [0,1,2] List.prefix_rfl)
  rw [sum_singleton] at e1 e2
  rw [hSB _ (nonAnthropic _) (hp _ (by decide)), hb _ (by decide)] at e1 ⊢
  rw [hSB _ (nonAnthropic _) (hp _ List.prefix_rfl), hb _ List.prefix_rfl] at e2 ⊢
  have hQ3 : 0 < Q {true} [0,1,3] := lt_of_le_of_ne (hnn _ _)
    (hReg {true} [0,1,3] ⟨true, mem_singleton_self _, by
      rw [count_eq, ite_eq_left ⟨2, mem_univ _, List.prefix_rfl⟩]; omega⟩).symm
  linarith

end AuditD2
