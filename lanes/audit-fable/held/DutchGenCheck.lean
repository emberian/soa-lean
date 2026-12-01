import SOA.DutchBooksGeneral
open SOA.DutchBooksGeneral

/-- one state, heads (true) one awakening, tails two -/
def n1 : Bool → Unit → ℕ := fun w _ => if w then 1 else 2

/-- (A) The Sunday credence `cr` is a parameter. Feed it the slot stream theory's Sunday
credence 1/3 in heads, and let the agent keep that same credence (causally) at awakenings:
bookable. So the general theorem reproduces the earlier audit's (1b), it does not hide it. -/
example : ∃ a b, ∃ B : Book Bool Unit a b,
    IsDutchBook (fun w => if w then (1:ℚ)/3 else 2/3) n1
      (CdtAccepts fun _ w => if w then (1:ℚ)/3 else 2/3) B := by
  refine (exists_dutchBook_iff _ (fun w => by split_ifs <;> norm_num) (by norm_num) n1 _).2
    ⟨(), fun w => if w then 3 else -1, ?_, ?_⟩ <;>
    norm_num [CdtAccepts, thirderValue, n1]

/-- (B) With Sunday credence 1/3, the *immune* causal awakening credence is 1/5, not 1/3. -/
example : thirderRule (fun w => if w then (1:ℚ)/3 else 2/3) n1 () true = 1/5 := by
  norm_num [thirderRule, n1]

/-- (C) `net` is one wallet summed over awakenings (fine for one Beauty; not for an incubator). -/
example (B : Book Bool Unit 0 1) : B.net n1 false = 2 * B.wake 0 false := by
  simp [Book.net, n1]
