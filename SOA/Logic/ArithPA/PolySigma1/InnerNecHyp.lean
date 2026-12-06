import SOA.Logic.ArithPA.BoundedPA
import SOA.Logic.ArithPA.PolySigma1.InnerNec

set_option autoImplicit false

/-!
# The inner-necessitation hypothesis holds

`innerNecHyp : InnerNecHyp`, from `boxCoreV_inner_nec`.
-/

namespace SOA.Logic.ArithPA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

theorem innerNecHyp : InnerNecHyp := fun r => by
  obtain ⟨C, d, h⟩ := boxCoreV_inner_nec.{0} r
  exact ⟨C, d, fun {V} _ _ a x hb => h a x hb⟩

end SOA.Logic.ArithPA
