module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem

/-!
A prime divisor is not the generic point of an integral scheme, used for the linear growth of
sections twisted by a big divisor.
-/

@[expose] public section

namespace MMP.BigTwistLinearGrowth

open CategoryTheory AlgebraicGeometry



section Aux

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X] [CompactSpace X]


/-- A prime divisor is not the generic point of an integral scheme. -/
theorem genericPoint_ne_genericPoint_aux (P : PrimeDivisor X) :
    P.genericPoint ≠ genericPoint X := by
  intro h
  have h1 : Order.coheight P.genericPoint = 1 :=
    AlgebraicGeometry.PrimeDivisor.coheight_genericPoint P
  rw [h] at h1
  have : Order.coheight (genericPoint X) = 0 := by
    rw [Order.coheight_eq_zero]
    intro y _
    exact (genericPoint_spec X).specializes (Set.mem_univ y)
  rw [this] at h1
  exact zero_ne_one h1








end Aux


end MMP.BigTwistLinearGrowth
