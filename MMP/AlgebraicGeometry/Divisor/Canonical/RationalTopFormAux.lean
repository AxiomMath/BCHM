module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
Helpers of card `lem_iit_canonical_divisor_form`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_iit_canonical_divisor_form` is a card.
-/

@[expose] public section

namespace Helpers_lem_iit_canonical_divisor_form

universe u

open CategoryTheory AlgebraicGeometry Opposite




section Rational

variable {X : Scheme.{u}} [IsIntegral X]



theorem subsingleton_irreducibleComponents' :
    Subsingleton (irreducibleComponents X) := by
  refine ⟨fun a b => ?_⟩
  have ha : a.1 = Set.univ := by simpa [irreducibleComponents_eq_singleton] using a.2
  have hb : b.1 = Set.univ := by simpa [irreducibleComponents_eq_singleton] using b.2
  exact Subtype.ext (ha.trans hb.symm)



end Rational

section Nonzero

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] {sX : X ⟶ Spec (.of k)}


end Nonzero

section Open

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- The order of `1` at any point is zero. -/
theorem ord_one' (y : X) : X.ord (1 : X.functionField) y = 0 := by
  have := Scheme.ord_mul (X := X) (x := y) (one_ne_zero (α := X.functionField)) one_ne_zero
  rw [mul_one] at this
  omega

/-- The generic point of a prime divisor is not the generic point of `X`. -/
theorem primeDivisor_genericPoint_ne (E : PrimeDivisor X) :
    E.genericPoint ≠ genericPoint X := by
  intro h
  have h0 : Order.coheight E.genericPoint = 0 := by
    rw [h]
    exact Order.coheight_eq_zero.mpr fun z _ => genericPoint_specializes z
  rw [E.coheight_genericPoint] at h0
  exact one_ne_zero h0


end Open

section Key

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {sX : X ⟶ Spec (.of k)} {n : ℕ}




end Key

end Helpers_lem_iit_canonical_divisor_form
