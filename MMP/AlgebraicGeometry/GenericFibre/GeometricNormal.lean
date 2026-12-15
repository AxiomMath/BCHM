module
public import MMP.AlgebraicGeometry.GenericFibre.GeometricGenericFibre
public import MMP.AlgebraicGeometry.GenericFibre.SteinFieldFinite
public import MMP.AlgebraicGeometry.GenericFibre.Normal
public import MMP.AlgebraicGeometry.Geometrically.NormalPerfectField

/-!
# The geometric generic fibre is normal

Consider a dominant, universally closed morphism, locally of finite type, from a normal integral
scheme `X` to an integral scheme `U`. The generic fibre `X_η` over the generic point `η` of `U` is
a normal integral scheme, and its Stein field `K' = Γ(X_η, 𝒪_{X_η})` is a field. If `ι : K' → L` is
a ring homomorphism into a field `L` of characteristic zero, then `K'` has characteristic zero and
is therefore perfect, so the geometric generic fibre `X_η ×_{Spec K', ι} Spec L` is normal.

## Main results

* `Scheme.Hom.isNormal_geometricGenericFibre`: the geometric generic fibre of a morphism along a
  ring homomorphism from the Stein field into a field of characteristic zero is normal.

## Implementation notes

In the setting of [BCHM], the morphism `X ⟶ U` is a surjective projective morphism of normal
complex projective varieties, `L = ℂ`, and `ι` is a field embedding with `ℂ` algebraic over
`ι(K')`. The theorem `Scheme.Hom.isNormal_geometricGenericFibre` assumes only that `X` is normal
and integral, `U` is integral, the morphism is dominant (so the generic fibre is nonempty), and the
morphism is universally closed and locally of finite type, which makes `K'` a field. The field `ℂ`
is replaced by an arbitrary field `L` of characteristic zero, which forces `K'` to be perfect;
algebraicity of `L` over `ι(K')` is not assumed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Scheme.Hom

/-- **The geometric generic fibre is normal.** Let `π : X ⟶ U` be a dominant, universally closed
morphism, locally of finite type, from a normal integral scheme to an integral scheme, and let
`ι : π.steinField →+* L` be a ring homomorphism from its Stein field into a field of
characteristic zero. Then the geometric generic fibre `π.geometricGenericFibre ι` is normal. -/
@[mmp "lem_bfd_geometric_generic_fibre_normal"]
public theorem isNormal_geometricGenericFibre {X U : Scheme.{u}} (π : X ⟶ U) [IsIntegral X]
    [IsNormal X] [IsIntegral U] [IsDominant π] [UniversallyClosed π] [LocallyOfFiniteType π]
    {L : Type u} [Field L] [CharZero L] (ι : π.steinField →+* L) :
    IsNormal (π.geometricGenericFibre ι) := by
  letI : Field π.steinField := (isField_steinField_and_finite π).1.toField
  haveI : CharZero π.steinField := ι.charZero
  haveI : PerfectField π.steinField := PerfectField.ofCharZero
  letI : Algebra π.steinField L := ι.toAlgebra
  haveI := isNormal_fiber_genericPoint π
  exact isNormal_pullback_of_perfectField π.steinField L (π.fiber (genericPoint U)).toSpecΓ

end MMP.Scheme.Hom

end
