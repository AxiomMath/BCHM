module
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.Relative

/-!
# Projective morphisms to projective varieties satisfy `Mori.IsProjectiveSetting`

Let `k` be an algebraically closed field of characteristic `0`, let `U` be a projective variety
over `k` with structure morphism `sU : U ⟶ Spec k`, let `X` be an integral scheme with structure
morphism `sX : X ⟶ Spec k`, and let `π : X ⟶ U` be a projective morphism with `π ≫ sU = sX`.
Then `X` is a projective variety by `Mori.IsProjectiveVariety.of_isProjective`, and so `π` is a
morphism of projective varieties over `k`: it satisfies `Mori.IsProjectiveSetting`.

## Main results

* `Mori.IsProjectiveSetting.of_isProjective`: a projective morphism over `k` from an integral
  scheme to a projective variety satisfies `Mori.IsProjectiveSetting`.

## Implementation notes

The base field `k` is any algebraically closed field of characteristic `0` rather than `ℂ`, which
is exactly what `Mori.IsProjectiveSetting` asks of the base field. Only integrality of `X` is
assumed, not that `X` is a variety: separatedness and finite type over `k` follow from those of the
projective composite `π ≫ sU`. Projectivity of `π` is `IsGrothendieckProjective`, a closed
immersion into the projective bundle of a quasi-coherent sheaf of finite type on `U`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KM98]
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

/-- A projective morphism `π : X ⟶ U` over an algebraically closed field `k` of characteristic
`0`, from an integral scheme `X` to a projective variety `U`, is a morphism of projective varieties
satisfying `IsProjectiveSetting k sX sU π`. -/
@[mmp "lem_bfd_projective_over_projective_setting"]
public theorem IsProjectiveSetting.of_isProjective {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    (hU : IsProjectiveVariety k sU) [IsIntegral X] {π : X ⟶ U}
    (hπ : MMP.IsGrothendieckProjective π) (h : π ≫ sU = sX) :
    IsProjectiveSetting k sX sU π :=
  ⟨‹_›, ‹_›, IsProjectiveVariety.of_isProjective hU hπ h, hU, h⟩

end MMP.Mori
