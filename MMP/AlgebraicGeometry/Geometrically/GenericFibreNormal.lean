module
public import MMP.AlgebraicGeometry.GenericFibre.Normal
public import MMP.AlgebraicGeometry.Geometrically.NormalPerfectField

/-!
# Generic fibres over a base of characteristic zero are geometrically normal

Let `f : X ⟶ Y` be a morphism of schemes with `X` normal and `Y` integral, let `η` be the
generic point of `Y` and `X_η = X ×_Y Spec κ(η)` the generic fibre. If `Y` lives over a field
`k` of characteristic zero, then `X_η ×_{κ(η)} Spec L` is normal for every field extension
`L / κ(η)`. Indeed the local rings of `X_η` are local rings of `X`, so `X_η` is normal, and
`κ(η)` has characteristic zero, hence is perfect, and a normal scheme over a perfect field is
geometrically normal.

## Main results

* `Scheme.Hom.isNormal_pullback_fiberToSpecResidueField_genericPoint`: for `X` normal, `Y`
  integral over a field of characteristic zero and `L / κ(η)` a field extension, the base change
  `X_η ×_{κ(η)} Spec L` of the generic fibre of `f : X ⟶ Y` is normal.

## Implementation notes

Geometric normality of the generic fibre is classically stated for a contraction `f : X → Y`
of normal complex varieties, with `ℂ(Y)` the function field of `Y`. In Lean, `ℂ(Y)` is the
residue field `κ(η)` of the generic point, and the generic fibre is `f.fiber (genericPoint Y)`
over `Spec κ(η)`. Only normality of `X`, integrality of `Y` and a structure morphism
`Y ⟶ Spec k` to a field of characteristic zero are used; properness, `f_* 𝒪_X = 𝒪_Y`,
finiteness conditions and normality of `Y` are not needed.

## References

* [Stacks Project, Tag 038O][stacks-project]
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace MMP.Scheme.Hom

/-- **Generic fibres are geometrically normal in characteristic zero.** Let `f : X ⟶ Y` be a
morphism from a normal scheme to an integral scheme over a field `k` of characteristic zero, and
let `η` be the generic point of `Y`. Then for every field extension `L` of `κ(η)` the base change
`X_η ×_{κ(η)} Spec L` of the generic fibre is normal. -/
@[mmp "lem_cbf_stacks_generic_fibre_normal"]
public theorem isNormal_pullback_fiberToSpecResidueField_genericPoint
    {k : Type u} [Field k] [CharZero k] {X Y : Scheme.{u}} [IsNormal X] [IsIntegral Y]
    (sY : Y ⟶ Spec (.of k)) (f : X ⟶ Y)
    (L : Type u) [Field L] [Algebra (Y.residueField (genericPoint Y)) L] :
    IsNormal (pullback (f.fiberToSpecResidueField (genericPoint Y))
      (Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField (genericPoint Y)) L)))) := by
  haveI := isNormal_fiber_genericPoint f
  let φ : k →+* Y.residueField (genericPoint Y) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫
      Y.presheaf.germ ⊤ (genericPoint Y) trivial ≫ Y.residue (genericPoint Y)).hom
  haveI : CharZero (Y.residueField (genericPoint Y)) :=
    charZero_of_injective_ringHom φ.injective
  exact isNormal_pullback_of_perfectField (Y.residueField (genericPoint Y)) L
    (f.fiberToSpecResidueField (genericPoint Y))

end MMP.Scheme.Hom
