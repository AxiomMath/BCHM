module
public import MMP.AlgebraicGeometry.FiberSpace.NumericallyTrivialDescent
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.NormalizationPurelyInseparable
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections

/-!
# Generic fibres of contractions are geometrically integral

Let `k` be a field of characteristic zero and `f : X ⟶ Y` a contraction of `k`-varieties
(`f` proper with `𝒪_Y ⟶ f_* 𝒪_X` an isomorphism) with `X` normal. Then the generic fibre
`X_η = X ×_Y Spec k(Y)` is geometrically integral over `k(Y)`: for every field extension
`L / k(Y)` the base change `X_η ×_{k(Y)} Spec L` is integral.

The generic fibre is normal, its local rings being local rings of `X`, and proper over the
perfect field `k(Y)`, hence geometrically normal. Since `f_* 𝒪_X = 𝒪_Y`, it is geometrically
connected, and a proper geometrically normal geometrically connected scheme over a field is
geometrically integral.

## Main results

* `IsContraction.geometricallyIntegral_fiberToSpecResidueField_genericPoint`: the generic fibre
  of a contraction of a normal variety in characteristic zero is geometrically integral.

## Implementation notes

Geometric integrality is Mathlib's `AlgebraicGeometry.GeometricallyIntegral` of the morphism
`X_η ⟶ Spec k(Y)`; it says that every base change along `Spec L ⟶ Spec k(Y)`, `L` a field, is
integral. The instance argument `[IsIntegral Y]` of
`geometricallyIntegral_fiberToSpecResidueField_genericPoint` makes `genericPoint Y` available;
it also follows from `Y` being a variety.

## References

* [Stacks Project, Tag 038O](https://stacks.math.columbia.edu/tag/038O)
* [Stacks Project, Tag 0FD3](https://stacks.math.columbia.edu/tag/0FD3)
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace MMP.Flips.IsContraction

/-- The generic fibre `X_η ⟶ Spec k(Y)` of a contraction `f : X ⟶ Y` of `k`-varieties, with `k`
of characteristic zero and `X` normal, is geometrically integral: `X_η ×_{k(Y)} Spec L` is
integral for every field extension `L / k(Y)`. -/
@[mmp "lem_cbf_stacks_generic_fibre_integral"]
public theorem geometricallyIntegral_fiberToSpecResidueField_genericPoint {k : Type u} [Field k]
    [CharZero k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    {f : X ⟶ Y} (hf : IsContraction k sY sX f) [IsNormal X] [IsIntegral Y] :
    GeometricallyIntegral (f.fiberToSpecResidueField (genericPoint Y)) := by
  have := hf.isProper
  have := MMP.Flips.isProper_fiberToSpecResidueField f (genericPoint Y)
  have := isNormal_genericFiber f
  let φ : CommRingCat.of k ⟶ Y.residueField (genericPoint Y) :=
    (Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫ Y.presheaf.germ ⊤ (genericPoint Y) trivial ≫
      Y.residue (genericPoint Y)
  have : CharZero (Y.residueField (genericPoint Y)) :=
    (RingHom.charZero_iff φ.hom.injective).mp inferInstance
  have : PerfectField (Y.residueField (genericPoint Y)) := PerfectField.ofCharZero
  exact ((isIso_globalSections_tfae_geometricallyConnected_irreducible_integral _ _
    (isGeometricallyNormal_of_isNormal_of_perfectField (Y.residueField (genericPoint Y)) _)).out
      2 4).mp (geometricallyConnected_fiberToSpecResidueField hf)

end MMP.Flips.IsContraction
