module
public import MMP.AlgebraicGeometry.GenericFibre.GeometricGenericFibre
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.GenericFibre.GenericFibreProjectiveStein
public import MMP.AlgebraicGeometry.Geometrically.IntegralProperNormal
public import MMP.AlgebraicGeometry.GenericFibre.Normal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.LocallyProjective

/-!
# The geometric generic fibre is a projective variety

Let `π : X ⟶ U` be a dominant projective morphism from a normal integral scheme to an integral
scheme over a field `k` of characteristic zero, let `η` be the generic point of `U`, `X_η` the
generic fibre and `K' = Γ(X_η, 𝒪_{X_η})` the Stein field of `π`. For a field `L` and a ring
homomorphism `ι : K' → L`, the geometric generic fibre `Y = X_η ×_{Spec K', ι} Spec L` is a
projective variety over `L`.

The generic fibre `X_η` is normal and integral, and `K'` is a field, finite over the function
field `κ(η)` of `U`, hence of characteristic zero and perfect. `X_η` is projective over `K'` with
`Γ(X_η, 𝒪_{X_η}) = K'`, so it is geometrically integral over `K'` and `Y` is integral; `Y` is
projective over `L` as a base change of `X_η ⟶ Spec K'`.

## Main results

* `isProjectiveVariety_geometricGenericFibre`: `Y` is a projective variety over `L` through its
  second projection.

## Implementation notes

In [BCHM], `π` is a surjective projective morphism of normal projective varieties over `ℂ`,
`L = ℂ`, and `ι` is a field embedding with `ℂ` algebraic over `ι(K')`. The statement here keeps
only what the argument uses: `X` normal and integral, `U` integral, `π` dominant and projective,
and a structure morphism `U ⟶ Spec k` to a field of characteristic zero, which makes `K'`
perfect. The target `L` is an arbitrary field and `ι` an arbitrary ring homomorphism; no
algebraicity of `L` over `ι(K')` is needed. The setting of [BCHM] is the case `k = L = ℂ`, with
dominance supplied by surjectivity.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [Stacks Project, Tag 0FD3](https://stacks.math.columbia.edu/tag/0FD3)
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP.Scheme.Hom

/-- Let `π : X ⟶ U` be a dominant projective morphism from a normal integral scheme to an
integral scheme over a field of characteristic zero. For every ring homomorphism `ι` from the
Stein field of `π` to a field `L`, the geometric generic fibre `π.geometricGenericFibre ι` is a
projective variety over `L` through its second projection. -/
@[mmp "lem_bfd_geometric_generic_fibre_variety"]
public theorem isProjectiveVariety_geometricGenericFibre {k : Type u} [Field k] [CharZero k]
    {X U : Scheme.{u}} [IsIntegral X] [IsNormal X] [IsIntegral U] (sU : U ⟶ Spec (.of k))
    (π : X ⟶ U) [IsDominant π] (hπ : IsGrothendieckProjective π)
    {L : Type u} [Field L] (ι : π.steinField →+* L) :
    Mori.IsProjectiveVariety L (pullback.snd _ _ : π.geometricGenericFibre ι ⟶ Spec (.of L)) := by
  haveI : IsProper π := AlgebraicGeometry.IsProjective.isProper hπ
  set F := π.fiber (genericPoint U) with hF
  haveI : IsIntegral F := isIntegral_fiber_genericPoint π
  haveI : IsNormal F := isNormal_fiber_genericPoint π
  have hproj : IsGrothendieckProjective F.toSpecΓ :=
    isGrothendieckProjective_toSpecΓ_fiber_genericPoint π hπ
  haveI : IsProper F.toSpecΓ := AlgebraicGeometry.IsProjective.isProper hproj
  have hfield : IsField π.steinField := (isField_steinField_and_finite π).1
  let c : CommRingCat.of k ⟶ π.steinField :=
    (Scheme.ΓSpecIso (.of k)).inv ≫ (π.fiberι (genericPoint U) ≫ π ≫ sU).appTop
  letI : Field π.steinField := hfield.toField
  haveI : Nontrivial π.steinField := ⟨hfield.exists_pair_ne⟩
  haveI : CharZero π.steinField :=
    (RingHom.charZero_iff (ϕ := c.hom) c.hom.injective).1 ‹CharZero k›
  haveI : PerfectField π.steinField := PerfectField.ofCharZero
  haveI : IsIso ((Scheme.ΓSpecIso (.of π.steinField)).inv ≫ F.toSpecΓ.appTop) := by
    rw [Scheme.toSpecΓ_appTop]
    infer_instance
  letI : Algebra π.steinField L := ι.toAlgebra
  have hint : IsIntegral (π.geometricGenericFibre ι) :=
    isIntegral_pullback_of_isIso_globalSections F.toSpecΓ L
  have hpb : IsPullback (pullback.snd _ _ : π.geometricGenericFibre ι ⟶ Spec (.of L))
      (pullback.fst _ _) (Spec.map (CommRingCat.ofHom ι)) F.toSpecΓ :=
    (IsPullback.of_hasPullback F.toSpecΓ (Spec.map (CommRingCat.ofHom ι))).flip
  have hP : IsProjective (pullback.snd _ _ : π.geometricGenericFibre ι ⟶ Spec (.of L)) :=
    IsProjective.of_isPullback hpb hproj
  haveI := hP.isProper
  have hV : Mori.IsVariety L (pullback.snd _ _ : π.geometricGenericFibre ι ⟶ Spec (.of L)) := by
    rw [MMP.Mori.isVariety_iff]
    exact ⟨hint, inferInstance, inferInstance, inferInstance⟩
  exact (AlgebraicGeometry.isProjectiveVariety_iff_isProjective L _).2 hP

end MMP.Scheme.Hom
