module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.Positivity.RelativeAmplePullbackTwist

/-!
# An ample Cartier divisor is relatively ample over every base

Let `X` be a Noetherian normal scheme and `L` a Cartier divisor on `X` which is ample relative to
a morphism `X ⟶ Spec R` to an affine scheme (for instance the structure morphism of a projective
variety over a field). For every morphism `π : X ⟶ U`, the divisor `L` is `π`-ample: the
restriction of `𝒪_X(L)` to `π⁻¹(V)` is ample for every affine open `V` of `U`.

## Main results

* `Flips.IsRelativelyAmpleCartier.of_spec`: a Cartier divisor ample over an affine scheme is ample
  over every morphism out of `X`.

## Implementation notes

[BCHM] states that an ample divisor is relatively ample for a morphism `π : X ⟶ U` of projective
varieties over `ℂ` with `X` normal, and argues through the relative Kleiman criterion. Only the
Noetherianity and the normality of `X` are needed (normality because Cartier divisors are taken
on normal schemes): `U` is arbitrary, and the absolute ampleness may be taken over any affine
scheme `Spec R`, not only `Spec ℂ`. Ampleness of `L` on `X` is expressed as
`Flips.IsRelativelyAmpleCartier s L` for `s : X ⟶ Spec R`, which amounts to the ampleness of
`𝒪_X(L)` because `Spec R` is an affine open of itself.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

/-- **An ample Cartier divisor is relatively ample.** Let `X` be a Noetherian normal scheme and
`L` a Cartier divisor on `X` which is ample relative to a morphism `s : X ⟶ Spec R` to an affine
scheme, i.e. `𝒪_X(L)` is ample. Then `L` is `π`-ample for every morphism `π : X ⟶ U`. -/
@[mmp "lem_bcv_model_ample_relatively_ample"]
public theorem IsRelativelyAmpleCartier.of_spec {X U : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {R : CommRingCat.{u}} {s : X ⟶ Spec R} {L : Divisor X}
    (h : IsRelativelyAmpleCartier s L) (π : X ⟶ U) : IsRelativelyAmpleCartier π L := by
  obtain ⟨hL, hamp⟩ := h
  haveI := hL.isInvertibleModule_divisorialSheaf
  have hX : Stacks.Ample.IsAmple X L.divisorialSheaf :=
    Stacks.HProjective.isAmple_of_isAmple_restrictTop _ (hamp ⊤ (isAffineOpen_top _))
  haveI : IsNoetherian X := {}
  have hrel := MMP.Threefold.Resolution.isRelativelyAmple_of_isAmple_divisorialSheaf π hL hX
  exact ⟨hL, fun V hV =>
    (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_of_forall_exists_isAmple π _
      inferInstance hrel).2 V hV⟩

end MMP.Flips
