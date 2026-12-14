module

public import StacksFrontier.AlgebraicGeometry.AmplePullback.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundleQuotients.Basic

/-!
# Ampleness on opens of an open subscheme

Let `f : Y ⟶ X` be an open immersion, `M` an invertible module on `X` and `N` a module on `Y`
isomorphic to `f^* M`. For an open `Z ⊆ Y` with image `f(Z) ⊆ X`, the restriction `N|_Z` is ample
as soon as `M|_{f(Z)}` is: `f` identifies `Z` with `f(Z)`, and under this isomorphism `N|_Z`
corresponds to `M|_{f(Z)}`.

This is the step by which a divisor ample over a base restricts to a divisor ample over an open of
the base, the open `Z` ranging over the affine opens of the preimage.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isAmple_restrict_of_isAmple_restrict_image`: if `M|_{f(Z)}` is
  ample, then so is `N|_Z`.
-/

public section

universe u

open CategoryTheory RingedSpaceModuleAdjunction

namespace AlgebraicGeometry.Scheme.Hom

/-- Let `f : Y ⟶ X` be an open immersion, `M` an invertible module on `X` and `N ≅ f^* M`. If the
restriction of `M` to the image `Z' = f(Z)` of an open `Z ⊆ Y` is ample, then so is the
restriction of `N` to `Z`: ampleness pulls back along the isomorphism `f.isoImage Z` from `Z`
onto `f(Z)`, and the pullback of `M|_{f(Z)}` along it is isomorphic to `N|_Z`. -/
theorem isAmple_restrict_of_isAmple_restrict_image {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] (Z : Y.Opens) (Z' : X.Opens) (hZ : f ''ᵁ Z = Z')
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (N : Y.Modules) [Stacks.Ample.IsInvertibleModule Y N]
    (e : N ≅ (Scheme.Modules.pullback f).obj M)
    (h : Stacks.Ample.IsAmple Z'.toScheme ((modulePullback Z'.ι.toLRSHom.toShHom).obj M)) :
    Stacks.Ample.IsAmple Z.toScheme ((modulePullback Z.ι.toLRSHom.toShHom).obj N) := by
  subst hZ
  have h1 := Stacks.AmplePullback.isAmple_modulePullback_of_isAffineHom (f.isoImage Z).hom _ h
  haveI : Stacks.Ample.IsInvertibleModule _ (Stacks.AmpleLocallyClosed.pullbackModule
      (f.isoImage Z).hom ((modulePullback (f ''ᵁ Z).ι.toLRSHom.toShHom).obj M)) :=
    Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj _ _
  haveI : Stacks.Ample.IsInvertibleModule _ ((modulePullback Z.ι.toLRSHom.toShHom).obj N) :=
    Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj _ _
  refine (Stacks.RelativeVeryAmple.isAmple_congr _ _ ?_).mp h1
  exact (Scheme.Modules.pullbackComp (f.isoImage Z).hom (f ''ᵁ Z).ι).app M ≪≫
    (Scheme.Modules.pullbackCongr (f.isoImage_hom_ι Z)).app M ≪≫
    ((Scheme.Modules.pullbackComp Z.ι f).app M).symm ≪≫
    ((Scheme.Modules.pullback Z.ι).mapIso e).symm

end AlgebraicGeometry.Scheme.Hom
