module

public import MMP.AlgebraicGeometry.Intersection.OneCyclePushforward
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.Relative
public import StacksFrontier.AlgebraicGeometry.InvertibleOnClosedCover.Basic

/-!
# Pull-backs of invertible sheaves have degree zero on contracted curves

Let `π : X ⟶ U` be a morphism of schemes, `X` a `k`-scheme, and `N` an invertible sheaf on `U`.
If `π` contracts the proper curve `C ⊆ X` to a point `u`, then `C` maps into an open
neighbourhood of `u` on which `N` is trivial, so `(π^* N)|_C` is trivial and `deg_C (π^* N) = 0`.
Consequently a Cartier divisor `L` on a normal `X` with `𝒪_X(L) ≅ π^* N` has degree zero on every
proper curve contracted by `π`.

## Main results

* `MMP.Mori.Divisor.degreeOn_eq_zero_of_iso_pullback`: if `𝒪_X(L) ≅ π^* N` for an invertible
  sheaf `N` on `U`, then `(L · C) = 0` for every proper curve `C` contracted by `π`.

## Implementation notes

Unlike `MMP.Mori.ProperCurve.degree_pullback_eq_zero_of_isContractedBy`, which goes through the
projection formula and so needs `U` separated and locally of finite type over `k`, the argument
here is local on `U`: no hypothesis on `U` or on `π` is needed.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

variable {k : Type u} [Field k] {X U : Scheme.{u}} {sX : X ⟶ Spec (.of k)}

/-- A proper curve contracted by an arbitrary morphism `g : X ⟶ Y` has degree zero against the
pull-back of an invertible sheaf on `Y`: the curve maps into a trivialising open of the sheaf.
This is `MMP.Mori.ProperCurve.degree_pullback_eq_zero_of_isContractedBy` without any hypothesis
on `Y`. -/
private theorem ProperCurve.degree_pullback_eq_zero_of_isContractedBy' {Y : Scheme.{u}}
    (g : X ⟶ Y) (C : ProperCurve sX) (hC : C.IsContractedBy g) (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] :
    C.degree k ((Scheme.Modules.pullback g).obj L) = 0 := by
  obtain ⟨V, hzV, ⟨e⟩⟩ := (isInvertible_iff_exists_restrict_iso_unit Y L).mp ‹_› (g C.point)
  have hr : Set.range (C.ι ≫ g) ⊆ Set.range V.ι := by
    rintro _ ⟨c, rfl⟩
    rw [Scheme.Opens.range_ι]
    change g (C.ι c) ∈ V
    rwa [hC _ (C.range_ι ▸ ⟨c, rfl⟩)]
  set ψ := IsOpenImmersion.lift V.ι (C.ι ≫ g) hr
  have hψ : ψ ≫ V.ι = C.ι ≫ g := IsOpenImmersion.lift_fac _ _ _
  let e' : (Scheme.Modules.pullback C.ι).obj ((Scheme.Modules.pullback g).obj L) ≅
      SheafOfModules.unit C.scheme.ringCatSheaf :=
    (Scheme.Modules.pullbackComp C.ι g).app L ≪≫ (Scheme.Modules.pullbackCongr hψ.symm).app L ≪≫
      ((Scheme.Modules.pullbackComp ψ V.ι).app L).symm ≪≫
      (Scheme.Modules.pullback ψ).mapIso
        (((Scheme.Modules.restrictFunctorIsoPullback V.ι).app L).symm ≪≫ e) ≪≫
      Scheme.Modules.pullbackUnitIso ψ
  change invertibleCurveDegree k (C.ι ≫ sX) C.dim_le _ = 0
  rw [invertibleCurveDegree_eq_of_iso k _ _ e']
  exact sub_self _

/-- A Cartier divisor `L` with `𝒪_X(L) ≅ π^* N` for an invertible sheaf `N` on `U` has degree
zero on every proper curve contracted by `π : X ⟶ U`. -/
theorem Divisor.degreeOn_eq_zero_of_iso_pullback [QuasiCompact sX] [IsLocallyNoetherian X]
    [IsNormal X] {π : X ⟶ U} {L : Divisor X} (hL : L.IsCartier) (N : U.Modules)
    [SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.2 N]
    (e : L.divisorialSheaf ≅ (Scheme.Modules.pullback π).obj N) (C : ProperCurve sX)
    (hC : C.IsContractedBy π) : L.degreeOn k sX C.ι C.dim_le hL = 0 := by
  have := QuasiCompact.compactSpace_of_compactSpace sX
  have := hL.isInvertibleModule_divisorialSheaf
  rw [Divisor.degreeOn, degreeOn_eq_of_iso k sX C.ι C.dim_le e]
  exact C.degree_pullback_eq_zero_of_isContractedBy' π hC N

end MMP.Mori
