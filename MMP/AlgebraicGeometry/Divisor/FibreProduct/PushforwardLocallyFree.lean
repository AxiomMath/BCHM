module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.HorizontalEffectivityGenericFibre
public import MMP.AlgebraicGeometry.ProjectiveBundle.VectorBundles
import all MMP.AlgebraicGeometry.Positivity.BigBirationalTransform

/-!
# The push-forward of a divisorial sheaf to the base field

Let `κ` be a field, `Z` a locally noetherian normal scheme with a proper morphism `g : Z ⟶ Spec κ`,
and `N` a Cartier divisor on `Z`. Then `H = H⁰(Z, 𝒪_Z(N))` is a finite-dimensional `κ`-vector
space, and the push-forward `g_* 𝒪_Z(N)` is isomorphic to the quasi-coherent sheaf `H~` on
`Spec κ` associated to `H`. In particular `g_* 𝒪_Z(N)` is free of rank `dim_κ H`, hence locally
free of finite constant rank.

## Main results

* `Mori.Divisor.pushforward_divisorialSheaf_isLocallyFreeOfRank_finrank`: `H` is
  finite-dimensional, and `g_* 𝒪_Z(N)` is isomorphic to `H~`, free of rank `dim_κ H`, and locally
  free of rank `dim_κ H`.

## Implementation notes

* `H` is `Mori.Divisor.divisorialSubmodule N ⊤`, a `κ`-vector space through
  `Mori.scalarsToGlobalSections κ g`.
* In [Ambro2004], §2, the scheme `Z` is integral. Here `Z` is only assumed locally noetherian and
  normal, the hypotheses of `Mori.Divisor.divisorialSheaf`; integrality is not used.
* Local freeness of finite constant rank is expressed by
  `Intersection.Scheme.Modules.IsLocallyFreeOfRank`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.Divisor

/-- A module isomorphic to a free module of rank `n` is locally free of rank `n`. -/
private theorem isLocallyFreeOfRank_of_iso_free {X : Scheme.{u}} (P : X.Modules) (n : ℕ)
    (e : P ≅ SheafOfModules.free (ULift.{u} (Fin n))) :
    Intersection.Scheme.Modules.IsLocallyFreeOfRank P n := fun _ =>
  ⟨⊤, trivial, ⟨(Scheme.Modules.restrictFunctor (⊤ : X.Opens).ι).mapIso e ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback (⊤ : X.Opens).ι).app _ ≪≫
    SheafOfModules.pullbackObjFreeIso _ _⟩⟩

/-- **The push-forward of `𝒪_Z(N)` to the base field.** Let `g : Z ⟶ Spec κ` be proper, with `Z`
locally noetherian and normal, and `N` a Cartier divisor on `Z`. Then `H = H⁰(Z, 𝒪_Z(N))` is
finite-dimensional over `κ`, `g_* 𝒪_Z(N)` is isomorphic to the sheaf `H~` associated to `H`,
and it is free, in particular locally free, of rank `dim_κ H`. -/
@[mmp "lem_msp_power_rank_one_product_pushforward_free"]
public theorem pushforward_divisorialSheaf_isLocallyFreeOfRank_finrank
    {κ : Type u} [Field κ] {Z : Scheme.{u}} [IsLocallyNoetherian Z] [IsNormal Z]
    (g : Z ⟶ Spec (.of κ)) [IsProper g] (N : Divisor Z) (hN : N.IsCartier) :
    letI : Module κ (N.divisorialSubmodule ⊤) :=
      Module.compHom _ (scalarsToGlobalSections κ g)
    FiniteDimensional κ (N.divisorialSubmodule ⊤) ∧
      Nonempty ((Scheme.Modules.pushforward g).obj N.divisorialSheaf ≅
        tilde (ModuleCat.of κ (N.divisorialSubmodule ⊤))) ∧
      Nonempty ((Scheme.Modules.pushforward g).obj N.divisorialSheaf ≅
        SheafOfModules.free (ULift.{u} (Fin (Module.finrank κ (N.divisorialSubmodule ⊤))))) ∧
      Intersection.Scheme.Modules.IsLocallyFreeOfRank
        ((Scheme.Modules.pushforward g).obj N.divisorialSheaf)
        (Module.finrank κ (N.divisorialSubmodule ⊤)) := by
  letI : Module κ (N.divisorialSubmodule ⊤) :=
      Module.compHom _ (scalarsToGlobalSections κ g)
  have hfd : FiniteDimensional κ (N.divisorialSubmodule ⊤) :=
    MMP.Fourfold.finiteDimensional_sections g N hN
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace g
  have hinv := hN.isInvertibleModule_divisorialSheaf
  have h1 : (N.divisorialSheaf).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible Z _ _ hinv
  have h2 : ((Scheme.Modules.pushforward g).obj N.divisorialSheaf).IsCoherent :=
    ProperCoherenceWitness.isCoherent_pushforward g N.divisorialSheaf
  haveI : ((Scheme.Modules.pushforward g).obj N.divisorialSheaf).IsQuasicoherent :=
    inferInstance
  let e0 : ModuleCat.of κ (N.divisorialSubmodule ⊤) ≅
      (modulesSpecToSheaf.obj ((Scheme.Modules.pushforward g).obj
        N.divisorialSheaf)).presheaf.obj (Opposite.op ⊤) :=
    LinearEquiv.toModuleIso (LinearEquiv.refl κ _)
  let e1 : (Scheme.Modules.pushforward g).obj N.divisorialSheaf ≅
      tilde (ModuleCat.of κ (N.divisorialSubmodule ⊤)) :=
    (asIso (Scheme.Modules.fromTildeΓ
      ((Scheme.Modules.pushforward g).obj N.divisorialSheaf))).symm ≪≫
      ((tilde.functor (CommRingCat.of κ)).mapIso e0.symm)
  let b := (Module.finBasis κ (N.divisorialSubmodule ⊤)).reindex Equiv.ulift.symm
  let e2 : tilde (ModuleCat.of κ (N.divisorialSubmodule ⊤)) ≅
      SheafOfModules.free (ULift.{u} (Fin (Module.finrank κ (N.divisorialSubmodule ⊤)))) :=
    (tilde.functor (CommRingCat.of κ)).mapIso (LinearEquiv.toModuleIso b.repr) ≪≫
      tildeFinsupp _
  exact ⟨hfd, ⟨e1⟩, ⟨e1 ≪≫ e2⟩, isLocallyFreeOfRank_of_iso_free _ _ (e1 ≪≫ e2)⟩

end MMP.Mori.Divisor
