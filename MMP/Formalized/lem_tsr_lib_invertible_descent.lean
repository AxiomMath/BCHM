module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Vanishing.KltRationalSingularities

/-!
# Invertibility descends along étale morphisms

For an étale morphism of schemes `g : Y' ⟶ Y` and a quasi-coherent `𝒪_Y`-module `F` with `g^* F`
invertible, `F` is invertible over every open subscheme `U` of `Y` contained in the image of `g`.
Étale morphisms are open maps, so the image of `g` is open and `F` is invertible over it.

For an open `U` contained in the image of `g`, the restriction `g ∣_ U` is surjective and étale,
hence a one-member fpqc covering of `U`. The pullback of `F|_U` along `g ∣_ U` is a restriction of
`g^* F`, hence finite locally free of rank one. Finite local freeness of a quasi-coherent module
descends along fpqc coverings, and the rank of `F|_U` at a point `u` equals the rank of
`(g ∣_ U)^* (F|_U)` at any point over `u`, namely one. The invertible modules are exactly the
finite locally free modules of rank one.

## Main results

* `isInvertibleModule_restrict_of_etale`: if the pullback of a quasi-coherent module along an étale
  morphism is invertible, then the restriction of the module to every open subscheme contained in
  the image of the morphism is invertible.

## Implementation notes

`isInvertibleModule_restrict_of_etale` holds for arbitrary schemes and any quasi-coherent module,
with no finiteness hypothesis on the schemes and no coherence hypothesis on the module. Asserting
that `F` is invertible over every open subscheme contained in the image of `g` is equivalent to
asserting that `F` is invertible over the image of `g`, because invertibility is stable under
restriction to opens.

## References

* [Stacks Project, Tag 05B2](https://stacks.math.columbia.edu/tag/05B2)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Descent of invertibility along an étale morphism.** If `g : Y' ⟶ Y` is étale and `F` is a
quasi-coherent `𝒪_Y`-module with `g^* F` invertible, then the restriction of `F` to any open `U`
contained in the image of `g` is invertible. -/
@[mmp "lem_tsr_lib_invertible_descent"]
public theorem isInvertibleModule_restrict_of_etale {Y' Y : Scheme.{u}} (g : Y' ⟶ Y) [Etale g]
    (F : Y.Modules) [F.IsQuasicoherent]
    [hF : Stacks.Ample.IsInvertibleModule Y' ((Scheme.Modules.pullback g).obj F)]
    (U : Y.Opens) (hU : (U : Set Y) ⊆ Set.range g) :
    Stacks.Ample.IsInvertibleModule U (F.restrict U.ι) := by
  have hsurj : Surjective (g ∣_ U) := by
    refine ⟨fun y => ?_⟩
    obtain ⟨x, hx⟩ := hU y.2
    exact ⟨⟨x, show g x ∈ U from hx ▸ y.2⟩,
      Subtype.ext ((morphismRestrict_base_coe g U _).trans hx)⟩
  -- Restriction to an open commutes with pullback.
  have restrictPullback : ∀ {A B : Scheme.{u}} (f : A ⟶ B) (W : B.Opens) (M : B.Modules),
      Nonempty (((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ W).ι ≅
        (Scheme.Modules.pullback (f ∣_ W)).obj (M.restrict W.ι)) := fun f W M =>
    ⟨(Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ W).ι).app _ ≪≫
      (Scheme.Modules.pullbackComp (f ⁻¹ᵁ W).ι f).app M ≪≫
      (Scheme.Modules.pullbackCongr (morphismRestrict_ι f W).symm).app M ≪≫
      ((Scheme.Modules.pullbackComp (f ∣_ W) W.ι).app M).symm ≪≫
      (Scheme.Modules.pullback (f ∣_ W)).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app M).symm⟩
  set h := g ∣_ U
  set M := F.restrict U.ι
  have hrk : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback g).obj F) 1 :=
    Stacks.ModuleDescent.isFiniteLocallyFreeOfRank_one_of_isInvertible _ _ hF
  -- The pullback of `F|_U` along `h` has rank one.
  have hG : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback h).obj M) 1 :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso
      (restrictPullback g U F).some
      ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ 1).mp
        (((Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ 1).mpr hrk).restrict (g ⁻¹ᵁ U).ι))
  -- `h` is an fpqc covering of `U`, so `F|_U` is finite locally free.
  let 𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage U :=
    Scheme.Hom.cover (P := @Etale) h inferInstance
  let 𝒱 : Scheme.Cover.{u} Scheme.fpqcPrecoverage U :=
    { I₀ := 𝒰.I₀
      X := 𝒰.X
      f := 𝒰.f
      mem₀ := Scheme.etalePrecoverage_le_fpqcPrecoverage _ 𝒰.mem₀ }
  have hfl : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} M :=
    isFiniteLocallyFree_of_pullback_fpqcCover M 𝒱 fun _ => by
      letI := hG
      exact AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
        ((Scheme.Modules.pullback h).obj M) 1
  have hfree : ∀ {T : Scheme.{u}} (n : ℕ) (t : T),
      Scheme.Modules.fiberRank
        (SheafOfModules.free (R := T.ringCatSheaf) (ULift.{u} (Fin n))) t = n :=
    fun {T} n t =>
      have := SheafOfModules.isFiniteLocallyFreeOfRank_free.{u} (R := T.ringCatSheaf) n
      Scheme.Modules.fiberRank_eq_of_isFiniteLocallyFreeOfRank _ n t
  -- The rank of `F|_U` at `u` is the rank of `h^*(F|_U)` at a point over `u`.
  have hrank : ∀ u : U, M.fiberRank u = 1 := by
    intro u
    obtain ⟨W, huW, I, hI, ⟨ε⟩⟩ := (Scheme.Modules.isFiniteLocallyFree_iff M).mpr hfl u
    let n := Nat.card I
    let ε' : M.restrict W.ι ≅ SheafOfModules.free (ULift.{u} (Fin n)) :=
      ε ≪≫ SheafOfModules.freeFunctor.mapIso
        ((Finite.equivFin I).trans Equiv.ulift.symm).toIso
    obtain ⟨y, hy⟩ := hsurj.surj u
    have hyW : y ∈ h ⁻¹ᵁ W := show h y ∈ W from hy ▸ huW
    have h1 : M.fiberRank u = n :=
      (Stacks.FiniteLocallyFree.Reduced.fiberRank_restrict W.ι M ⟨u, huW⟩).symm.trans
        ((Scheme.Modules.fiberRank_eq_of_iso ε' _).trans (hfree n _))
    have h2 : ((Scheme.Modules.pullback h).obj M).fiberRank y = n :=
      (Stacks.FiniteLocallyFree.Reduced.fiberRank_restrict (h ⁻¹ᵁ W).ι
        ((Scheme.Modules.pullback h).obj M) ⟨y, hyW⟩).symm.trans
        ((Scheme.Modules.fiberRank_eq_of_iso ((restrictPullback h W M).some ≪≫
          (Scheme.Modules.pullback (h ∣_ W)).mapIso ε' ≪≫
          Scheme.Modules.pullbackFreeIso _ _) _).trans (hfree n _))
    have h3 := Scheme.Modules.fiberRank_eq_of_isFiniteLocallyFreeOfRank _ 1 y (h := hG)
    omega
  exact Stacks.ModuleDescent.isInvertible_of_isFiniteLocallyFreeOfRank_one _ _
    (Scheme.Modules.isFiniteLocallyFreeOfRank_of_forall_fiberRank_eq M 1 hrank)

end MMP
