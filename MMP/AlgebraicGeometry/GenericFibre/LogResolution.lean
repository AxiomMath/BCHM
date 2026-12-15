module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.RestrictAlongDominant
public import MMP.AlgebraicGeometry.GenericFibre.GeometricGenericFibre
public import MMP.AlgebraicGeometry.GenericFibre.SteinField
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.GenericFibre.SteinFieldFinite
public import MMP.AlgebraicGeometry.GenericFibre.SteinFieldBirational
import MMP.AlgebraicGeometry.Singularities.NormalBoundarySurfaceModel

/-!
# Log resolutions restrict to log resolutions of the geometric generic fibre

Let `π : X ⟶ U` be a proper dominant morphism from a normal variety over a field `k` of
characteristic zero to an integral scheme with generic point `η`, let `j : X_η ⟶ X` be its generic
fibre, `K'` its Stein field and `ι : K' → L` a ring homomorphism into a field. Let
`Y = X_η ×_{K', ι} Spec L` be the geometric generic fibre, with projection `q : Y ⟶ X_η`. Let `Δ`
be a boundary on `X` and `f : X' ⟶ X` a projective log resolution of `(X, Δ)`. Write
`f_η : X'_η ⟶ X_η` for the base change of `f` to the generic fibres, `K''` for the Stein field of
`π ∘ f`, and let `ι' : K'' → L` satisfy `ι' ∘ f_η^* = ι`. Then the morphism
`f_Y = f_η × id : Y' ⟶ Y` from the geometric generic fibre `Y'` of `π ∘ f` along `ι'` is a
projective log resolution of `(Y, Δ_Y)`, where `Δ_Y = q^♮ j^♮ Δ`.

## Main results

* `Flips.IsLogResolution.geometricGenericFibre`: the base change `f_Y` of a projective log
  resolution `f` of `(X, Δ)` is a projective log resolution of `(Y, Δ_Y)`.

## Implementation notes

In [BCHM], `π` is a surjective projective morphism of normal projective varieties over `ℂ`,
`L = ℂ` and `ℂ` is algebraic over `ι(K')`. Here `X` is a normal variety over a field `k` of
characteristic zero (this is part of the log resolution hypothesis), `U` is an integral scheme,
`π` is dominant, universally closed and locally of finite type, and `L` is a field algebraic over
the image `ι(K')`. The corresponding condition for `ι'` follows, since `ι = ι' ∘ f_η^*` gives
`ι(K') ⊆ ι'(K'')`.

The base change `f_η` and the morphism `f_Y` are taken as morphisms together with the equations
that determine them by the universal property of the fibre product: `f_η` commutes with the
projections to `X` (through `f`) and to `Spec κ(η)`, and `f_Y` commutes with the projections to the
generic fibres (through `f_η`) and to `Spec L`. Such an `f_Y` exists because `ι' ∘ f_η^* = ι`,
where `f_η^*` is the map `appTop` of `f_η` on global sections. The restriction `Δ_Y` is
`Mori.DivisorWithCoeffs.restrictAlong` along `π.fiberι η` and then along `pullback.fst`. The facts
that the generic fibres `X_η`, `X'_η` and the geometric generic fibres `Y`, `Y'` are normal
integral Noetherian schemes, with dominant projections `j`, `j'`, `q`, `q'`, are taken as instance
hypotheses, each of which holds in this setting; they are the hypotheses under which
`Flips.IsRCartierPullback.restrictAlong_geometricGenericFibre` compares divisors on `Y` and `Y'`.
The field `L` has characteristic zero, as `ℂ` does in [BCHM] (this also follows from `L` being
algebraic over `ι(K')`, which contains `k`). A projective log resolution is a log resolution
`Flips.IsLogResolution` which is a projective morphism `AlgebraicGeometry.IsProjectiveMorphism`.

The proof does not pass through the generic fibre `X'_η` and field change over `K'`, as [BCHM]
does. Since the Stein field does not change under the birational modification `f`
(`Scheme.Hom.isIso_appTop_pullbackMap_fiber_genericPoint`), the square `Y' ⟶ X'`, `Y' ⟶ Y`, `f`,
`Y ⟶ X` is cartesian. The morphism `Y ⟶ X` is flat, being a composite of the base change `j` of
`Spec κ(η) ⟶ U` and of `q`, a base change of `Spec L ⟶ Spec K'`. It is formally unramified, since
`Spec κ(η) ⟶ U` is a monomorphism and `L` is a separable algebraic extension of `K'`, as `L` is
algebraic over `ι(K')` in characteristic zero. A log resolution then base changes along such a
morphism to a log resolution of the flat pull-back of the boundary: the local rings of the base
change are regular, flat and unramified over those of the smooth variety `X'`, and the pull-back of
the snc divisor is snc, with codimensions of points preserved. The coefficients of the flat
pull-back are those of the restriction `Mori.DivisorWithCoeffs.restrictAlong` along `q` and then
`j`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

public section

universe u

namespace Proof_lem_bfd_geometric_generic_fibre_log_resolution

open MMP MMP.Flips
open MMP.Mori hiding IsLogResolution
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open Proof_lem_mmp_normal_boundary_codimension_two_surface_model (coheight_map_eq)

/-- The square of geometric generic fibres over a birational base change of generic fibres is
cartesian when the induced map of Stein fields is an isomorphism. -/
private theorem isPullback_geometricGenericFibre_of_isIso {F F' : Scheme.{u}} {L : Type u}
    [CommRing L] (fη : F' ⟶ F) [IsIso fη.appTop] (ι : Γ(F, ⊤) →+* L) (ι' : Γ(F', ⊤) →+* L)
    (hι : ι'.comp fη.appTop.hom = ι)
    (fY : pullback F'.toSpecΓ (Spec.map (CommRingCat.ofHom ι')) ⟶
      pullback F.toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
    (hfY₁ : fY ≫ pullback.fst F.toSpecΓ (Spec.map (CommRingCat.ofHom ι)) =
      pullback.fst F'.toSpecΓ (Spec.map (CommRingCat.ofHom ι')) ≫ fη)
    (hfY₂ : fY ≫ pullback.snd F.toSpecΓ (Spec.map (CommRingCat.ofHom ι)) =
      pullback.snd F'.toSpecΓ (Spec.map (CommRingCat.ofHom ι'))) :
    IsPullback (pullback.fst F'.toSpecΓ (Spec.map (CommRingCat.ofHom ι'))) fY fη
      (pullback.fst F.toSpecΓ (Spec.map (CommRingCat.ofHom ι))) := by
  have h1 : fη ≫ F.toSpecΓ = F'.toSpecΓ ≫ Spec.map fη.appTop :=
    Scheme.toSpecΓ_naturality fη
  have h2 : Spec.map (CommRingCat.ofHom ι) =
      Spec.map (CommRingCat.ofHom ι') ≫ Spec.map fη.appTop := by
    rw [← Spec.map_comp]
    congr 1
    ext x
    simp [← hι]
  have pb : IsPullback (pullback.fst F'.toSpecΓ (Spec.map (CommRingCat.ofHom ι')))
      (pullback.snd F'.toSpecΓ (Spec.map (CommRingCat.ofHom ι')))
      (fη ≫ F.toSpecΓ) (Spec.map (CommRingCat.ofHom ι)) := by
    rw [h1, h2]
    exact IsPullback.of_isLimit (pullbackIsPullbackOfCompMono F'.toSpecΓ
      (Spec.map (CommRingCat.ofHom ι')) (Spec.map fη.appTop))
  have pb2 := IsPullback.of_hasPullback F.toSpecΓ (Spec.map (CommRingCat.ofHom ι))
  refine IsPullback.of_bot (v₂₁ := pullback.snd _ _) (v₂₂ := F.toSpecΓ) ?_ hfY₁.symm pb2
  rw [hfY₂]
  exact pb

/-- The square of generic fibres of a morphism and its composite with `f` is cartesian over `f`. -/
private theorem isPullback_fiber_of_comp {X X' U : Scheme.{u}} (π : X ⟶ U) (f : X' ⟶ X) (y : U)
    (fη : (f ≫ π).fiber y ⟶ π.fiber y)
    (hfη₁ : fη ≫ π.fiberι y = (f ≫ π).fiberι y ≫ f)
    (hfη₂ : fη ≫ π.fiberToSpecResidueField y = (f ≫ π).fiberToSpecResidueField y) :
    IsPullback ((f ≫ π).fiberι y) fη f (π.fiberι y) := by
  refine IsPullback.of_bot (v₂₁ := π.fiberToSpecResidueField y) (v₂₂ := π) ?_ hfη₁.symm
    (IsPullback.of_hasPullback π (U.fromSpecResidueField y))
  rw [hfη₂]
  exact IsPullback.of_hasPullback (f ≫ π) (U.fromSpecResidueField y)

/-- The residue map at a point with field stalk is an isomorphism, so `Spec κ(s) ⟶ S` is flat. -/
private theorem flat_fromSpecResidueField_of_isField {S : Scheme.{u}} (s : S)
    (hs : IsField (S.presheaf.stalk s)) : Flat (S.fromSpecResidueField s) := by
  have hbij : Function.Bijective (S.residue s).hom := by
    refine ⟨?_, IsLocalRing.residue_surjective⟩
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : a ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk s) :=
      (IsLocalRing.residue_eq_zero_iff a).mp ha
    rwa [(IsLocalRing.isField_iff_maximalIdeal_eq).mp hs] at this
  have : IsIso (S.residue s) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have := flat_fromSpecStalk S s
  dsimp only [Scheme.fromSpecResidueField]
  infer_instance

/-- `Spec L ⟶ Spec K` is flat and formally unramified for an algebraic extension `L` of a field
`K` of characteristic zero, through a ring homomorphism `ι`. -/
private theorem flat_and_formallyUnramified_spec_map {K L : Type u} [Field K] [Field L]
    [CharZero L] (ι : K →+* L) (hL : Algebra.IsAlgebraic ι.range L) :
    Flat (Spec.map (CommRingCat.ofHom ι)) ∧
      FormallyUnramified (Spec.map (CommRingCat.ofHom ι)) := by
  letI : Algebra K L := ι.toAlgebra
  letI : Algebra K ι.range := (ι.rangeRestrict).toAlgebra
  haveI : IsScalarTower K ι.range L := IsScalarTower.of_algebraMap_eq fun x => rfl
  haveI : Algebra.IsAlgebraic K ι.range := ⟨fun y => by
    obtain ⟨x, rfl⟩ := ι.rangeRestrict_surjective y
    exact isAlgebraic_algebraMap x⟩
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.trans K ι.range L
  haveI : CharZero K := (RingHom.charZero_iff ι.injective).mpr ‹CharZero L›
  haveI : Algebra.IsSeparable K L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  refine ⟨?_, ?_⟩
  · rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact (inferInstance : Module.Flat K L)
  · rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified)]
    haveI := Algebra.FormallyEtale.of_isSeparable K L
    exact (inferInstance : Algebra.FormallyUnramified K L)

private theorem toSpecΓ_comp_spec_map {X : Scheme.{u}} {R : CommRingCat.{u}} (g : X ⟶ Spec R) :
    X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop) = g := by
  have h := Scheme.toSpecΓ_naturality g
  rw [← SpecMap_ΓSpecIso_hom] at h
  rw [Spec.map_comp, ← Category.assoc, ← h]
  simp [← Spec.map_comp]

/-- The generic fibre of a morphism locally of finite type over a separated scheme over `k` is
locally of finite type, separated and quasi-compact over its Stein field. -/
private theorem fiber_toSpecΓ_props {k : Type u} [Field k] {X U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral U] [IsSeparated sX] (π : X ⟶ U) [LocallyOfFiniteType π]
    [CompactSpace (π.fiber (genericPoint U))] :
    LocallyOfFiniteType (π.fiber (genericPoint U)).toSpecΓ ∧
      IsSeparated (π.fiber (genericPoint U)).toSpecΓ ∧
      QuasiCompact (π.fiber (genericPoint U)).toSpecΓ := by
  refine ⟨?_, ?_, ?_⟩
  · have hcomp := toSpecΓ_comp_spec_map (π.fiberToSpecResidueField (genericPoint U))
    haveI : LocallyOfFiniteType (π.fiberToSpecResidueField (genericPoint U)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFiniteType)
        (IsPullback.of_hasPullback π (U.fromSpecResidueField (genericPoint U))).flip.flip ‹_›
    haveI : LocallyOfFiniteType ((π.fiber (genericPoint U)).toSpecΓ ≫
        Spec.map ((Scheme.ΓSpecIso (U.residueField (genericPoint U))).inv ≫
          (π.fiberToSpecResidueField (genericPoint U)).appTop)) := by
      rw [hcomp]; exact this
    exact locallyOfFiniteType_of_comp (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map ((Scheme.ΓSpecIso (U.residueField (genericPoint U))).inv ≫
          (π.fiberToSpecResidueField (genericPoint U)).appTop))
  · have hcomp := toSpecΓ_comp_spec_map (π.fiberι (genericPoint U) ≫ sX)
    haveI : IsSeparated (π.fiberι (genericPoint U)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsSeparated)
        (IsPullback.of_hasPullback π (U.fromSpecResidueField (genericPoint U))).flip
        inferInstance
    haveI : IsSeparated ((π.fiber (genericPoint U)).toSpecΓ ≫
        Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫
          (π.fiberι (genericPoint U) ≫ sX).appTop)) := by
      rw [hcomp]; infer_instance
    exact IsSeparated.of_comp (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫
          (π.fiberι (genericPoint U) ≫ sX).appTop))
  · exact (quasiCompact_iff_compactSpace _).mpr ‹_›

open scoped Classical in
private theorem coeff_restrictAlong_apply {X Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    [IrreducibleSpace X] (f : X ⟶ Y) [IsDominant f] (D : Mori.DivisorWithCoeffs ℝ Y)
    (Q : Mori.PrimeDivisor X) :
    (Mori.DivisorWithCoeffs.restrictAlong f D).coeff Q =
      if hQ : Order.coheight (f Q.genericPoint) = 1 then
        D.coeff (AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hQ) else 0 := by
  simp [Mori.DivisorWithCoeffs.restrictAlong, Mori.DivisorWithCoeffs.coeff,
    Finsupp.ofSupportFinite_coe]

/-- The coefficient of a composite of restrictions along a flat unramified dominant morphism
`j` and a dominant morphism `q`, at a prime divisor lying over a prime divisor. -/
private theorem coeff_restrictAlong_restrictAlong_eq {X Y Z : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] [IrreducibleSpace X]
    [TopologicalSpace.NoetherianSpace Y] [IrreducibleSpace Y]
    [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
    (q : X ⟶ Y) [IsDominant q] (j : Y ⟶ Z) [IsDominant j] [Flat j] [FormallyUnramified j]
    (hchar : ∀ z : Z, CharZero (ResidueField (Z.presheaf.stalk z)))
    (D : Mori.DivisorWithCoeffs ℝ Z) (Q : Mori.PrimeDivisor X) (Γ : Mori.PrimeDivisor Z)
    (h : j (q Q.genericPoint) = Γ.genericPoint) :
    (Mori.DivisorWithCoeffs.restrictAlong q (Mori.DivisorWithCoeffs.restrictAlong j D)).coeff Q =
      D.coeff Γ := by
  haveI := hchar (j (q Q.genericPoint))
  have hc1 : Order.coheight (q Q.genericPoint) = 1 := by
    rw [← coheight_map_eq j (q Q.genericPoint), h, Γ.coheight_genericPoint]
  rw [coeff_restrictAlong_apply, dif_pos hc1, coeff_restrictAlong_apply]
  have hP := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hc1
  have hc2 : Order.coheight (j (AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hc1).genericPoint)
      = 1 := by
    rw [hP, h, Γ.coheight_genericPoint]
  rw [dif_pos hc2]
  congr 2
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    ((AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hc2).trans
      ((congrArg j hP).trans h))

/-- The coefficient of a composite of restrictions vanishes at a prime divisor not lying over a
prime divisor. -/
private theorem coeff_restrictAlong_restrictAlong_eq_zero {X Y Z : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] [IrreducibleSpace X]
    [TopologicalSpace.NoetherianSpace Y] [IrreducibleSpace Y]
    (q : X ⟶ Y) [IsDominant q] (j : Y ⟶ Z) [IsDominant j]
    (D : Mori.DivisorWithCoeffs ℝ Z) (Q : Mori.PrimeDivisor X)
    (h : ∀ Γ : Mori.PrimeDivisor Z, j (q Q.genericPoint) ≠ Γ.genericPoint) :
    (Mori.DivisorWithCoeffs.restrictAlong q (Mori.DivisorWithCoeffs.restrictAlong j D)).coeff Q =
      0 := by
  rw [coeff_restrictAlong_apply]
  split_ifs with hc1
  · rw [coeff_restrictAlong_apply]
    have hP := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hc1
    rw [dif_neg]
    intro hc2
    exact h (AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hc2)
      ((congrArg j hP).symm.trans
        (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hc2).symm)
  · rfl

/-- A variety of finite type over a field has a natural number as dimension. -/
private theorem exists_nat_topologicalKrullDim {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [CompactSpace X] :
    ∃ n : ℕ, topologicalKrullDim X = n := by
  have h1 := topologicalKrullDim_ne_top_of_locallyOfFiniteType k sX
  induction hd : topologicalKrullDim X using WithBot.recBotCoe with
  | bot =>
    exact ((Order.krullDim_eq_bot_iff.mp hd).false
      (TopologicalSpace.IrreducibleCloseds.closureSingleton (genericPoint X))).elim
  | coe d =>
    lift d to ℕ using fun h => h1 (by rw [hd, h]; rfl)
    exact ⟨d, rfl⟩

/-- The morphism `fη` of generic fibres characterised by its two projections is the map of
pullbacks induced by `f`. -/
private theorem eq_pullbackMap_of_fiber {X X' U : Scheme.{u}} (π : X ⟶ U) (f : X' ⟶ X) (y : U)
    (fη : (f ≫ π).fiber y ⟶ π.fiber y)
    (hfη₁ : fη ≫ π.fiberι y = (f ≫ π).fiberι y ≫ f)
    (hfη₂ : fη ≫ π.fiberToSpecResidueField y = (f ≫ π).fiberToSpecResidueField y) :
    fη = pullback.map (f ≫ π) (U.fromSpecResidueField y) π (U.fromSpecResidueField y) f (𝟙 _)
      (𝟙 _) (by simp) (by simp) := by
  apply pullback.hom_ext
  · show fη ≫ π.fiberι y = _ ≫ π.fiberι y
    rw [hfη₁]
    exact (pullback.lift_fst _ _ _).symm
  · show fη ≫ π.fiberToSpecResidueField y = _ ≫ π.fiberToSpecResidueField y
    rw [hfη₂]
    exact (Category.comp_id _).symm.trans (pullback.lift_snd _ _ _).symm

/-- The residue fields of a scheme over a field of characteristic zero have characteristic zero. -/
private theorem charZero_residueField_stalk {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (x : X) : CharZero (ResidueField (X.presheaf.stalk x)) := by
  letI := stalkAlgebra sX x
  exact charZero_of_injective_algebraMap (algebraMap k _).injective

end Proof_lem_bfd_geometric_generic_fibre_log_resolution

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Proof_lem_bfd_geometric_generic_fibre_log_resolution
open Proof_lem_mmp_normal_boundary_codimension_two_surface_model
  (isLogResolution_of_isPullback_of_flat)

namespace MMP.Flips

/-- Shortcut for the instance search on the generic fibre of `π`, which otherwise times out. -/
local instance (priority := high) irreducibleSpace_of_isIntegral_aux {X : Scheme.{u}}
    [IsIntegral X] : IrreducibleSpace X := irreducibleSpace_of_isIntegral X

/-- **Log resolutions restrict to log resolutions of the geometric generic fibre.** Let
`π : X ⟶ U` be a dominant, universally closed morphism, locally of finite type, to an integral
scheme with generic point `η`, `ι : π.steinField →+* L` a ring homomorphism into a field `L`
algebraic over `ι(K')`, and
`f : X' ⟶ X` a projective log resolution of `(X, Δ)` over a field `k` of characteristic zero. Let
`f_η : X'_η ⟶ X_η` be the base change of `f` and `ι' : (f ≫ π).steinField →+* L` with
`ι' ∘ f_η^* = ι`. Then `f_Y = f_η × id : Y' ⟶ Y` between the geometric generic fibres of `f ≫ π`
along `ι'` and of `π` along `ι` is a projective log resolution of `(Y, q^♮ j^♮ Δ)`, where
`j : X_η ⟶ X` and `q : Y ⟶ X_η` are the projections. -/
@[mmp "lem_bfd_geometric_generic_fibre_log_resolution"]
public theorem IsLogResolution.geometricGenericFibre {k : Type u} [Field k] [CharZero k]
    {X X' U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral U] {π : X ⟶ U} [IsDominant π]
    [UniversallyClosed π] [LocallyOfFiniteType π] {f : X' ⟶ X} {Δ : Mori.RDivisor X}
    (hf : IsLogResolution sX Δ f) (hfp : IsProjectiveMorphism f)
    (fη : (f ≫ π).fiber (genericPoint U) ⟶ π.fiber (genericPoint U))
    (hfη₁ : fη ≫ π.fiberι (genericPoint U) = (f ≫ π).fiberι (genericPoint U) ≫ f)
    (hfη₂ : fη ≫ π.fiberToSpecResidueField (genericPoint U) =
      (f ≫ π).fiberToSpecResidueField (genericPoint U))
    {L : Type u} [Field L] [CharZero L] (ι : π.steinField →+* L)
    (hL : Algebra.IsAlgebraic ι.range L)
    (ι' : (f ≫ π).steinField →+* L) (hι : ι'.comp fη.appTop.hom = ι)
    (fY : (f ≫ π).geometricGenericFibre ι' ⟶ π.geometricGenericFibre ι)
    (hfY₁ : fY ≫ pullback.fst (π.fiber (genericPoint U)).toSpecΓ
        (Spec.map (CommRingCat.ofHom ι)) =
      pullback.fst ((f ≫ π).fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι')) ≫
        fη)
    (hfY₂ : fY ≫ pullback.snd (π.fiber (genericPoint U)).toSpecΓ
        (Spec.map (CommRingCat.ofHom ι)) =
      pullback.snd ((f ≫ π).fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι')))
    [IsIntegral (π.fiber (genericPoint U))] [IsNoetherian (π.fiber (genericPoint U))]
    [IsNormal (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    [IsIntegral ((f ≫ π).fiber (genericPoint U))] [IsNoetherian ((f ≫ π).fiber (genericPoint U))]
    [IsNormal ((f ≫ π).fiber (genericPoint U))] [IsDominant ((f ≫ π).fiberι (genericPoint U))]
    [TopologicalSpace.NoetherianSpace (π.geometricGenericFibre ι)]
    [IsIntegral (π.geometricGenericFibre ι)]
    [IsLocallyNoetherian (π.geometricGenericFibre ι)] [IsNormal (π.geometricGenericFibre ι)]
    [IsDominant (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι)))]
    [TopologicalSpace.NoetherianSpace ((f ≫ π).geometricGenericFibre ι')]
    [IsIntegral ((f ≫ π).geometricGenericFibre ι')]
    [IsLocallyNoetherian ((f ≫ π).geometricGenericFibre ι')]
    [IsNormal ((f ≫ π).geometricGenericFibre ι')]
    [IsDominant (pullback.fst ((f ≫ π).fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι')))] :
    IsLogResolution (pullback.snd _ _ : π.geometricGenericFibre ι ⟶ Spec (.of L))
        (Mori.DivisorWithCoeffs.restrictAlong
          (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
          (Mori.DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) Δ))
        fY ∧ IsProjectiveMorphism fY := by
  classical
  have hf' := hf
  obtain ⟨hΔ, hX'var, hX'sm, hfpr, hfbir, -⟩ := hf'
  have hXn : Mori.IsNormalVariety k sX := hΔ.isNormalVariety
  haveI : IsIntegral X := hXn.1.toIsIntegral
  haveI : IsNormal X := hXn.2
  haveI : LocallyOfFiniteType sX := hXn.1.toLocallyOfFiniteType
  haveI : IsSeparated sX := hXn.1.toIsSeparated
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : CompactSpace X := by
    haveI : QuasiCompact sX := hXn.1.toQuasiCompact
    exact (quasiCompact_iff_compactSpace sX).mp inferInstance
  haveI : IsIntegral X' := hX'var.toIsIntegral
  haveI : IsProper f := hfpr
  haveI : IsDominant f := hfbir.isDominant
  have hK := MMP.Scheme.Hom.isField_steinField_and_finite π
  letI : Field π.steinField := hK.1.toField
  have hfηeq := eq_pullbackMap_of_fiber π f (genericPoint U) fη hfη₁ hfη₂
  haveI hiso : IsIso fη.appTop := by
    rw [hfηeq]
    exact MMP.Scheme.Hom.isIso_appTop_pullbackMap_fiber_genericPoint π f hfbir
  haveI hfl0 : Flat (U.fromSpecResidueField (genericPoint U)) :=
    flat_fromSpecResidueField_of_isField _ (Field.toIsField _)
  haveI hjflat : Flat (π.fiberι (genericPoint U)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat)
      (IsPullback.of_hasPullback π (U.fromSpecResidueField (genericPoint U))).flip inferInstance
  haveI hjunr : FormallyUnramified (π.fiberι (genericPoint U)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @FormallyUnramified)
      (IsPullback.of_hasPullback π (U.fromSpecResidueField (genericPoint U))).flip inferInstance
  obtain ⟨hfl2, hun2⟩ := flat_and_formallyUnramified_spec_map ι hL
  haveI hqflat : Flat (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι))) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat)
      (IsPullback.of_hasPullback _ _).flip hfl2
  haveI hqunr : FormallyUnramified (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι))) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @FormallyUnramified)
      (IsPullback.of_hasPullback _ _).flip hun2
  obtain ⟨hlft, hsep, hqc⟩ := fiber_toSpecΓ_props (sX := sX) π
  haveI hY1 : LocallyOfFiniteType (pullback.snd (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι))) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFiniteType)
      (IsPullback.of_hasPullback _ _) hlft
  haveI hY2 : IsSeparated (pullback.snd (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι))) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsSeparated)
      (IsPullback.of_hasPullback _ _) hsep
  haveI hY3 : QuasiCompact (pullback.snd (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι))) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact)
      (IsPullback.of_hasPullback _ _) hqc
  have hYvar : Mori.IsVariety L (pullback.snd (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι))) :=
    (Mori.isVariety_iff _ _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hYn : Mori.IsNormalVariety L (pullback.snd (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι))) := ⟨hYvar, inferInstance⟩
  haveI : CompactSpace (π.geometricGenericFibre ι) := inferInstance
  obtain ⟨d, hd⟩ := exists_nat_topologicalKrullDim sX
  obtain ⟨d', hd'⟩ := exists_nat_topologicalKrullDim (pullback.snd
    (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
  have hsq := (isPullback_geometricGenericFibre_of_isIso fη ι ι' hι fY hfY₁ hfY₂).paste_horiz
    (isPullback_fiber_of_comp π f (genericPoint U) fη hfη₁ hfη₂)
  have hchar := charZero_residueField_stalk sX
  haveI hcunr : FormallyUnramified (pullback.fst (π.fiber (genericPoint U)).toSpecΓ
      (Spec.map (CommRingCat.ofHom ι)) ≫ π.fiberι (genericPoint U)) :=
    MorphismProperty.comp_mem (W := @FormallyUnramified) _ _ hqunr hjunr
  have key := isLogResolution_of_isPullback_of_flat sX
    (pullback.snd (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
    (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)) ≫
      π.fiberι (genericPoint U))
    hYn hd hd' Δ
    (Mori.DivisorWithCoeffs.restrictAlong
      (pullback.fst (π.fiber (genericPoint U)).toSpecΓ (Spec.map (CommRingCat.ofHom ι)))
      (Mori.DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) Δ))
    (fun Q Γ h => coeff_restrictAlong_restrictAlong_eq _ _ hchar Δ Q Γ h)
    (fun Q h => coeff_restrictAlong_restrictAlong_eq_zero _ _ Δ Q h)
    f hf _ _ hsq
  refine ⟨key, ?_⟩
  exact IsProjectiveMorphism.of_iso hsq.isoPullback.symm (Iso.refl _) (by simp)
    (IsProjectiveMorphism.baseChange hfp _)

end MMP.Flips

end
