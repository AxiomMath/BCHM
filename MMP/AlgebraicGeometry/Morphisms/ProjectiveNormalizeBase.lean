module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverQuasiProjective
public import MMP.AlgebraicGeometry.Normalization.NormalizationOfVariety
public import MMP.AlgebraicGeometry.Normalization.DominantFactorsThroughNormalization

/-!
# Factoring a projective morphism through the normalization of the base

Let `U` be a quasi-projective variety over a field `k`, with structure morphism `sU : U ⟶ Spec k`,
and let `π : X ⟶ U` be a dominant projective morphism from a normal variety. The normalization
`ν : Ũ ⟶ U` is a finite birational morphism from a normal quasi-projective variety; it is an
isomorphism over the regular locus of `U`, and every dominant morphism from a normal integral
scheme to `U` factors uniquely through `ν`. In particular there is a morphism `π' : X ⟶ Ũ` with
`π = π' ≫ ν`, and `π'` is projective.

## Main results

* `exists_normalization_factorization_of_isDominant`: existence of `Ũ`, `ν` and `π'` such that
  `ν` is the normalization of `U`, `π = π' ≫ ν` and `π'` is projective.

## Implementation notes

The result is stated over an arbitrary field `k`; complex varieties, the setting of [BCHM], are
the case `k = ℂ`. The variety `Ũ` is a `k`-variety through `ν ≫ sU`, and `X` through `π ≫ sU`. The
condition that `ν` is an isomorphism over the regular locus `AlgebraicGeometry.regularLocus U` is
stated as `IsIso (ν ∣_ V₀)` for every open `V₀ ⊆ U` contained in the regular locus; the regular
locus is itself open, so this is equivalent and avoids carrying the openness proof in the
statement. The universal property is stated for dominant morphisms from arbitrary normal integral
schemes, which contains the case of normal varieties.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP

/-- An open subscheme contained in the regular locus is normal: regular local rings are
integrally closed domains. -/
private theorem isNormal_opens_of_subset_regularLocus {U : Scheme.{u}} (V₀ : U.Opens)
    (h : (V₀ : Set U) ⊆ regularLocus U) : IsNormal (V₀ : Scheme.{u}) := by
  have key : ∀ x : V₀, IsRegularLocalRing ((V₀ : Scheme.{u}).presheaf.stalk x) := by
    intro x
    have hx : IsRegularLocalRing (U.presheaf.stalk (V₀.ι x)) := h x.2
    haveI : IsIso (V₀.ι.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap _ _
    exact IsRegularLocalRing.of_ringEquiv
      (asIso (V₀.ι.stalkMap x)).commRingCatIsoToRingEquiv
  refine ⟨fun x => ?_, fun x => ?_⟩
  · haveI := key x
    exact IsRegularLocalRing.isDomain _
  · haveI := key x
    haveI := IsRegularLocalRing.isDomain ((V₀ : Scheme.{u}).presheaf.stalk x)
    haveI := IsRegularLocalRing.uniqueFactorizationMonoid ((V₀ : Scheme.{u}).presheaf.stalk x)
    exact UniqueFactorizationMonoid.instIsIntegrallyClosed

/-- **Factoring through the normalization of the base.** Let `U` be a quasi-projective variety
over `k` and `π : X ⟶ U` a dominant projective morphism from a normal variety. There are a normal
quasi-projective variety `Ũ` (over `k` via `ν ≫ sU`), a finite birational morphism `ν : Ũ ⟶ U`
which is an isomorphism over every open contained in the regular locus of `U` and through which
every dominant morphism from a normal integral scheme to `U` factors uniquely, and a projective
morphism `π' : X ⟶ Ũ` with `π' ≫ ν = π`. -/
@[mmp "lem_bmn_normalize_base"]
public theorem exists_normalization_factorization_of_isDominant {k : Type u} [Field k]
    {U X : Scheme.{u}} (sU : U ⟶ Spec (.of k)) (hU : Mori.IsQuasiProjectiveVariety k sU)
    (π : X ⟶ U) (hX : Mori.IsNormalVariety k (π ≫ sU)) [IsDominant π]
    (hπ : IsGrothendieckProjective π) :
    ∃ (Ũ : Scheme.{u}) (ν : Ũ ⟶ U) (π' : X ⟶ Ũ),
      Mori.IsQuasiProjectiveVariety k (ν ≫ sU) ∧ IsNormal Ũ ∧ IsFinite ν ∧
      Mori.IsBirationalMorphism ν ∧
      (∀ V₀ : U.Opens, (V₀ : Set U) ⊆ regularLocus U → IsIso (ν ∣_ V₀)) ∧
      (∀ (Y : Scheme.{u}) [IsIntegral Y] [IsNormal Y] (g : Y ⟶ U) [IsDominant g],
        ∃! g' : Y ⟶ Ũ, g' ≫ ν = g) ∧
      IsGrothendieckProjective π' ∧ π' ≫ ν = π := by
  obtain ⟨hvarU, -⟩ := (isQuasiProjectiveVariety_iff k sU).1 hU
  obtain ⟨Ũ, ν, hνvar, hfin, hbir, hiso, hproj, -⟩ := exists_normalization_of_isVariety sU hvarU
  haveI : IsIntegral U := (hvarU : AlgebraicGeometry.IsVariety k sU).toIsIntegral
  haveI : IsIntegral Ũ := (hνvar.1 : AlgebraicGeometry.IsVariety k (ν ≫ sU)).toIsIntegral
  haveI : IsNormal Ũ := hνvar.2
  haveI : IsFinite ν := hfin
  haveI : IsIntegral X := (hX.1 : AlgebraicGeometry.IsVariety k (π ≫ sU)).toIsIntegral
  haveI : IsNormal X := hX.2
  have huniq : ∀ (Y : Scheme.{u}) [IsIntegral Y] [IsNormal Y] (g : Y ⟶ U) [IsDominant g],
      ∃! g' : Y ⟶ Ũ, g' ≫ ν = g := fun Y _ _ g _ =>
    Mori.IsBirationalMorphism.existsUnique_lift_of_isFinite hbir g
  obtain ⟨π', hπ', -⟩ := huniq X π
  haveI : IsSeparated ν := inferInstance
  have hπ'p : IsGrothendieckProjective π' :=
    IsProjective.of_comp π' ν (by rw [hπ']; exact hπ)
  refine ⟨Ũ, ν, π', Mori.IsQuasiProjectiveVariety.of_isGrothendieckProjective hU hproj rfl,
    inferInstance, hfin, hbir, ?_, huniq, hπ'p, hπ'⟩
  intro V₀ hV₀
  exact hiso V₀ (isNormal_opens_of_subset_regularLocus V₀ hV₀)

end MMP
