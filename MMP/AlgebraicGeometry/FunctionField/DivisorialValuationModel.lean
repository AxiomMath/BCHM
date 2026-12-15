module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.Surface.LogDiscrepancyVector

/-!
# A valuation centred on a variety is realized by a divisor over it

Let `X` be a variety over a field `k`, `Y` a normal variety over `k` with a `k`-isomorphism
`ι : k(X) ≃ k(Y)`, `E ⊆ Y` a prime divisor and `x ∈ X` a point such that `ι` maps the local ring
`𝒪_{X,x}` into `𝒪_{Y,E}` and its maximal ideal `𝔪_x` into `𝔪_E`. Then there is a divisor
`(Z, g, E_Z)` over `X`, with `g : Z ⟶ X` proper and birational, whose valuation is `ord_E ∘ ι` and
with `g(η_{E_Z}) = x`.

## Main results

* `ProperDivisorOver.exists_valuation_eq_comap`: `ord_E ∘ ι` is the valuation of a divisor
  `(Z, g, E_Z)` over `X` with `g(η_{E_Z}) = x`.

## Implementation notes

* The inclusions `ι(𝒪_{X,x}) ⊆ 𝒪_{Y,E}` and `ι(𝔪_x) ⊆ 𝔪_E` are written through the valuation
  `ord_E` (`PrimeDivisor.divisorialValuation`), whose valuation ring is `𝒪_{Y,E}`
  (`PrimeDivisor.divisorialValuation_le_one_iff`) and whose maximal ideal is the set of elements of
  valuation `< 1`.
* [KollarFlips] works over `ℂ`; here the base field `k` is arbitrary.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips]
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

open scoped WithZero

namespace MMP.Flips.ProperDivisorOver

open MMP.Mori

/-- The local rings of a scheme locally of finite type over a field `k` are essentially of
finite type over `k`. -/
private theorem essFiniteType_stalkAlgebra {k : Type u} [Field k] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY] (y : Y) :
    letI := stalkAlgebra sY y
    Algebra.EssFiniteType k (Y.presheaf.stalk y) := by
  letI := stalkAlgebra sY y
  have := (sY.base y).isPrime
  have h0 : (algebraMap k (Localization.AtPrime (sY.base y).asIdeal)).EssFiniteType := by
    rw [RingHom.essFiniteType_algebraMap]
    exact Algebra.EssFiniteType.of_isLocalization _ (sY.base y).asIdeal.primeCompl
  have hiso : (Spec.stalkIso (.of k) (sY.base y)).inv.hom.EssFiniteType :=
    (RingHom.FiniteType.of_surjective _
      (asIso (Spec.stalkIso (.of k) (sY.base y)).inv).commRingCatIsoToRingEquiv.surjective
      ).essFiniteType
  have h1 : ((Scheme.ΓSpecIso (.of k)).inv ≫
      (Spec (.of k)).presheaf.germ ⊤ (sY.base y) (by simp)).hom.EssFiniteType := by
    have e := congrArg CommRingCat.Hom.hom
      (Spec.algebraMap_stalkIso_inv (R := .of k) (x := sY.base y))
    rw [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at e
    rw [← e]
    exact h0.comp hiso
  have h2 := h1.comp (LocallyOfFiniteType.stalkMap sY y)
  rw [← RingHom.essFiniteType_algebraMap]
  convert h2 using 1
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫ Y.presheaf.germ ⊤ y (by simp)).hom = _
  rw [← CommRingCat.hom_comp, Category.assoc, Scheme.Hom.germ_stalkMap]
  rfl

/-- **A valuation centred on a variety is realized by a divisor over it.** Let `X` be a variety
over `k`, `Y` a normal variety over `k`, `ι : k(X) ≃ₐ[k] k(Y)`, `E ⊆ Y` a prime divisor and
`x ∈ X` a point with `ι(𝒪_{X,x}) ⊆ 𝒪_{Y,E}` and `ι(𝔪_x) ⊆ 𝔪_E`. Then there is a divisor
`(Z, g, E_Z)` over `X` (with `g` proper) whose valuation is `ord_E ∘ ι` and with
`g(η_{E_Z}) = x`. -/
@[mmp "lem_cbf_divisorial_valuation_model"]
public theorem exists_valuation_eq_comap {k : Type u} [Field k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} (hX : Mori.IsVariety k sX)
    (hY : Mori.IsNormalVariety k sY) (E : Mori.PrimeDivisor Y) (x : X) :
    haveI : IsIntegral X := hX.toIsIntegral
    haveI : IsIntegral Y := hY.1.toIsIntegral
    haveI : IsNormal Y := hY.2
    haveI : IsLocallyNoetherian Y :=
      haveI := hY.1.toLocallyOfFiniteType
      LocallyOfFiniteType.isLocallyNoetherian sY
    letI := functionFieldAlgebra sX
    letI := functionFieldAlgebra sY
    ∀ ι : X.functionField ≃ₐ[k] Y.functionField,
      (∀ a : X.presheaf.stalk x,
        E.divisorialValuation (ι (algebraMap _ X.functionField a)) ≤ 1) →
      (∀ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x),
        E.divisorialValuation (ι (algebraMap _ X.functionField a)) < 1) →
      ∃ D : ProperDivisorOver k sX,
        D.valuation = E.divisorialValuation.comap (ι : X.functionField →+* Y.functionField) ∧
          D.f D.E.genericPoint = x := by
  haveI : AlgebraicGeometry.IsVariety k sX := hX
  haveI : IsIntegral X := hX.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsNormal Y := hY.2
  haveI : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra sY
  intro ι hle hlt
  haveI := E.isDiscreteValuationRing_localRing
  have hv : ∀ g, (E.divisorialValuation.comap (ι : X.functionField →+* Y.functionField)) g =
      E.divisorialValuation (ι g) := fun _ => rfl
  have hv₁ : ∃ g, (E.divisorialValuation.comap
      (ι : X.functionField →+* Y.functionField)) g = WithZero.exp (-1) := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible E.localRing
    refine ⟨ι.symm (algebraMap E.localRing Y.functionField ϖ), ?_⟩
    rw [hv, AlgEquiv.apply_symm_apply]
    exact E.divisorialValuation_algebraMap_of_irreducible hϖ
  have hS : ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.EssFiniteType k S)
      (φ : S →ₐ[k] X.functionField), ∀ g, (E.divisorialValuation.comap
        (ι : X.functionField →+* Y.functionField)) g ≤ 1 ↔ g ∈ φ.range := by
    letI := stalkAlgebra sY E.genericPoint
    haveI := isScalarTower_stalk_functionField sY E.genericPoint
    refine ⟨Y.presheaf.stalk E.genericPoint, inferInstance, inferInstance,
      essFiniteType_stalkAlgebra sY E.genericPoint,
      ι.symm.toAlgHom.comp (IsScalarTower.toAlgHom k _ Y.functionField), fun g => ?_⟩
    rw [hv, PrimeDivisor.divisorialValuation_le_one_iff]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      change ι.symm (algebraMap _ Y.functionField a) = g
      rw [ha, AlgEquiv.symm_apply_apply]
    · rintro ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      change algebraMap _ Y.functionField a = ι (ι.symm (algebraMap _ Y.functionField a))
      rw [AlgEquiv.apply_symm_apply]
  obtain ⟨g₀, hg₀⟩ := hv₁
  obtain ⟨D, -, hD, hDx⟩ :=
    MMP.Flips.exists_properDivisorOver_isProjective_of_dominates_of_essFiniteType sX hS hg₀ x
      hle hlt
  exact ⟨D, hD, hDx⟩

end MMP.Flips.ProperDivisorOver
