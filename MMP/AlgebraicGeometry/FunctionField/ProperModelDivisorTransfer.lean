module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.Surface.LogDiscrepancyVector

/-!
# Transfer of divisors along proper models

Let `k` be a field and let `f₁ : X₁ ⟶ Y` and `f₂ : X₂ ⟶ Y` be dominant morphisms of integral
schemes, with `X₂` a variety over `k` and `f₂` proper, and let `ψ : k(X₂) ≃ₐ[k] k(X₁)` be
compatible with the pull-backs of rational functions from `Y`, i.e. `ψ ∘ f₂^* = f₁^*`. For every
divisor `(Z, g, E)` over `X₁`, with `η_E` the generic point of `E`, there is a divisor
`(Z', g', E')` over `X₂` with `ord_{E'} = ord_E ∘ ψ` and `f₂ (g' (η_{E'})) = f₁ (g (η_E))`.

The valuation ring `ψ⁻¹(𝒪_{Z,E})` of `k(X₂)` dominates `𝒪_{Y, f₁ (g η_E)}`, so by the valuative
criterion for the proper morphism `f₂` it dominates a local ring `𝒪_{X₂,x₂}` with
`f₂ x₂ = f₁ (g η_E)`. Any divisor `(Z', g', E')` over `X₂` whose valuation is `ord_E ∘ ψ` and
whose centre on `X₂` is `x₂` then has `ord_{E'} = ord_E ∘ ψ` and `f₂ (g' (η_{E'})) = f₁ (g (η_E))`.

## Main results

* `Flips.ProperDivisorOver.exists_valuation_eq_comap_of_isProper`: every divisor `E` over `X₁`
  has a divisor `E'` over `X₂` with `ord_{E'} = ord_E ∘ ψ` and the same image point in `Y`.

## Implementation notes

[KollarFlips] proves this transfer for morphisms of complex varieties `X₁, X₂ ⟶ Y` with `X₁, X₂`
normal. The hypotheses of `exists_valuation_eq_comap_of_isProper` are weaker: `X₁` and `Y`
integral, `X₂` a variety over `k`, `f₁, f₂` dominant (so that the pull-backs `f₁^*`, `f₂^*` of
rational functions are defined), and `f₂` proper. The morphisms `f₁`, `f₂` need not be
`k`-morphisms; only `ψ` is required to be `k`-linear.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips]
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips.ProperDivisorOver

open MMP.Mori

open scoped WithZero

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
`(Z, g, E_Z)` over `X` whose valuation is `ord_E ∘ ι` and with `g(η_{E_Z}) = x`. -/
private theorem exists_properDivisorOver_valuation_eq_comap_of_dominates {k : Type u} [Field k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [AlgebraicGeometry.IsVariety k sX] [IsIntegral Y] [IsNormal Y] [IsLocallyNoetherian Y]
    [LocallyOfFiniteType sY] (E : Mori.PrimeDivisor Y) (x : X) :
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

/-- A dominated stalk gives a `Spec` of the valuation ring: if `ψ : 𝒪_{X,z} → K` sends the
local ring into the valuation ring of `ν` and its maximal ideal into the maximal ideal, then
`Spec 𝒪_ν ⟶ X` through `Spec 𝒪_{X,z}` extends `Spec ψ` and sends the closed point to `z`. -/
private theorem exists_specValuationSubring_hom {K : Type u} [Field K] (ν : Valuation K ℤᵐ⁰)
    {X : Scheme.{u}} (z : X) (ψ : X.presheaf.stalk z ⟶ CommRingCat.of K)
    (h1 : ∀ a, ν (ψ.hom a) ≤ 1)
    (h2 : ∀ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z), ν (ψ.hom a) < 1) :
    ∃ l : Spec (.of ν.valuationSubring) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap ν.valuationSubring K)) ≫ l =
        Spec.map ψ ≫ X.fromSpecStalk z ∧
      l (IsLocalRing.closedPoint ν.valuationSubring) = z := by
  let φ : X.presheaf.stalk z →+* ν.valuationSubring :=
    ψ.hom.codRestrict ν.valuationSubring fun a => (ν.mem_valuationSubring_iff _).2 (h1 a)
  haveI : IsLocalHom (CommRingCat.ofHom φ).hom := ⟨fun a ha => by_contra fun hna =>
    Valuation.Integer.not_isUnit_iff_valuation_lt_one.2
      (h2 a ((IsLocalRing.mem_maximalIdeal _).2 hna)) ha⟩
  refine ⟨Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk z, by rw [← Spec.map_comp_assoc]; rfl,
    ?_⟩
  change X.fromSpecStalk z (Spec.map (CommRingCat.ofHom φ) _) = z
  rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

/-- **Existence of a centre under a universally closed morphism.** If the valuation ring of `ν`
dominates `𝒪_{W,w}` for a specialization `w` of `f(η_V)`, it dominates `𝒪_{V,v}` for a point
`v` over `w`. -/
private theorem exists_dominates_of_universallyClosed {V W : Scheme.{u}} [IsIntegral V]
    (f : V ⟶ W) [UniversallyClosed f] (ν : Valuation V.functionField ℤᵐ⁰) (w : W)
    (hw : f (genericPoint V) ⤳ w)
    (h1 : ∀ a : W.presheaf.stalk w,
      ν ((W.presheaf.stalkSpecializes hw ≫ f.stalkMap (genericPoint V)).hom a) ≤ 1)
    (h2 : ∀ a ∈ IsLocalRing.maximalIdeal (W.presheaf.stalk w),
      ν ((W.presheaf.stalkSpecializes hw ≫ f.stalkMap (genericPoint V)).hom a) < 1) :
    ∃ v : V, f v = w ∧
      (∀ a : V.presheaf.stalk v, ν (algebraMap _ V.functionField a) ≤ 1) ∧
      (∀ a ∈ IsLocalRing.maximalIdeal (V.presheaf.stalk v),
        ν (algebraMap _ V.functionField a) < 1) := by
  obtain ⟨l, hl, hlw⟩ := exists_specValuationSubring_hom ν w _ h1 h2
  rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk] at hl
  let S : ValuativeCommSq f :=
    { R := ν.valuationSubring
      K := V.functionField
      i₁ := V.fromSpecStalk (genericPoint V)
      i₂ := l
      commSq := ⟨hl.symm⟩ }
  have hE : ValuativeCriterion.Existence f := by
    have : (ValuativeCriterion.Existence ⊓ @QuasiCompact) f := by
      rw [← UniversallyClosed.eq_valuativeCriterion]
      infer_instance
    exact this.1
  obtain ⟨⟨L⟩⟩ := hE S
  set v := L.l (IsLocalRing.closedPoint ν.valuationSubring)
  refine ⟨v, ?_, ?_⟩
  · change (L.l ≫ f) _ = w
    rw [L.fac_right]
    exact hlw
  set ρ := Scheme.stalkClosedPointTo L.l
  have hη : genericPoint V ⤳ v := (genericPoint_spec V).specializes trivial
  have hρ : ρ ≫ CommRingCat.ofHom (algebraMap ν.valuationSubring V.functionField) =
      V.presheaf.stalkSpecializes hη := by
    apply Spec.map_injective
    rw [← cancel_mono (V.fromSpecStalk v), Spec.map_comp, Category.assoc,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk, L.fac_left,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hρa (a : V.presheaf.stalk v) :
      algebraMap _ V.functionField a = ((ρ.hom a : ν.valuationSubring) : V.functionField) :=
    (congrArg (fun q => q.hom a) hρ).symm
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [hρa]
    exact (ν.mem_valuationSubring_iff _).1 (ρ.hom a).2
  · rw [hρa]
    exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.1
      ((IsLocalRing.mem_maximalIdeal _).1 (map_nonunit ρ.hom a ha))

/-- The extension of function fields of a dominant morphism, applied to an element of the local
ring at a specialization `w` of `f(η_V)`, is the map `𝒪_{W,w} → 𝒪_{W,f(η_V)} → k(V)`. -/
private theorem functionFieldMap_algebraMap_stalkSpecializes' {V W : Scheme.{u}} [IsIntegral V]
    [IsIntegral W] (f : V ⟶ W) [IsDominant f] (w : W) (hw : f (genericPoint V) ⤳ w)
    (a : W.presheaf.stalk w) :
    functionFieldMap f (algebraMap _ W.functionField a) =
      (W.presheaf.stalkSpecializes hw ≫ f.stalkMap (genericPoint V)).hom a := by
  have hW : genericPoint W ⤳ w := (genericPoint_spec W).specializes trivial
  change ((W.presheaf.stalkCongr (Inseparable.of_eq (map_genericPoint_of_isDominant f).symm)).hom ≫
    f.stalkMap (genericPoint V)).hom ((W.presheaf.stalkSpecializes hW).hom a) = _
  rw [← CommRingCat.comp_apply, ← Category.assoc]
  congr 3
  rw [TopCat.Presheaf.stalkCongr_hom]
  exact TopCat.Presheaf.stalkSpecializes_comp ..

/-- **Transfer of divisors along proper models.** Let `f₁ : X₁ ⟶ Y`, `f₂ : X₂ ⟶ Y` be dominant
morphisms, `f₂` proper and `X₂` a variety, and `ψ : k(X₂) ≃ₐ[k] k(X₁)` with `ψ ∘ f₂^* = f₁^*` on
`k(Y)`. For every divisor `(Z, g, E)` over `X₁` there is a divisor `(Z', g', E')` over `X₂` with
`ord_{E'} = ord_E ∘ ψ` and `f₂ (g' η_{E'}) = f₁ (g η_E)`. -/
@[mmp "lem_cbf_divisor_transfer"]
public theorem exists_valuation_eq_comap_of_isProper {k : Type u} [Field k]
    {X₁ X₂ Y : Scheme.{u}} {s₁ : X₁ ⟶ Spec (.of k)} {s₂ : X₂ ⟶ Spec (.of k)} [IsIntegral X₁]
    [AlgebraicGeometry.IsVariety k s₂] [IsIntegral Y] (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y)
    [IsDominant f₁] [IsDominant f₂] [IsProper f₂]
    (ψ : letI := functionFieldAlgebra s₂; letI := functionFieldAlgebra s₁
      X₂.functionField ≃ₐ[k] X₁.functionField)
    (hψ : letI := functionFieldAlgebra s₂; letI := functionFieldAlgebra s₁
      (ψ : X₂.functionField →+* X₁.functionField).comp (functionFieldMap f₂) = functionFieldMap f₁)
    (D : ProperDivisorOver k s₁) :
    letI := functionFieldAlgebra s₂; letI := functionFieldAlgebra s₁
    ∃ D' : ProperDivisorOver k s₂,
      D'.valuation = D.valuation.comap (ψ : X₂.functionField →+* X₁.functionField) ∧
        f₂ (D'.f D'.E.genericPoint) = f₁ (D.f D.E.genericPoint) := by
  letI := functionFieldAlgebra s₂
  letI := functionFieldAlgebra s₁
  haveI := D.isIntegral
  haveI := D.isNormal
  haveI := D.isLocallyNoetherian
  haveI := D.isDominant
  haveI : LocallyOfFiniteType (D.f ≫ s₁) := D.isNormalVariety.1.toLocallyOfFiniteType
  set ν : Valuation X₂.functionField ℤᵐ⁰ :=
    D.valuation.comap (ψ : X₂.functionField →+* X₁.functionField) with hν
  set x₁ := D.f D.E.genericPoint with hx₁
  have hη : f₂ (genericPoint X₂) ⤳ f₁ x₁ := by
    rw [map_genericPoint_of_isDominant f₂]
    exact (genericPoint_spec Y).specializes trivial
  have key : ∀ a : Y.presheaf.stalk (f₁ x₁),
      ν ((Y.presheaf.stalkSpecializes hη ≫ f₂.stalkMap (genericPoint X₂)).hom a) =
        D.valuation (algebraMap _ X₁.functionField ((f₁.stalkMap x₁).hom a)) := by
    intro a
    rw [← functionFieldMap_algebraMap_stalkSpecializes' f₂ _ hη a]
    have := RingHom.congr_fun hψ (algebraMap _ Y.functionField a)
    simp only [RingHom.comp_apply] at this
    change D.valuation ((ψ : X₂.functionField →+* X₁.functionField) (functionFieldMap f₂ _)) = _
    rw [this, MMP.Mori.functionFieldMap_algebraMap_stalk f₁ x₁ a]
  obtain ⟨x₂, hx₂, h1, h2⟩ := exists_dominates_of_universallyClosed f₂ ν (f₁ x₁) hη
    (fun a => by
      rw [key]
      exact MMP.Positivity.DivisorOver.valuation_algebraMap_le_one D.toDivisorOver x₁ rfl _)
    (fun a ha => by
      rw [key]
      exact MMP.Positivity.DivisorOver.valuation_algebraMap_lt_one D.toDivisorOver x₁ rfl _
        ((IsLocalRing.mem_maximalIdeal _).2 fun hu =>
          (IsLocalRing.mem_maximalIdeal _).1 ha (isUnit_of_map_unit (f₁.stalkMap x₁).hom a hu)))
  letI := functionFieldAlgebra (D.f ≫ s₁)
  let eD := functionFieldAlgEquiv s₁ D.f D.isBirationalMorphism.functionFieldMap_bijective
  obtain ⟨D', hD', hD'x⟩ :=
    exists_properDivisorOver_valuation_eq_comap_of_dominates (sX := s₂) (sY := D.f ≫ s₁)
      D.E x₂ (ψ.trans eD) h1 h2
  refine ⟨D', ?_, ?_⟩
  · rw [hD']
    ext g
    rfl
  · rw [hD'x, hx₂]

end MMP.Flips.ProperDivisorOver
