module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.Surface.LogDiscrepancyVector

/-!
Helpers of card `lem_cbf_divisor_transfer`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_cbf_divisor_transfer` is a card.
-/

@[expose] public section

namespace Helpers_lem_cbf_divisor_transfer

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori
open scoped WithZero






/-- The local rings of a scheme locally of finite type over a field `k` are essentially of
finite type over `k`. -/
theorem essFiniteType_stalkAlgebra {k : Type u} [Field k] {Y : Scheme.{u}}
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


/-- A dominated stalk gives a `Spec` of the valuation ring: if `ψ : 𝒪_{X,z} → K` sends the
local ring into the valuation ring of `ν` and its maximal ideal into the maximal ideal, then
`Spec 𝒪_ν ⟶ X` through `Spec 𝒪_{X,z}` extends `Spec ψ` and sends the closed point to `z`. -/
theorem exists_specValuationSubring_hom {K : Type u} [Field K] (ν : Valuation K ℤᵐ⁰)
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
theorem exists_dominates_of_universallyClosed {V W : Scheme.{u}} [IsIntegral V]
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
theorem functionFieldMap_algebraMap_stalkSpecializes' {V W : Scheme.{u}} [IsIntegral V]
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

end Helpers_lem_cbf_divisor_transfer
