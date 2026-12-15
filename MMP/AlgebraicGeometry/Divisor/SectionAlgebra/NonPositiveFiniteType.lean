module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.FiniteType
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSections
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionAlgebra
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionAlgebraAux

/-!
# Finite generation under a non-positive birational contraction

Let `π : X ⟶ U` and `π_Y : Y ⟶ U` be projective morphisms of normal varieties, let
`φ : X ⤏ Y` be a birational contraction over `U` and let `D` be an `ℝ`-Cartier divisor on `X`
such that `D' = φ_* D` is `ℝ`-Cartier and `φ` is `D`-non-positive. Identifying the function
fields `k(X) = k(Y)` through `φ`, the section algebras `R(π, D)(V)` and `R(π_Y, D')(V)` agree
for every open `V ⊆ U`, as `𝒪_U(V)`-algebras. Hence `R(π, D)` is finitely generated over `U`
if and only if `R(π_Y, D')` is.

## Main results

* `BCHM.RationalMap.IsNonPositive.sectionAlgebraFiniteType_iff`: if `φ` is `D`-non-positive,
  then `R(π, D)` is finitely generated over `U` if and only if `R(π_Y, φ_* D)` is.

## Implementation notes

The identification of function fields through `φ` is not part of the statement: finite
generation is a property of each section algebra separately, and their comparison goes through
the ring map `k(Y) → k(X)` induced by `φ`, which exists and is unique.

The base `U` is only assumed to be separated.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori Helpers_lem_voc_sections_non_positive Helpers_lem_voc_section_algebra_non_positive

/-- Finite generation is invariant under an isomorphism of the algebras, when the isomorphism is
induced coefficientwise by bijections `κ₁ : F → K₁`, `κ₂ : F → K₂` which identify the two
subalgebras of polynomials and the two structure maps. -/
private theorem finiteType_iff_of_map_eq {S F Γ1 Γ2 K1 K2 : Type*} [CommRing S] [CommRing F]
    [CommRing Γ1] [CommRing Γ2] [CommRing K1] [CommRing K2] [Algebra Γ1 K1] [Algebra Γ2 K2]
    (s1 : S →+* Γ1) (s2 : S →+* Γ2) (κ1 : F →+* K1) (κ2 : F →+* K2)
    (hκ1 : Function.Bijective κ1) (hκ2 : Function.Bijective κ2)
    (A1 : Subalgebra Γ1 (Polynomial K1)) (A2 : Subalgebra Γ2 (Polynomial K2))
    (h1 : ∀ p : Polynomial F, p.map κ1 ∈ A1 ↔ p.map κ2 ∈ A2)
    (h2 : ∀ r : S, ∃ c : F, κ1 c = algebraMap Γ1 K1 (s1 r) ∧
      κ2 c = algebraMap Γ2 K2 (s2 r)) :
    ((algebraMap Γ1 A1).comp s1).FiniteType ↔ ((algebraMap Γ2 A2).comp s2).FiniteType := by
  let P1 : Polynomial F ≃+* Polynomial K1 :=
    Polynomial.mapEquiv (RingEquiv.ofBijective κ1 hκ1)
  let P2 : Polynomial F ≃+* Polynomial K2 :=
    Polynomial.mapEquiv (RingEquiv.ofBijective κ2 hκ2)
  let g : Polynomial K1 ≃+* Polynomial K2 := P1.symm.trans P2
  have hP1 : ∀ p, P1 p = p.map κ1 := fun p => rfl
  have hP2 : ∀ p, P2 p = p.map κ2 := fun p => rfl
  have hmem : ∀ x : Polynomial K1, g x ∈ A2 ↔ x ∈ A1 := by
    intro x
    obtain ⟨p, rfl⟩ := P1.surjective x
    have : g (P1 p) = P2 p := by simp [g]
    rw [this, hP1, hP2]
    exact (h1 p).symm
  let e : A1 ≃+* A2 :=
    { toFun := fun x => ⟨g x, (hmem _).2 x.2⟩
      invFun := fun y => ⟨g.symm y, (hmem _).1 (by simpa using y.2)⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have he : e.toRingHom.comp ((algebraMap Γ1 A1).comp s1) = (algebraMap Γ2 A2).comp s2 := by
    refine RingHom.ext fun r => ?_
    obtain ⟨c, hc1, hc2⟩ := h2 r
    apply Subtype.ext
    change g (algebraMap Γ1 (Polynomial K1) (s1 r)) = algebraMap Γ2 (Polynomial K2) (s2 r)
    rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, ← hc1, ← hc2]
    have : (Polynomial.C (κ1 c) : Polynomial K1) = P1 (Polynomial.C c) := by
      rw [hP1, Polynomial.map_C]
    rw [this]
    simp [g, hP2]
  constructor
  · intro h
    rw [← he]
    exact h.comp_surjective e.surjective
  · intro h
    have : (algebraMap Γ1 A1).comp s1 = e.symm.toRingHom.comp ((algebraMap Γ2 A2).comp s2) := by
      rw [← he]; refine RingHom.ext fun x => ?_; simp
    rw [this]
    exact h.comp_surjective e.symm.surjective

/-- Over an open containing the generic point, the restriction from `K(X)` to `𝒦_X(O)` is
bijective. -/
private theorem bijective_restrict {X : Scheme.{u}} [IsIntegral X] (O : X.Opens)
    (h : genericPoint X ∈ O) :
    Function.Bijective (((rationalFunctionsPresheaf X).map (homOfLE le_top : O ⟶ ⊤).op).hom.comp
      ((rationalFunctionsPresheafTopEquiv X).symm.toRingHom.comp
        (rationalFunctionsEquivFunctionField X).symm.toRingHom)) := by
  have hr : Function.Bijective ((rationalFunctionsPresheaf X).map (homOfLE le_top : O ⟶ ⊤).op) := by
    constructor
    · intro a b hab
      funext Z
      have := congrFun hab ⟨Z.1, componentGenericPoint_eq Z.1 ▸ h⟩
      exact this
    · intro b
      refine ⟨fun Z => b ⟨Z.1, componentGenericPoint_eq Z.1 ▸ h⟩, ?_⟩
      funext Z
      rfl
  exact hr.comp ((rationalFunctionsPresheafTopEquiv X).symm.bijective.comp
    (rationalFunctionsEquivFunctionField X).symm.bijective)

/-- The restriction `K(X) → 𝒦_X(O)` precomposed with a bijection `k(Y) → K(X)` is bijective. -/
private theorem bijective_restrict_comp {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (O : X.Opens)
    (h : genericPoint X ∈ O) (t : Y.functionField →+* X.functionField)
    (ht : Function.Bijective t) :
    Function.Bijective ((((rationalFunctionsPresheaf X).map (homOfLE le_top : O ⟶ ⊤).op).hom.comp
      ((rationalFunctionsPresheafTopEquiv X).symm.toRingHom.comp
        (rationalFunctionsEquivFunctionField X).symm.toRingHom)).comp t) :=
  (bijective_restrict O h).comp ht

/-- **Finite generation under a non-positive birational contraction.** Let `φ : X ⤏ Y` be a
`D`-non-positive birational contraction over `U` of normal varieties. Then the section algebra
`R(π, D)` is finitely generated over `U` if and only if `R(π_Y, φ_* D)` is. -/
@[mmp "lem_voc_fg_non_positive"]
public theorem IsNonPositive.sectionAlgebraFiniteType_iff {k : Type u} [Field k]
    {X Y U : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [U.IsSeparated]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {D : RDivisor X}
    (hφ : IsNonPositive sX sY π πY φ D) :
    D.SectionAlgebraFiniteType π ↔
      (Mori.RationalMap.transformDivisor φ D).SectionAlgebraFiniteType πY := by
  obtain ⟨W, p, q, hres, hLN, hNW, pD, qD', hpD, hqD, hE, hexc⟩ := hφ.exists_commonResolution
  obtain ⟨h, hinv, hcomp⟩ := hres.exists_isInverse_compHom
  have hover := hφ.isBirationalContractionOver.isOver
  have hWp : IsNormalVariety k (p ≫ sX) := hres.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
  have hpq : p ≫ π = q ≫ πY := comp_eq_comp_of_isOver φ p q h hinv hcomp hover
  have hpt : π (genericPoint X) = πY (genericPoint Y) := by
    have h1 : π (p (genericPoint W)) = πY (q (genericPoint W)) :=
      congrArg (fun f : W ⟶ U => f (genericPoint W)) hpq
    rwa [map_genericPoint_of_isDominant p, map_genericPoint_of_isDominant q] at h1
  have hfp : Function.Bijective (functionFieldMap p) :=
    hres.isBirationalMorphism_fst.functionFieldMap_bijective
  let ep : X.functionField ≃+* W.functionField := RingEquiv.ofBijective _ hfp
  let t : Y.functionField →+* X.functionField := ep.symm.toRingHom.comp (functionFieldMap q)
  have htq : ∀ c, functionFieldMap p (t c) = functionFieldMap q c := fun c => by
    change ep (ep.symm (functionFieldMap q c)) = _
    exact ep.apply_symm_apply _
  have ht : Spec.map (CommRingCat.ofHom t) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField := by
    haveI : IsIso (Spec.map (CommRingCat.ofHom (functionFieldMap p))) := by
      haveI : IsIso (CommRingCat.ofHom (functionFieldMap p)) :=
        (ConcreteCategory.isIso_iff_bijective _).2 hfp
      infer_instance
    rw [← cancel_epi (Spec.map (CommRingCat.ofHom (functionFieldMap p))),
      specMap_functionFieldMap_fromFunctionField_of_isInverse' φ p q h hinv hcomp,
      ← Category.assoc, ← Spec.map_comp]
    have hcc : CommRingCat.ofHom t ≫ CommRingCat.ofHom (functionFieldMap p) =
        CommRingCat.ofHom (functionFieldMap q) := by
      ext c
      exact htq c
    rw [hcc, functionFieldMap_fromSpecStalk q]
  have ht_bij : Function.Bijective t := by
    refine ⟨t.injective, fun x => ?_⟩
    obtain ⟨c, hc⟩ := hres.isBirationalMorphism_snd.functionFieldMap_bijective.2
      (functionFieldMap p x)
    exact ⟨c, hfp.1 ((htq c).trans hc)⟩
  unfold DivisorWithCoeffs.SectionAlgebraFiniteType
  refine forall_congr' fun V => forall_congr' fun _ => ?_
  obtain ⟨hmem, halg⟩ :=
    IsNonPositive.sectionAlgebra_transformDivisor hX hY hφ t ht V
  by_cases hy : πY (genericPoint Y) ∈ V
  · have hx : π (genericPoint X) ∈ V := hpt ▸ hy
    symm
    refine finiteType_iff_of_map_eq (πY.app V).hom (π.app V).hom _ _
      (bijective_restrict _ hy) (bijective_restrict_comp _ hx t ht_bij) _ _ hmem halg
  · have hx : π (genericPoint X) ∉ V := hpt ▸ hy
    haveI := subsingleton_rationalFunctionsPresheaf_obj (X := Y) (πY ⁻¹ᵁ V) hy
    haveI := subsingleton_rationalFunctionsPresheaf_obj (X := X) (π ⁻¹ᵁ V) hx
    constructor
    · intro _
      exact RingHom.FiniteType.of_surjective _ fun a => ⟨0, Subsingleton.elim _ _⟩
    · intro _
      exact RingHom.FiniteType.of_surjective _ fun a => ⟨0, Subsingleton.elim _ _⟩

end MMP.BCHM.RationalMap
