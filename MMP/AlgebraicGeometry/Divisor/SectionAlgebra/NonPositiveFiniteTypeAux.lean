module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionAlgebraAux

/-!
Helpers of card `lem_voc_fg_non_positive`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_voc_fg_non_positive` is a card.
-/

@[expose] public section

namespace Helpers_lem_voc_fg_non_positive

universe u

open CategoryTheory AlgebraicGeometry Opposite
open MMP.Mori Helpers_lem_voc_sections_non_positive Helpers_lem_voc_section_algebra_non_positive





/-- Finite generation is invariant under an isomorphism of the algebras, when the isomorphism is
induced coefficientwise by bijections `κ₁ : F → K₁`, `κ₂ : F → K₂` which identify the two
subalgebras of polynomials and the two structure maps. -/
theorem finiteType_iff_of_map_eq {S F Γ1 Γ2 K1 K2 : Type*} [CommRing S] [CommRing F]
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
theorem bijective_restrict {X : Scheme.{u}} [IsIntegral X] (O : X.Opens)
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
theorem bijective_restrict_comp {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (O : X.Opens)
    (h : genericPoint X ∈ O) (t : Y.functionField →+* X.functionField)
    (ht : Function.Bijective t) :
    Function.Bijective ((((rationalFunctionsPresheaf X).map (homOfLE le_top : O ⟶ ⊤).op).hom.comp
      ((rationalFunctionsPresheafTopEquiv X).symm.toRingHom.comp
        (rationalFunctionsEquivFunctionField X).symm.toRingHom)).comp t) :=
  (bijective_restrict O h).comp ht

end Helpers_lem_voc_fg_non_positive
