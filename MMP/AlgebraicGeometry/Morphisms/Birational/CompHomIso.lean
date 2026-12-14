module

public import MMP.AlgebraicGeometry.Divisor.Pullback

/-!
# Post-composition of rational maps, and invariance under isomorphisms of schemes

For a rational map `ψ : X ⤏ Y` and a morphism `f : Y ⟶ Z`, the composite `f ∘ ψ : X ⤏ Z` is
`ψ.compHom f`. Post-composition is functorial: composing with `f` and then with `h` is composing
with `f ≫ h`, and composing with an isomorphism and then with its inverse gives `ψ` back. The
rational map of a composite morphism `q ≫ f` is `q` followed by `f`.

An isomorphism of schemes `η : A ≅ B` is a homeomorphism, and for the specialisation order on the
points it is an order isomorphism. Hence it preserves the coheight of points and the Krull
dimension of the underlying space and of its subsets.

A scheme separated over an affine scheme is separated over the terminal scheme. A Weil divisor on a
normal locally Noetherian scheme is its own pull-back along the identity.

## Main results

* `AlgebraicGeometry.Scheme.RationalMap.compHom_compHom`: `(ψ.compHom f).compHom h` is
  `ψ.compHom (f ≫ h)`.
* `AlgebraicGeometry.Scheme.RationalMap.compHom_hom_compHom_inv`: post-composing with an
  isomorphism and then with its inverse is the identity.
* `AlgebraicGeometry.Scheme.Hom.toRationalMap_comp`: `(q ≫ f).toRationalMap` is
  `q.toRationalMap.compHom f`.
* `AlgebraicGeometry.Scheme.coheight_iso_hom_apply`,
  `AlgebraicGeometry.Scheme.topologicalKrullDim_image_iso_hom`,
  `AlgebraicGeometry.Scheme.topologicalKrullDim_eq_of_iso`: invariance of coheights and Krull
  dimensions under an isomorphism.
* `AlgebraicGeometry.isSeparated_terminal_from_of_isSeparated`: a scheme separated over `Spec R`
  is separated over the terminal scheme.
* `MMP.Mori.Divisor.isPullback_id`: a divisor is its own pull-back along the identity.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry

namespace Scheme

variable {X Y Z W : Scheme.{u}}

/-- Post-composing a partial map with `f` and then with `h` is post-composing it with `f ≫ h`. -/
private theorem PartialMap.compHom_compHom (g : X.PartialMap Y) (f : Y ⟶ Z) (h : Z ⟶ W) :
    (g.compHom f).compHom h = g.compHom (f ≫ h) := by
  cases g
  simp [PartialMap.compHom]

/-- Post-composing a rational map with `f` and then with `h` is post-composing it with `f ≫ h`. -/
theorem RationalMap.compHom_compHom (ψ : X.RationalMap Y) (f : Y ⟶ Z) (h : Z ⟶ W) :
    (ψ.compHom f).compHom h = ψ.compHom (f ≫ h) := by
  obtain ⟨g, rfl⟩ := ψ.exists_rep
  rw [← RationalMap.compHom_toRationalMap, ← RationalMap.compHom_toRationalMap,
    ← RationalMap.compHom_toRationalMap, PartialMap.compHom_compHom]

/-- Post-composing a rational map with the identity does nothing. -/
private theorem RationalMap.compHom_id (ψ : X.RationalMap Y) : ψ.compHom (𝟙 Y) = ψ := by
  obtain ⟨g, rfl⟩ := ψ.exists_rep
  rw [← RationalMap.compHom_toRationalMap, PartialMap.compHom_id]

/-- Post-composing a rational map with an isomorphism and then with its inverse gives the rational
map back. -/
theorem RationalMap.compHom_hom_compHom_inv (ψ : X.RationalMap Y) (η : Y ≅ Z) :
    (ψ.compHom η.hom).compHom η.inv = ψ := by
  rw [RationalMap.compHom_compHom, Iso.hom_inv_id, RationalMap.compHom_id]

/-- The rational map of a composite `q ≫ f` is the rational map of `q` post-composed with `f`. -/
theorem Hom.toRationalMap_comp (q : X ⟶ Y) (f : Y ⟶ Z) :
    (q ≫ f).toRationalMap = q.toRationalMap.compHom f := by
  rw [← RationalMap.compHom_toRationalMap]
  rfl

variable {A B : Scheme.{u}}

/-- An isomorphism of schemes preserves the coheight of points for the specialisation order. -/
theorem coheight_iso_hom_apply (η : A ≅ B) (x : A) :
    Order.coheight (η.hom x) = Order.coheight x :=
  Order.coheight_orderIso
    { toEquiv := (homeoOfIso η).toEquiv
      map_rel_iff' := (homeoOfIso η).isInducing.specializes_iff } x

/-- An isomorphism of schemes preserves the Krull dimension of subsets. -/
theorem topologicalKrullDim_image_iso_hom (η : A ≅ B) (S : Set A) :
    topologicalKrullDim (η.hom '' S) = topologicalKrullDim S :=
  ((homeoOfIso η).image S).isHomeomorph.topologicalKrullDim_eq.symm

/-- Isomorphic schemes have the same Krull dimension. -/
theorem topologicalKrullDim_eq_of_iso (η : A ≅ B) :
    topologicalKrullDim A = topologicalKrullDim B :=
  (homeoOfIso η).isHomeomorph.topologicalKrullDim_eq

end Scheme

/-- A scheme separated over an affine scheme is separated over the terminal scheme. -/
theorem isSeparated_terminal_from_of_isSeparated {R : CommRingCat.{u}} {X : Scheme.{u}}
    (s : X ⟶ Spec R) [IsSeparated s] : IsSeparated (X ↘ ⊤_ Scheme) := by
  rw [show (X ↘ ⊤_ Scheme) = s ≫ (Spec R ↘ ⊤_ Scheme) from Limits.terminal.hom_ext _ _]
  infer_instance

end AlgebraicGeometry

namespace MMP.Mori.Divisor

/-- A divisor on a normal locally Noetherian scheme is its own pull-back along the identity. -/
theorem isPullback_id {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] (D : Divisor X)
    (hD : ∀ C : irreducibleComponents X, (𝟙 X : X ⟶ X) (componentGenericPoint X C) ∉ D.supp) :
    D.IsPullback (𝟙 X) hD D := by
  intro U φ hφ E hE
  have hW : componentGenericPoint X E.component ∈ E.component.1 :=
    (isGenericPoint_componentGenericPoint X E.component).mem
  let a := Units.map (RationalFunctions.component X E.component).toMonoidHom φ
  have ha : (stalkToRationalFunctions X hW).hom a = (φ : RationalFunctions X) E.component := by
    simp [stalkToRationalFunctions, a, RationalFunctions.component]
  rw [pullbackComponent_eq hD hφ (E.map_componentGenericPoint_mem (𝟙 X) hE) hW a ha, hφ E hE,
    PrimeDivisor.ord_eq_ordUnit]
  congr 1
  ext
  simp [a]
  rfl

end MMP.Mori.Divisor
