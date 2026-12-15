module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafRestrictOpen

/-!
Helpers of card `lem_bqp_restrict_fg`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bqp_restrict_fg` is a card.
-/

@[expose] public section

namespace Helpers_lem_bqp_restrict_fg

universe u v

open CategoryTheory AlgebraicGeometry Opposite
open MMP.FourfoldProofs.FractionalLogComplexProof





theorem primeDivisorMap_eq_primeDivisorOfOpens {X : Scheme.{u}} (U : X.Opens)
    (E : PrimeDivisor U.toScheme) :
    OpenWeilRestriction.primeDivisorMap U.ι E = primeDivisorOfOpens U E :=
  PrimeDivisor.genericPoint_injective
    ((OpenWeilRestriction.genericPoint_primeDivisorMap U.ι E).trans
      (genericPoint_primeDivisorOfOpens U E).symm)



theorem preimage_preimage_image {X U : Scheme.{u}} (π : X ⟶ U) (V : U.Opens)
    (W : V.toScheme.Opens) :
    (π ⁻¹ᵁ V).ι ⁻¹ᵁ (π ⁻¹ᵁ (V.ι ''ᵁ W)) = (π ∣_ V) ⁻¹ᵁ W := by
  ext x
  have h : V.ι ((π ∣_ V) x) = π ((π ⁻¹ᵁ V).ι x) := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]; rfl
  change π ((π ⁻¹ᵁ V).ι x) ∈ V.ι '' (W : Set V.toScheme) ↔ (π ∣_ V) x ∈ W
  rw [← h]
  exact V.ι.isOpenEmbedding.injective.mem_set_image

theorem preimage_image_le {X U : Scheme.{u}} (π : X ⟶ U) (V : U.Opens)
    (W : V.toScheme.Opens) : π ⁻¹ᵁ (V.ι ''ᵁ W) ≤ π ⁻¹ᵁ V :=
  fun _ hx => Scheme.Opens.ι_image_le V W hx

theorem presheaf_map_comp_apply_eq {X : Scheme.{u}} {A B C : X.Opens}
    (f : op A ⟶ op B) (g : op B ⟶ op C) (h : op A ⟶ op C) (x : Γ(X, A)) :
    (X.presheaf.map g).hom ((X.presheaf.map f).hom x) = (X.presheaf.map h).hom x := by
  rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp, Subsingleton.elim (f ≫ g) h]


end Helpers_lem_bqp_restrict_fg
