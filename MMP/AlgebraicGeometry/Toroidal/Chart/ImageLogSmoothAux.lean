module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_log_derivations_chart_image_log_smooth`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_log_derivations_chart_image_log_smooth` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_log_derivations_chart_image_log_smooth

universe u

open CategoryTheory AlgebraicGeometry




/-- Reducedness descends along a flat surjective morphism: the stalk maps are faithfully flat,
hence injective. -/
theorem isReduced_of_flat_of_surjective {X Y : Scheme.{u}} (p : X ⟶ Y) [Flat p]
    [Surjective p] [IsReduced X] : IsReduced Y := by
  haveI : ∀ y : Y, _root_.IsReduced (Y.presheaf.stalk y) := by
    intro y
    obtain ⟨x, rfl⟩ := Surjective.surj (f := p) y
    have hf : (p.stalkMap x).hom.Flat := Flat.stalkMap p x
    have hinj : Function.Injective (p.stalkMap x).hom := by
      letI := (p.stalkMap x).hom.toAlgebra
      haveI : Module.Flat (Y.presheaf.stalk (p x)) (X.presheaf.stalk x) := hf
      haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (p x)) (X.presheaf.stalk x)) :=
        inferInstanceAs (IsLocalHom (p.stalkMap x).hom)
      haveI : Module.FaithfullyFlat (Y.presheaf.stalk (p x)) (X.presheaf.stalk x) :=
        Module.FaithfullyFlat.of_flat_of_isLocalHom (A := Y.presheaf.stalk (p x))
          (B := X.presheaf.stalk x)
      exact FaithfulSMul.algebraMap_injective _ _
    exact isReduced_of_injective (p.stalkMap x).hom hinj
  exact isReduced_of_isReduced_stalk (X := Y)


end Helpers_lem_tzn1_log_derivations_chart_image_log_smooth
