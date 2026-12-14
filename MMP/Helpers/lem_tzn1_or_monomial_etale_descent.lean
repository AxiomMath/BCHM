module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_or_monomial_etale_descent`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_monomial_etale_descent` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_monomial_etale_descent

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry





/-- A morphism that is étale after composing with an open immersion is étale. -/
theorem etale_lift_of_etale {X Y : Scheme.{u}} (U : Y.Opens) (g : X ⟶ Y) [Etale g]
    (h : Set.range g.base ⊆ Set.range U.ι.base) : Etale (IsOpenImmersion.lift U.ι g h) := by
  have h2 : Etale (IsOpenImmersion.lift U.ι g h ≫ U.ι) := by
    rw [IsOpenImmersion.lift_fac]; infer_instance
  exact MorphismProperty.of_postcomp (@Etale) (W' := @Etale) _ U.ι (inferInstance : Etale U.ι) h2

end Helpers_lem_tzn1_or_monomial_etale_descent
