module

public import Mathlib
public import MMP.Attr

/-!
Étale lifts of étale maps over an open, used to show that monomiality is étale local
(`MMP/AlgebraicGeometry/Toroidal/MonomialIdeal/EtaleDescent.lean`).
-/

@[expose] public section

namespace MMP.MonomialIdealEtaleDescent

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry





/-- A morphism that is étale after composing with an open immersion is étale. -/
theorem etale_lift_of_etale {X Y : Scheme.{u}} (U : Y.Opens) (g : X ⟶ Y) [Etale g]
    (h : Set.range g.base ⊆ Set.range U.ι.base) : Etale (IsOpenImmersion.lift U.ι g h) := by
  have h2 : Etale (IsOpenImmersion.lift U.ι g h ≫ U.ι) := by
    rw [IsOpenImmersion.lift_fac]; infer_instance
  exact MorphismProperty.of_postcomp (@Etale) (W' := @Etale) _ U.ι (inferInstance : Etale U.ι) h2

end MMP.MonomialIdealEtaleDescent
