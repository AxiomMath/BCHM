module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
Helpers of card `lem_voc_section_algebra_non_positive`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_voc_section_algebra_non_positive` is a card.
-/

@[expose] public section

namespace Helpers_lem_voc_section_algebra_non_positive

universe u

open CategoryTheory AlgebraicGeometry Opposite
open MMP.Mori Helpers_lem_voc_sections_non_positive





/-- A dominant morphism of integral schemes maps the germ at the generic point of a section over
`O` to the germ at the generic point of its pull-back. -/
theorem germ_functionFieldMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] (O : Y.Opens) (hy : genericPoint Y ∈ O)
    (hx : genericPoint X ∈ f ⁻¹ᵁ O) (s : Γ(Y, O)) :
    functionFieldMap f (Y.presheaf.germ O _ hy s) =
      X.presheaf.germ (f ⁻¹ᵁ O) _ hx (f.app O s) := by
  have hfx : f (genericPoint X) ∈ O := hx
  have := congrArg (fun g => g.hom s) (Scheme.Hom.germ_stalkMap f O (genericPoint X) hfx)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  rw [← this]
  unfold functionFieldMap
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  congr 1
  rw [TopCat.Presheaf.stalkCongr_hom]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _

/-- The pull-back of a section along equal morphisms has the same germ. -/
theorem germ_app_congr {W U : Scheme.{u}} (f g : W ⟶ U) (h : f = g) (V : U.Opens)
    (w : W) (hf : w ∈ f ⁻¹ᵁ V) (hg : w ∈ g ⁻¹ᵁ V) (r : Γ(U, V)) :
    W.presheaf.germ (f ⁻¹ᵁ V) w hf (f.app V r) = W.presheaf.germ (g ⁻¹ᵁ V) w hg (g.app V r) := by
  subst h
  rfl

/-- `𝒦_X(O)` is trivial when `O` misses the generic point. -/
theorem subsingleton_rationalFunctionsPresheaf_obj {X : Scheme.{u}} [IsIntegral X]
    (O : X.Opens) (h : genericPoint X ∉ O) :
    Subsingleton ((rationalFunctionsPresheaf X).obj (op O)) :=
  ⟨fun a b => funext fun Z => absurd ((componentGenericPoint_eq Z.1) ▸ Z.2) h⟩

end Helpers_lem_voc_section_algebra_non_positive
