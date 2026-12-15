module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `thm_tzn1_qt_coarse_model`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `thm_tzn1_qt_coarse_model` is a card.
-/

@[expose] public section

namespace Helpers_thm_tzn1_qt_coarse_model

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
open CategoryTheory.Limits
attribute [local instance] Hom.group



attribute [local instance] Hom.group


section CoarseModelAux


/-- A locally Noetherian scheme has finitely many irreducible components in each quasi-compact
open. -/
theorem finite_irreducibleComponents_aux {X : Scheme.{u}} [IsLocallyNoetherian X]
    (U : X.Opens) (hU : IsCompact (U : Set X)) : (irreducibleComponents U).Finite := by
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 hU
  haveI : AlgebraicGeometry.IsNoetherian U.toScheme := {}
  haveI : TopologicalSpace.NoetherianSpace U := inferInstance
  exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents



/-- The unit of a monoid object acts trivially on a point. -/
theorem lift_unit_smul_aux {k : Type u} [Field k] (T : Mon (Over (Spec (.of k))))
    (X' : Over (Spec (.of k))) [act : ModObj T.X X'] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X') :
    lift (toUnit _ ≫ MonObj.one (X := T.X)) x ≫ act.smul = x := by
  have h1 := ModObj.one_smul (M := T.X) X'
  have h2 : lift (toUnit _ ≫ MonObj.one (X := T.X)) x =
      x ≫ (λ_ X').inv ≫ (MonObj.one (X := T.X) ▷ X') := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h2]
  simp only [Category.assoc]
  have h3 : MonObj.one (X := T.X) ▷ X' ≫ ModObj.smul (M := T.X) (X := X') = (λ_ X').hom := h1
  rw [h3]
  simp


end CoarseModelAux

end Helpers_thm_tzn1_qt_coarse_model
