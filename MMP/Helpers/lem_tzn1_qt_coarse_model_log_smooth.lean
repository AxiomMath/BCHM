module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_coarse_model_log_smooth`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_coarse_model_log_smooth` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_coarse_model_log_smooth

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
attribute [local instance] Hom.group



attribute [local instance] Hom.group


section CoarseModelLogSmoothAux



/-- An equivariant morphism `i : Z₀ ⟶ X₀` for the action through `ψ : G ⟶ T'` intertwines the
actions. -/
theorem smul_comp_tensorHom_cm {k : Type u} [Field k]
    (G T' : Over (Spec (.of k))) [MonObj G] [MonObj T'] {Z0 X0 : Over (Spec (.of k))}
    [ModObj G Z0] [actG : ModObj G X0] [actT : ModObj T' X0] (ψ : G ⟶ T') (i : Z0 ⟶ X0)
    [IsModHom G i] (hψ : actG.smul = (ψ ▷ X0) ≫ actT.smul) :
    ModObj.smul (M := G) (X := Z0) ≫ i = (ψ ⊗ₘ i) ≫ actT.smul := by
  rw [tensorHom_def', Category.assoc, ← hψ]
  exact IsModHom.smul_hom (A := G) (f := i)



end CoarseModelLogSmoothAux

end Helpers_lem_tzn1_qt_coarse_model_log_smooth
