module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_tower`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_tower` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_tower

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial




section Aux

theorem eq_of_eq_hom_aux {P Xs : Scheme.{u}} (a pr : P ⟶ Xs) (h : a = pr)
    (V : Xs.Opens) (x : Γ(Xs, V)) :
    (a.app V ≫ P.presheaf.map (homOfLE (inf_le_left (b := pr ⁻¹ᵁ V))).op).hom x =
      (pr.app V ≫ P.presheaf.map (homOfLE (inf_le_right (a := a ⁻¹ᵁ V))).op).hom x := by
  subst h; rfl


/-- A scheme of finite type and quasi-compact over a field is compact and quasi-separated. -/
theorem compact_qsep_aux {k : Type u} [Field k] {W : Scheme.{u}} (g : W ⟶ Spec (.of k))
    [LocallyOfFiniteType g] [QuasiCompact g] : CompactSpace W ∧ QuasiSeparatedSpace W := by
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian g
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace g
  haveI : IsNoetherian W := ⟨⟩
  exact ⟨inferInstance, inferInstance⟩




end Aux

end Helpers_lem_tzn1_qt_tower
