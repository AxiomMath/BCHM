module

public import Mathlib
public import MMP.Attr

/-!
Schemes of finite type over a field are quasi-compact and quasi-separated, used for the quotient
tower of a cobordant sequence (`Tower.lean`).
-/

@[expose] public section

namespace MMP.CobordantQuotientTower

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

end MMP.CobordantQuotientTower
