module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Morphisms.Birational.BirationalFunctionField
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Morphisms.Birational.FunctionFieldBijection

/-!
Helpers of card `lem_bnv_plt_section_adjunction_exists`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bnv_plt_section_adjunction_exists` is a card.
-/

@[expose] public section

namespace Helpers_lem_bnv_plt_section_adjunction_exists

universe u

open CategoryTheory AlgebraicGeometry
attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral
open MMP.Mori MMP.Flips


attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral




/-- The structure map `k → k(M)`, composed with the canonical map to `Spec`. -/
theorem fromSpecStalk_comp_over_eq {k : Type u} [Field k] {M : Scheme.{u}}
    [IsIntegral M] (sM : M ⟶ Spec (.of k)) :
    M.fromSpecStalk (genericPoint M) ≫ sM =
      Spec.map (CommRingCat.ofHom (letI := functionFieldAlgebra sM;
        algebraMap k M.functionField)) := by
  letI := functionFieldAlgebra sM
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of k)).inv]
  simp only [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop, Category.assoc]
  erw [CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  rw [← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k M.functionField))]
  rfl


/-- The structure maps to the stalks commute with stalk maps of morphisms over `k`. -/
theorem stalkMap_stalkAlgebra' {k : Type u} [Field k] {Y T : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (j : T ⟶ Y) (y : T) (a : k) :
    (j.stalkMap y).hom (@algebraMap k _ _ _ (stalkAlgebra sY (j.base y)) a) =
      @algebraMap k _ _ _ (stalkAlgebra (j ≫ sY) y) a := by
  have key := Scheme.Hom.germ_stalkMap j ⊤ y trivial
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫ (Y.presheaf.germ ⊤ (j.base y) trivial ≫
      j.stalkMap y)).hom a = ((Scheme.ΓSpecIso (.of k)).inv ≫ (sY.appTop ≫ j.appTop) ≫
      T.presheaf.germ ⊤ y trivial).hom a
  rw [key]
  rfl




end Helpers_lem_bnv_plt_section_adjunction_exists
