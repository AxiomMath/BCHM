module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.Surface.LogDiscrepancyVector

/-!
Helpers of card `lem_bcv_scaling_centre_projective`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_scaling_centre_projective` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_scaling_centre_projective

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero
open MMP.Mori






/-- The structure morphism of an integral `k`-scheme restricted to the generic point is `Spec`
of the structure map `k → k(X)`. -/
theorem fromSpecStalk_genericPoint_comp {k : Type u} [Field k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X] :
    letI := functionFieldAlgebra sX
    X.fromSpecStalk (genericPoint X) ≫ sX =
      Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)) := by
  have h1 := Scheme.toSpecΓ_naturality sX
  rw [← SpecMap_ΓSpecIso_hom] at h1
  have h2 : sX = X.toSpecΓ ≫ Spec.map sX.appTop ≫ Spec.map (Scheme.ΓSpecIso (.of k)).inv := by
    rw [← Category.assoc, ← h1, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
      Category.comp_id]
  conv_lhs => rw [h2]
  rw [← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp, ← Spec.map_comp]
  rfl


end Helpers_lem_bcv_scaling_centre_projective
