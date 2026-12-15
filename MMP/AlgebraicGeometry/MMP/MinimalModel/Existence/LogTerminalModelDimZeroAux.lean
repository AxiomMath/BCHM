module

public import Mathlib
public import MMP.Attr

/-!
The rational map of the identity is the identity, used for the existence of log terminal models in
dimension zero (`MMP/AlgebraicGeometry/MMP/MinimalModel/Existence/LogTerminalModelDimZero.lean`).
-/

@[expose] public section

namespace MMP.LogTerminalModelDimZero

open CategoryTheory AlgebraicGeometry




/-- The identity partial isomorphism defines the identity rational map. -/
theorem toRationalMap_refl (X : Scheme.{0}) :
    (Scheme.PartialIso.refl X).toRationalMap = Scheme.RationalMap.id X := by
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  exact ⟨⊤, dense_univ, le_rfl, le_rfl, by
    simp [Scheme.PartialMap.restrict, Scheme.PartialMap.id]
    rfl⟩

end MMP.LogTerminalModelDimZero
