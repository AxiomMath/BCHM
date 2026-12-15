module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Variety.SmoothTopForms

/-!
Helpers of card `prop_bnv_absolute`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `prop_bnv_absolute` is a card.
-/

@[expose] public section

namespace Helpers_prop_bnv_absolute

open CategoryTheory AlgebraicGeometry
open MMP.Mori




/-- A scheme of topological Krull dimension `0` has no prime divisors. -/
theorem isEmpty_primeDivisor_of_topologicalKrullDim_eq_zero {X : Scheme.{0}}
    (h : topologicalKrullDim X = 0) : IsEmpty (MMP.Mori.PrimeDivisor X) := by
  refine ⟨fun D => ?_⟩
  have h1 : codimension (TopologicalSpace.IrreducibleCloseds.closureSingleton D.genericPoint)
      = 1 := D.codimension_closureSingleton_genericPoint
  have h2 := Order.coheight_le_krullDim
    (TopologicalSpace.IrreducibleCloseds.closureSingleton D.genericPoint)
  have h3 : ((Order.coheight
      (TopologicalSpace.IrreducibleCloseds.closureSingleton D.genericPoint) : ℕ∞) :
        WithBot ℕ∞) = 1 := by
    have : Order.coheight
      (TopologicalSpace.IrreducibleCloseds.closureSingleton D.genericPoint) = 1 := h1
    rw [this]; rfl
  rw [h3] at h2
  change (1 : WithBot ℕ∞) ≤ topologicalKrullDim X at h2
  rw [h] at h2
  exact absurd h2 (by decide)

end Helpers_prop_bnv_absolute
