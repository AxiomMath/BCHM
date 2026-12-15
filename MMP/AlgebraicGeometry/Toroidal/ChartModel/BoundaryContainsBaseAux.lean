module

public import Mathlib
public import MMP.Attr

/-!
Closures of generic points, used to show that the boundary of the chart model contains the base
boundary (`MMP/AlgebraicGeometry/Toroidal/ChartModel/BoundaryContainsBase.lean`).
-/

@[expose] public section

namespace MMP.ChartModelBoundaryContainsBase

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry





lemma closure_single_eq_top (r : ℕ) :
    AddSubmonoid.closure (Set.range fun i : ULift.{u} (Fin r) => Finsupp.single i 1 :
      Set (ULift.{u} (Fin r) →₀ ℕ)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  clear * -
  induction f using Finsupp.induction with
  | zero => exact zero_mem _
  | single_add a b f _ _ ih =>
    refine add_mem ?_ ih
    have : (Finsupp.single a b : ULift.{u} (Fin r) →₀ ℕ) = b • Finsupp.single a 1 := by
      simp
    rw [this]
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self
      (f := fun i : ULift.{u} (Fin r) => (Finsupp.single i 1 : ULift.{u} (Fin r) →₀ ℕ)) a)) b


end MMP.ChartModelBoundaryContainsBase
