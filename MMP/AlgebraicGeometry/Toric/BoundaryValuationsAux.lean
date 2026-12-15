module

public import Mathlib
public import MMP.Attr

/-!
Additivity of the monomial embedding, used to compute the boundary valuations of a toric monoid
(`MMP/AlgebraicGeometry/Toric/BoundaryValuations.lean`).
-/

@[expose] public section

namespace MMP.ToricBoundaryValuations

universe u

open AlgebraicGeometry TopologicalSpace




lemma of'_add {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (p q : Q) :
    AddMonoidAlgebra.of' k Q (p + q) = AddMonoidAlgebra.of' k Q p * AddMonoidAlgebra.of' k Q q := by
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

lemma of'_ne_zero {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (q : Q) :
    AddMonoidAlgebra.of' k Q q ≠ 0 := by
  rw [AddMonoidAlgebra.of'_apply]
  exact AddMonoidAlgebra.single_ne_zero.2 one_ne_zero




end MMP.ToricBoundaryValuations
