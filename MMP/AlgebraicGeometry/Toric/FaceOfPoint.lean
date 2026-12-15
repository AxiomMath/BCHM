module
public import Mathlib.AlgebraicGeometry.Scheme
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.ToricBoundary

/-!
# The face of a point of the spectrum of a monoid algebra

Let `k` be a commutative ring, `Q` a commutative additive monoid and `x` a point of
`Spec (AddMonoidAlgebra k Q)`. For `q : Q`, the monomial `AddMonoidAlgebra.of' k Q q` vanishes at
`x` exactly when `AddMonoidAlgebra.of' k Q q` lies in the prime ideal `x.asIdeal`. The *face* of
`x` is the set of all `q : Q` with `AddMonoidAlgebra.of' k Q q ∉ x.asIdeal`. The face of `x` is a
submonoid of `Q`, because `AddMonoidAlgebra.of' k Q 0 = 1`, `AddMonoidAlgebra.of' k Q (p + q)` is
the product of `AddMonoidAlgebra.of' k Q p` and `AddMonoidAlgebra.of' k Q q`, and `x.asIdeal` is
prime. The face of `x` is also a face of `Q`: if `p + q` lies in the face of `x`, then `p` and `q`
lie in the face of `x`, because `x.asIdeal` is an ideal.

## Main definitions

* `faceOfPoint k Q x`: for a point `x` of `Spec (AddMonoidAlgebra k Q)`, the submonoid of all
  `q : Q` with `AddMonoidAlgebra.of' k Q q ∉ x.asIdeal`.

## Implementation notes

* [ATW_relative] considers the face of `x` only for `k = ℂ`, a toric monoid `Q`
  (`IsToricAddMonoid`) and a closed point `x` (a point `x` with `x.asIdeal` maximal);
  `faceOfPoint k Q x` is defined for every commutative ring `k`, every commutative additive monoid
  `Q` and every point `x`.
* `faceOfPoint k Q x` is an `AddSubmonoid Q`; the type `AddSubmonoid Q` does not record that
  `faceOfPoint k Q x` is a face of `Q`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open AlgebraicGeometry

@[expose] public section

namespace MMP

/-- The *face* of a point `x` of `Spec (AddMonoidAlgebra k Q)`: the submonoid of all `q : Q` whose
monomial `AddMonoidAlgebra.of' k Q q` does not lie in the prime ideal `x.asIdeal`. -/
@[mmp "def_tzn1_qt_face_of_point"]
public noncomputable def faceOfPoint (k : Type*) [CommRing k] (Q : Type*) [AddCommMonoid Q]
    (x : Spec (.of (AddMonoidAlgebra k Q))) : AddSubmonoid Q where
  carrier := {q | AddMonoidAlgebra.of' k Q q ∉ x.asIdeal}
  zero_mem' := by
    simpa [AddMonoidAlgebra.of', ← AddMonoidAlgebra.one_def] using
      x.asIdeal.ne_top_iff_one.mp x.isPrime.ne_top
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, AddMonoidAlgebra.of'] at *
    rw [← mul_one (1 : k), ← AddMonoidAlgebra.single_mul_single]
    exact fun h => (x.isPrime.mem_or_mem h).elim ha hb

/-- `q` lies in the face of `x` exactly when the monomial `AddMonoidAlgebra.of' k Q q` is not in
`x.asIdeal`. -/
@[simp]
public theorem mem_faceOfPoint_iff {k : Type*} [CommRing k] {Q : Type*} [AddCommMonoid Q]
    {x : Spec (.of (AddMonoidAlgebra k Q))} {q : Q} :
    q ∈ faceOfPoint k Q x ↔ AddMonoidAlgebra.of' k Q q ∉ x.asIdeal := Iff.rfl

end MMP

end
