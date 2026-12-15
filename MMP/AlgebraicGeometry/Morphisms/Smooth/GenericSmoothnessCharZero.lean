module
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import MMP.Attr

/-!
# Reduced schemes of finite type in characteristic zero are generically smooth

Let `K` be a field of characteristic `0` and `Z` a reduced scheme, locally of finite type
over `K`. Then the smooth locus of the structure morphism `Z ⟶ Spec K` is a dense open
subset of `Z`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isOpen_dense_smoothLocus_of_charZero`: the smooth locus of a
  morphism `f : Z ⟶ Spec K`, locally of finite type, with `Z` reduced and `K` of
  characteristic zero, is open and dense.

## Implementation notes

The smooth locus is Mathlib's `AlgebraicGeometry.Scheme.Hom.smoothLocus`, the set of points
whose stalk map is formally smooth; for a morphism locally of finite presentation this is the
set of points admitting an open neighbourhood on which the morphism is smooth. Finite type over
a field gives local finite presentation since `Spec K` is Noetherian. Only local finite type is
assumed: quasi-compactness plays no role. A field of characteristic zero is perfect, so the
result follows from `AlgebraicGeometry.Scheme.Hom.dense_smoothLocus_of_perfectField`.
-/

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- Over a field of characteristic zero, the smooth locus of a reduced scheme locally of finite
type is a dense open subset. -/
@[mmp "lem_msp_stacks_reduced_generically_smooth"]
public theorem isOpen_dense_smoothLocus_of_charZero {K : Type u} [Field K] [CharZero K]
    {Z : Scheme.{u}} [IsReduced Z] (f : Z ⟶ Spec (.of K)) [LocallyOfFiniteType f] :
    IsOpen (f.smoothLocus : Set Z) ∧ Dense (f.smoothLocus : Set Z) :=
  ⟨f.smoothLocus.isOpen, f.dense_smoothLocus_of_perfectField⟩

end AlgebraicGeometry.Scheme.Hom
