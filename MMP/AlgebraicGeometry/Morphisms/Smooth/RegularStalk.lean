module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Divisor.SmoothRDivisors

/-!
# Local rings at smooth points are regular

For a scheme `X` over a field `k` with structure morphism `f : X ⟶ Spec k`, the stalk
`X.presheaf.stalk x` at a point `x` of the smooth locus `smoothLocus f`, not necessarily closed, is
a regular local ring. A point `x` of `X` lies in `smoothLocus f` when some open neighbourhood `U`
of `x` has `U.ι ≫ f` smooth.

## Main results

* `isRegularLocalRing_stalk_of_mem_smoothLocus`: the local ring at a point of the smooth locus
  `smoothLocus f` of `f : X ⟶ Spec k` is a regular local ring.

## Implementation notes

The base field `k` is arbitrary and `X` carries no finiteness hypothesis: if `U.ι ≫ f` is smooth
for an open neighbourhood `U` of `x`, then `U.ι ≫ f` is locally of finite presentation.

## References

* [Stacks Project, Tag 00TT](https://stacks.math.columbia.edu/tag/00TT)
-/

open AlgebraicGeometry CategoryTheory

namespace MMP.Mori

universe u

/-- The local ring of a scheme `X` over a field `k` at a point (not necessarily closed) of the
smooth locus of the structure morphism `f : X ⟶ Spec k` is a regular local ring. -/
@[mmp "lem_tsr_lib_smooth_regular"]
public theorem isRegularLocalRing_stalk_of_mem_smoothLocus {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) {x : X} (hx : x ∈ smoothLocus f) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨U, hxU, hU⟩ := mem_smoothLocus_iff.mp hx
  have : Smooth (U.ι ≫ f) := hU
  have := isRegularLocalRing_stalk_of_smooth_over_field (U.ι ≫ f) ⟨x, hxU⟩
  exact IsRegularLocalRing.of_ringEquiv (U.stalkIso ⟨x, hxU⟩).commRingCatIsoToRingEquiv

end MMP.Mori
