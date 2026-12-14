module

public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Variety.SmoothTopForms

/-!
# Exceptional push-forwards and smooth varieties

Two facts used when passing from a variety `X` to a log resolution `π : Y ⟶ X`.

The birational transform `π_*` of a divisor on `Y` only sees the prime divisors of `Y` that are
not exceptional over `X`: an exceptional prime divisor is mapped into a subvariety of
codimension at least two, so it has no transform. Hence `π_* E = 0` for every divisor `E` on `Y`
supported on prime divisors exceptional over `X`.

A variety over a field `k` is a smooth variety exactly when its smooth locus is all of it.

## Main results

* `MMP.Flips.transformDivisor_eq_zero_of_forall_isExceptionalPrimeDivisor`: the push-forward of
  a divisor supported on exceptional prime divisors vanishes.
* `MMP.Mori.isSmoothVariety_iff_isSmoothScheme`: a variety is smooth exactly when it is smooth in
  the sense of `MMP.Mori.IsSmoothScheme`.

## Implementation notes

The vanishing of the push-forward holds for divisors with coefficients in any additive
commutative monoid, and needs neither properness nor birationality of `π`: only that `Y` is
reduced and `X` is a normal variety.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- A variety over `k` is a smooth variety exactly when it is smooth in the sense of
`IsSmoothScheme`, i.e. when its smooth locus is all of `X`. -/
theorem isSmoothVariety_iff_isSmoothScheme (f : X ⟶ Spec (.of k)) :
    IsSmoothVariety k f ↔ AlgebraicGeometry.IsVariety k f ∧ IsSmoothScheme f := by
  rw [isSmoothVariety_iff]
  exact and_congr_right fun _ => (isSmoothScheme_iff f).symm

end MMP.Mori

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

open Helpers_lem_bqp_exceptional_contracted in
/-- **Exceptional divisors push forward to zero.** Let `X` be a normal variety over `k` and
`π : Y ⟶ X` a morphism from a reduced scheme. A divisor `E` on `Y` whose coefficients vanish
off the prime divisors exceptional over `X` has birational transform `π_* E = 0`. -/
theorem transformDivisor_eq_zero_of_forall_isExceptionalPrimeDivisor
    {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) [IsReduced Y] {π : Y ⟶ X}
    {R : Type*} [AddCommMonoid R] {E : DivisorWithCoeffs R Y}
    (hE : ∀ Q, ¬ IsExceptionalPrimeDivisor sX π Q → E Q = 0) :
    RationalMap.transformDivisor (X := Y) π.toRationalMap E = 0 := by
  classical
  rw [← Finsupp.sum_single E, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun P hP => RationalMap.transformDivisor_single_of_eq_none
    (transformPrimeDivisor_eq_none_of_isExceptionalPrimeDivisor' sX hX π ?_) _
  by_contra h
  exact Finsupp.mem_support_iff.mp hP (hE P h)

end MMP.Flips
