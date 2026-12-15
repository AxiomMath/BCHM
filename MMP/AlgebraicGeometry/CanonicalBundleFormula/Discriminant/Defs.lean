module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Defs

/-!
# The discriminant of a fibration

Let `X` be a normal variety of dimension `n` over a field `k`, with structure morphism
`sX : X ⟶ Spec k`, let `f : X ⟶ Y` be a morphism to a normal scheme `Y`, let `K` be a canonical
divisor of `X` and `B` an `ℝ`-divisor on `X`. For a prime divisor `P` of `Y` let
`λ_P = lcThresholdOver sX f n K B P` be the log canonical threshold of `(X, B)` over `P`: the
supremum of the reals `t` for which `(X, B + t f^*P)` is sub-lc over a neighbourhood of the generic
point of `P`, and `1` when these `t` form an empty or unbounded set. The *discriminant* of
`f : (X, B) → Y` is the formal sum `B_Y = ∑_P (1 - λ_P) P` over all prime divisors `P` of `Y`, that
is, the function `P ↦ 1 - λ_P` on the prime divisors of `Y`.

## Main definitions

* `Flips.discriminant`: the discriminant `B_Y` of `f : (X, B) → Y`, as a function on the prime
  divisors of `Y`.

## Implementation notes

A formal sum over all prime divisors of `Y` is a function `Mori.PrimeDivisor Y → ℝ`, so sums,
differences and the order `≤` of such formal sums are the pointwise ones of Mathlib's `Pi`
instances, i.e. they are taken coefficientwise. When only finitely many coefficients are non-zero,
the discriminant defines an `ℝ`-divisor of `Y` via `Finsupp.ofSupportFinite`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- The *discriminant* `B_Y = ∑_P (1 - λ_P) P` of `f : (X, B) → Y`, where `K` is a canonical
divisor of `X` of dimension `n` and `λ_P = lcThresholdOver sX f n K B P` is the threshold of
`(X, B)` over the prime divisor `P` of `Y`. It is the formal sum over all prime divisors of `Y`,
given by its coefficient function `P ↦ 1 - λ_P`. -/
@[mmp "def_cbf_discriminant"]
public noncomputable def discriminant {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
    (f : X ⟶ Y) (n : ℕ) (K : Divisor X) (B : RDivisor X) : Mori.PrimeDivisor Y → ℝ :=
  fun P => 1 - lcThresholdOver sX f n K B P

/-- The coefficient of the discriminant at a prime divisor `P` of `Y` is `1 - λ_P`. -/
@[simp]
public theorem discriminant_apply {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
    (f : X ⟶ Y) (n : ℕ) (K : Divisor X) (B : RDivisor X) (P : Mori.PrimeDivisor Y) :
    discriminant sX f n K B P = 1 - lcThresholdOver sX f n K B P :=
  rfl

end MMP.Flips
