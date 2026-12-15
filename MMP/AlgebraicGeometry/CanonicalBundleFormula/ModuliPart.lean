module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.Defs

/-!
# The moduli part of a klt-trivial fibration

Let `f : (X, B) → Y` be a klt-trivial fibration with data `(r, φ, D)` (`IsKltTrivialFibration`),
so that `K_X + B + (1/r) div_X(φ) = f^*D`, and let `B_Y` be its discriminant (`discriminant`). For
a canonical divisor `K_Y = div_Y(ω)` of `Y`, the *moduli part* is the formal sum
`M_Y = D - K_Y - B_Y` over the prime divisors of `Y`; thus `K_Y + B_Y + M_Y = D`.

## Main definitions

* `moduliPart`: the moduli part `M_Y = D - K_Y - B_Y` of `f : (X, B) → Y`, as a function on the
  prime divisors of `Y`.

## Implementation notes

The moduli part is a formal sum over all prime divisors of `Y`, that is, a function
`Mori.PrimeDivisor Y → ℝ`, and `D - K_Y - B_Y` is the pointwise difference of `Pi` instances, with
`D` and `K_Y` regarded through their coefficient functions as `ℝ`-divisors. The definition takes
the canonical divisors `K_X` and `K_Y` themselves rather than the forms they are the divisors of,
and imposes no hypothesis on `f`, `B`, `D` or `K_Y`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- The *moduli part* `M_Y = D - K_Y - B_Y` of `f : (X, B) → Y`, where `K` is a canonical divisor
of `X` of dimension `n`, `D` is a `ℚ`-divisor on `Y` (with `K_X + B + (1/r) div_X(φ) = f^*D` for a
klt-trivial fibration), `K_Y` is a canonical divisor of `Y` and `B_Y = discriminant sX f n K B` is
the discriminant. It is the formal sum over all prime divisors of `Y`, given by its coefficient
function, so that `K_Y + B_Y + M_Y = D` coefficientwise. -/
@[mmp "def_cbf_moduli_part"]
public noncomputable def moduliPart {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
    (f : X ⟶ Y) (n : ℕ) (K : Divisor X) (B : RDivisor X) (D : QDivisor Y) (KY : Divisor Y) :
    Mori.PrimeDivisor Y → ℝ :=
  ⇑(QDivisor.toRDivisor D) - ⇑(Divisor.toRDivisor KY) - discriminant sX f n K B

/-- The coefficient of the moduli part at a prime divisor `P` of `Y` is the coefficient of `D`,
minus that of `K_Y`, minus that of the discriminant `B_Y`. -/
@[simp]
public theorem moduliPart_apply {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
    (f : X ⟶ Y) (n : ℕ) (K : Divisor X) (B : RDivisor X) (D : QDivisor Y) (KY : Divisor Y)
    (P : Mori.PrimeDivisor Y) :
    moduliPart sX f n K B D KY P =
      (⇑(QDivisor.toRDivisor D)) P - (⇑(Divisor.toRDivisor KY)) P -
        discriminant sX f n K B P :=
  rfl

end MMP.Flips
