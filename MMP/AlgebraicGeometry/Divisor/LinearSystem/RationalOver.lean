module
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.QLinearEquivalenceOver

/-!
# The rational linear system of a `ℚ`-divisor over a base

Let `π : X ⟶ U` be a morphism from a normal variety `X` and `D` a `ℚ`-divisor on `X`. The
*rational linear system of `D` over `U`* is the set
`|D/U|_ℚ = {C | C ≥ 0, C ∼_{ℚ,U} D}` of effective `ℚ`-divisors on `X` that are `ℚ`-linearly
equivalent to `D` over `U`.

## Main definitions

* `QDivisor.rationalLinearSystemOver`: the set `|D/U|_ℚ` of `ℚ`-divisors.
* `QDivisor.mem_rationalLinearSystemOver_iff`: membership characterisation.

## Implementation notes

[BCHM] takes `π` to be a projective morphism of normal complex varieties.
`QDivisor.rationalLinearSystemOver` allows any morphism `π : X ⟶ U` from a locally Noetherian,
quasi-compact normal scheme `X`, matching the hypotheses of `RDivisor.QLinearlyEquivalentOver`,
which defines `∼_{ℚ,U}`. As `RDivisor.QLinearlyEquivalentOver` is a relation on `ℝ`-divisors,
`C ∼_{ℚ,U} D` is stated for the images of `C` and `D` under `QDivisor.toRDivisor`. Effectivity
`C ≥ 0` is the coefficientwise order on `ℚ`-divisors.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.5][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace QDivisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- The *rational linear system* `|D/U|_ℚ` of a `ℚ`-divisor `D` on `X` over `U` along
`π : X ⟶ U`: the set of effective `ℚ`-divisors `C ≥ 0` on `X` with `C ∼_{ℚ,U} D`. -/
@[expose, mmp "def_bpr_rational_linear_system"]
public def rationalLinearSystemOver (π : X ⟶ U) (D : QDivisor X) : Set (QDivisor X) :=
  {C | 0 ≤ C ∧ RDivisor.QLinearlyEquivalentOver π C.toRDivisor D.toRDivisor}

/-- `C` lies in the rational linear system `|D/U|_ℚ` iff `C ≥ 0` and `C ∼_{ℚ,U} D`. -/
public theorem mem_rationalLinearSystemOver_iff {π : X ⟶ U} {D C : QDivisor X} :
    C ∈ rationalLinearSystemOver π D ↔
      0 ≤ C ∧ RDivisor.QLinearlyEquivalentOver π C.toRDivisor D.toRDivisor := Iff.rfl

end QDivisor

end MMP.Mori
