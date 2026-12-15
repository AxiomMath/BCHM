module
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.Defs
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree

/-!
# Nakayama's numerical order `σ_E(D)`

Let `X` be a normal variety over a field `k`, `D` an `ℝ`-divisor on `X` and `E` a divisor over
`X`. Nakayama's *numerical order* of `D` along `E` is
`σ_E(D) = sup {o_E(D + A) | A an ample ℝ-divisor on X} ∈ [0, +∞]`,
the supremum of the asymptotic orders `o_E(D + A)` (`Mori.DivisorOver.asymptoticOrder`) of the
ample perturbations of `D`.

## Main definitions

* `Mori.DivisorOver.sigma`: the numerical order `σ_E(D)`.

## Implementation notes

Ampleness of an `ℝ`-divisor `A` on `X` is `Flips.IsRelativelyAmple` for the structure morphism
`X ⟶ Spec k`: `A` is a positive real combination of ample Cartier divisors. The supremum is taken
in `ℝ≥0∞ = [0, +∞]`; it is `0` if `X` carries no ample `ℝ`-divisor, a case that does not occur for
projective `X`.

Nakayama defines `σ_E(D)` on a smooth projective complex variety. `Mori.DivisorOver.sigma` is
defined for a locally Noetherian, quasi-compact, normal scheme `X` over a field `k`, the setting
of `Mori.DivisorOver.asymptoticOrder`.

## References

* N. Nakayama, *Zariski-decomposition and abundance*, MSJ Memoirs 14 (2004), §III.1
-/

@[expose] noncomputable section

open CategoryTheory AlgebraicGeometry

open scoped ENNReal

universe u

namespace MMP.Mori.DivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- Nakayama's *numerical order* `σ_E(D) = sup {o_E(D + A) | A ample} ∈ [0, +∞]` of an
`ℝ`-divisor `D` on `X` along a divisor `E` over `X`: the supremum of the asymptotic orders
`o_E(D + A)` over the ample `ℝ`-divisors `A` on `X`. -/
@[mmp "def_nak_sigma"]
public def sigma (E : DivisorOver k sX) (D : RDivisor X) : ℝ≥0∞ :=
  ⨆ (A : RDivisor X) (_ : Flips.IsRelativelyAmple sX A), E.asymptoticOrder (D + A)

end MMP.Mori.DivisorOver

end
