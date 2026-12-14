module
public import MMP.AlgebraicGeometry.MMP.Fourfold.StableBase

/-!
# The relative fixed divisor of an integral divisor

Let `π : X ⟶ Z` be a morphism from a normal variety `X` and `D` an integral divisor on `X`. A
prime divisor `G` of `X` is a *component of the fixed divisor `Fix(D/Z)`* if for every open
`V ⊆ Z` containing the generic point `π(η_G)` of `closure π(G)` and every nonzero section `φ` of
`𝒪_X(D)` over `π⁻¹V`, the coefficient `ord_G(φ) + coeff_G(D)` of `G` in `div(φ) + D` is positive.

## Main definitions

* `Mori.Divisor.fixedDivisorOver`: the set of prime divisors that are components of `Fix(D/Z)`.

## Implementation notes

The condition is that the relative fixed multiplicity `Fourfold.relativeFixedMultiplicity` of
`D` at `G`, the infimum over the open neighbourhoods `V` of `π(η_G)` and the nonzero sections
`φ ∈ 𝒪_X(D)(π⁻¹V)` of the coefficient of `G` in `div(φ) + D`, is positive. As `ℕ∞` is well
ordered, this infimum is positive exactly when every such coefficient is at least `1`. If there is
no nonzero section over any such `π⁻¹V`, the infimum is `⊤` and every prime divisor is a component.

The definition assumes neither that `π` is projective nor that `D` is Cartier.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace Divisor

variable {X Z : Scheme.{u}} [CompactSpace X] [IsLocallyNoetherian X] [IsNormal X]

/-- The components of the *fixed divisor* `Fix(D/Z)` of an integral divisor `D` on `X` over `Z`
along `π : X ⟶ Z`: the prime divisors `G` such that for every open `V ⊆ Z` containing `π(η_G)`
and every nonzero section `φ` of `𝒪_X(D)` over `π⁻¹V`, the coefficient of `G` in `div(φ) + D` is
positive, that is, the relative fixed multiplicity of `D` at `G` is positive. -/
@[mmp "def_bqp_relative_fixed_divisor"]
public abbrev fixedDivisorOver (π : X ⟶ Z) (D : Divisor X) :
    Set (MMP.Mori.PrimeDivisor X) :=
  {G | 0 < MMP.Fourfold.relativeFixedMultiplicity π D G}

end Divisor

end MMP.Mori

end
