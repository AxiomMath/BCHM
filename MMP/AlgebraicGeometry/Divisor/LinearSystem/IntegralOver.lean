module

public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf

/-!
# The linear system of an integral divisor over a base

Let `π : X ⟶ U` be a morphism from a normal variety `X` to a variety `U` and `M` an integral
divisor on `X`. The *linear system of `M` over `U`* is the set `|M/U|` of effective integral
divisors `M' ≥ 0` on `X` with `M' - M = div(φ) + L` for a unit `φ` of the rational functions of
`X` and a Cartier divisor `L` on `X` whose divisorial sheaf `𝒪_X(L)` is isomorphic to a pull-back
`π^* 𝒩` of an invertible `𝒪_U`-module `𝒩`.

## Main definitions

* `Divisor.linearSystemOver`: the linear system `|M/U|`.
* `Divisor.mem_linearSystemOver_iff`: membership characterisation.

## Implementation notes

Birkar–Cascini–Hacon–McKernan take `X` to be a normal complex variety [BCHM]. Here `X` is a
locally Noetherian, quasi-compact normal scheme and `U` is an arbitrary scheme, since the
definition only uses the principal divisors and the divisorial sheaves of `X`. Effectivity
`M' ≥ 0` is the coefficientwise order on divisors.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.5][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace Divisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- The *linear system* `|M/U|` of an integral divisor `M` on `X` over `U` along `π : X ⟶ U`:
the set of effective divisors `M' ≥ 0` with `M' - M = div(φ) + L` for a unit `φ` of the rational
functions of `X` and a Cartier divisor `L` whose divisorial sheaf `𝒪_X(L)` is isomorphic to
`π^* 𝒩` for an invertible `𝒪_U`-module `𝒩`. -/
@[expose, mmp "def_bpr_integral_linear_system"]
public def linearSystemOver (π : X ⟶ U) (M : Divisor X) : Set (Divisor X) :=
  {M' | 0 ≤ M' ∧ ∃ (φ : (RationalFunctions X)ˣ) (L : Divisor X),
    (L.IsCartier ∧ ∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
      Nonempty (L.divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩)) ∧
    M' - M = principalDivisor φ + L}

/-- `M'` lies in the linear system `|M/U|` iff `M' ≥ 0` and `M' - M = div(φ) + L` for a unit `φ`
of the rational functions and a Cartier divisor `L` whose divisorial sheaf is isomorphic to a
pull-back `π^* 𝒩` of an invertible `𝒪_U`-module `𝒩`. -/
public theorem mem_linearSystemOver_iff {π : X ⟶ U} {M M' : Divisor X} :
    M' ∈ linearSystemOver π M ↔
      0 ≤ M' ∧ ∃ (φ : (RationalFunctions X)ˣ) (L : Divisor X),
        (L.IsCartier ∧ ∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
          Nonempty (L.divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩)) ∧
        M' - M = principalDivisor φ + L := Iff.rfl

end Divisor

end MMP.Mori
