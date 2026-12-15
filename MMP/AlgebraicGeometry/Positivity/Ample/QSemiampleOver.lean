module

public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts

/-!
# `ℚ`-semiample `ℚ`-divisors over a base

For a morphism of schemes `π : X ⟶ U` with `X` normal, a `ℚ`-divisor `D` on `X` is
*`ℚ`-semiample over `U`* if there is an integer `m > 0` such that `mD` is an integral Cartier
divisor `M` which is `π`-free: the counit `π^* π_* 𝒪_X(M) → 𝒪_X(M)` of the adjunction
`π^* ⊣ π_*` is surjective. When `X` is a scheme over a field `k`, `U = Spec k` and `π` is the
structure morphism of `X`, `D` is called *`ℚ`-semiample*.

## Main definitions

* `Mori.QDivisor.IsQSemiampleOver`: `ℚ`-semiampleness of a `ℚ`-divisor over a base.

## Implementation notes

* `Mori.QDivisor.IsQSemiampleOver` is stated for any morphism `π` from a locally Noetherian
  normal scheme, with no properness of `π` and no hypothesis on `U`. No `ℚ`-Cartier hypothesis on
  `D` is imposed, since it follows from `mD` being Cartier.
* `π`-freeness of the Cartier divisor `M` is read on its divisorial sheaf `𝒪_X(M)`
  (`Fourfold.IsRelativelyFreeDivisor`). For a Weil divisor `M` which is the divisor of a Cartier
  divisor `R`, the sheaves `𝒪_X(M)` and `𝒪_X(R)` are isomorphic, so
  `Fourfold.IsRelativelyFreeDivisor π M` is equivalent to `Mori.IsRelativelyFreeCartier π R`.
* Absolute `ℚ`-semiampleness of a divisor on a scheme `X` over a field `k` is
  `Mori.QDivisor.IsQSemiampleOver` for the structure morphism `X ⟶ Spec k`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.QDivisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

/-- A `ℚ`-divisor `D` on a normal scheme `X` is *`ℚ`-semiample over `U`*, for a morphism
`π : X ⟶ U`, if there is an integer `m > 0` such that `mD` is an integral Cartier divisor `M`
which is `π`-free: the counit `π^* π_* 𝒪_X(M) → 𝒪_X(M)` is surjective. For `X` a scheme over a
field `k` and `π : X ⟶ Spec k` the structure morphism, `D` is called *`ℚ`-semiample*. -/
@[expose, mmp "def_voc_q_semiample"]
public def IsQSemiampleOver (π : X ⟶ U) (D : QDivisor X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ M : Divisor X, Divisor.toQDivisor M = (m : ℤ) • D ∧ M.IsCartier ∧
    MMP.Fourfold.IsRelativelyFreeDivisor π M

end MMP.Mori.QDivisor
