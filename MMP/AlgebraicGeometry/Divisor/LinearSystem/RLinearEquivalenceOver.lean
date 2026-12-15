module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
public import MMP.AlgebraicGeometry.Intersection.InvertibleSheafCurveDegree

/-!
# `ℝ`-linear equivalence over a base

Let `π : X ⟶ U` be a morphism from a normal scheme `X` to a scheme `U`. Two `ℝ`-divisors
`D, D'` on `X` are *`ℝ`-linearly equivalent over `U`*, written `D ∼_{ℝ,U} D'`, if
`D - D' = ∑ᵢ rᵢ div(φᵢ) + ∑ⱼ sⱼ Lⱼ` for finitely many real numbers `rᵢ, sⱼ`, units `φᵢ` of the
ring of rational functions of `X` with principal divisors `div(φᵢ)`, and Cartier divisors `Lⱼ` on
`X` whose divisorial sheaves `𝒪_X(Lⱼ)` are isomorphic to pull-backs `π^* 𝒩ⱼ` of invertible
`𝒪_U`-modules `𝒩ⱼ`.

## Main definitions

* `RDivisor.RLinearlyEquivalentOver`: the relation `D ∼_{ℝ,U} D'` of `ℝ`-linear equivalence
  over `U` along `π`.

## Implementation notes

In Definition 3.1.1(3) of [BCHM], `X` is a normal complex variety and `U` is a complex variety.
Since `ℝ`-linear equivalence over `U` involves only principal divisors and divisorial sheaves on
`X`, `RLinearlyEquivalentOver` takes `X` to be a locally Noetherian, quasi-compact normal scheme
and `U` an arbitrary scheme. The principal summands and the pulled-back summands are indexed by
`Fin k` and `Fin l` for some natural numbers `k` and `l`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Definition 3.1.1(3)][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- `ℝ`-divisors `D, D'` on `X` are *`ℝ`-linearly equivalent over `U`* along `π : X ⟶ U`,
`D ∼_{ℝ,U} D'`, if `D - D' = ∑ᵢ rᵢ div(φᵢ) + ∑ⱼ sⱼ Lⱼ` for real numbers `rᵢ, sⱼ`, units `φᵢ` of
the rational functions of `X`, and Cartier divisors `Lⱼ` such that each divisorial sheaf
`𝒪_X(Lⱼ)` is isomorphic to `π^* 𝒩ⱼ` for an invertible `𝒪_U`-module `𝒩ⱼ`. -/
@[expose, mmp "def_voc_linear_equivalence_over"]
public def RLinearlyEquivalentOver (π : X ⟶ U) (D D' : RDivisor X) : Prop :=
  ∃ (k l : ℕ) (r : Fin k → ℝ) (φ : Fin k → (RationalFunctions X)ˣ) (s : Fin l → ℝ)
    (L : Fin l → Divisor X),
    (∀ j, (L j).IsCartier ∧ ∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
      Nonempty ((L j).divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩)) ∧
    D - D' = ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i)) +
      ∑ j, s j • Divisor.toRDivisor (L j)

end RDivisor

end MMP.Mori
