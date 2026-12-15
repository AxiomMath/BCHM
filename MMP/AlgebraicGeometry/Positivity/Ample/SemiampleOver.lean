module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs

/-!
# Semiample `ℝ`-divisors over a base

Let `π : X ⟶ U` be a proper morphism from a normal variety `X` to a variety `U`. An
`ℝ`-Cartier divisor `D` on `X` is *semiample over `U`* (*`π`-semiample*) if there are a normal
variety `Y`, a proper morphism `ψ : Y ⟶ U`, a dominant morphism `f : X ⟶ Y` with `f ≫ ψ = π`,
an `ℝ`-Cartier divisor `H` on `Y` ample over `U` (for `ψ`) and a pull-back `f^*H` of `H` along
`f` such that `D ∼_{ℝ,U} f^*H`. An `ℝ`-Cartier divisor on `X` semiample over `Spec ℂ` is called
*semiample*.

## Main definitions

* `Mori.RDivisor.IsSemiampleOver`: `D` is semiample over `U` along `π`.

## Implementation notes

Here `X` is a locally Noetherian, quasi-compact normal scheme and `U` is an arbitrary scheme;
`IsSemiampleOver` does not assume that `π` is proper. The scheme `Y` is likewise a locally
Noetherian, quasi-compact normal scheme, in the same universe as `X`. When `X` and `U` are
varieties over `ℂ`, so is `Y`: it is of finite type and separated over `ℂ` because `ψ` is proper,
and it is irreducible because `f` is dominant, hence integral because `Y` is normal.

Relative ampleness of `H` is `Flips.IsRelativelyAmple ψ H`, and "`G` is a pull-back of `H` along
`f`" is `Flips.IsRCartierPullback f H G`, which requires `H` to be `ℝ`-Cartier. Semiampleness over
`Spec ℂ` is `IsSemiampleOver` applied to a morphism `X ⟶ Spec ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Definition 3.1.1(3)][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- An `ℝ`-divisor `D` on `X` is *semiample over `U`* along `π : X ⟶ U` if there are a normal
scheme `Y`, a proper morphism `ψ : Y ⟶ U` and a dominant morphism `f : X ⟶ Y` with
`f ≫ ψ = π`, an `ℝ`-Cartier divisor `H` on `Y` which is `ψ`-ample, and a pull-back `G = f^*H`
of `H` along `f`, such that `D ∼_{ℝ,U} G`. -/
@[expose, mmp "def_voc_semiample"]
public def IsSemiampleOver (π : X ⟶ U) (D : RDivisor X) : Prop :=
  ∃ (Y : Scheme.{u}) (_ : IsLocallyNoetherian Y) (_ : CompactSpace Y) (_ : IsNormal Y)
    (ψ : Y ⟶ U) (f : X ⟶ Y) (H : RDivisor Y) (G : RDivisor X),
    IsProper ψ ∧ IsDominant f ∧ f ≫ ψ = π ∧ MMP.Flips.IsRelativelyAmple ψ H ∧
      MMP.Flips.IsRCartierPullback f H G ∧ RLinearlyEquivalentOver π D G

end RDivisor

end MMP.Mori
