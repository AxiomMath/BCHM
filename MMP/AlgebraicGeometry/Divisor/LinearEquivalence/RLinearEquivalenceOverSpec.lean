module
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverPoint

/-!
# Absolute and relative `ℝ`-linear equivalence over a point

Let `X` be a normal scheme with a morphism `π : X ⟶ Spec k` to the spectrum of a field. Two
`ℝ`-divisors `D, D'` on `X` are `ℝ`-linearly equivalent over `Spec k`, `D ∼_{ℝ,Spec k} D'`,
if and only if they are `ℝ`-linearly equivalent, `D ∼_ℝ D'`: every invertible module on
`Spec k` is trivial, so the pulled-back Cartier summands in the relative relation are
principal.

## Main results

* `RDivisor.rLinearlyEquivalentOver_spec_iff`: for `π : X ⟶ Spec k` with `k` a field,
  `D ∼_{ℝ,Spec k} D' ↔ D ∼_ℝ D'`.

## Implementation notes

[BCHM] states this for the structure morphism of a normal complex variety. The argument only
uses that `Spec k` has trivial Picard group and that a Weil divisor with trivial divisorial sheaf
on an integral normal scheme is principal, so `ℂ` is replaced by an arbitrary field `k`, `π` is
any morphism to `Spec k`, and `X` is an integral, locally Noetherian, quasi-compact normal
scheme.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

/-- Over the spectrum of a field, `D ∼_{ℝ,Spec k} D'` if and only if `D ∼_ℝ D'`. -/
@[mmp "lem_bnv_absolute_linear_equivalence"]
public theorem rLinearlyEquivalentOver_spec_iff {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (π : X ⟶ Spec (.of k)) (D D' : RDivisor X) :
    D.RLinearlyEquivalentOver π D' ↔ D.RLinearlyEquivalent D' :=
  rLinearlyEquivalentOver_iff_rLinearlyEquivalent π D D'

end RDivisor

end MMP.Mori
