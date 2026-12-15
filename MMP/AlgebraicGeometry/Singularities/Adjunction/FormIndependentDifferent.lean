module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentWithForms
public import MMP.AlgebraicGeometry.DeRham.RationalForms.FormDivisor
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResidue
public import MMP.AlgebraicGeometry.MMP.Basic

/-!
# The different of a boundary

Let `X` be a normal variety over a field `k`, `S` a normal prime divisor of `X` with inclusion
`j : S ⟶ X`, and `B` an `ℝ`-divisor on `X` with `coeff_S B = 0`. An `ℝ`-divisor `Θ` on `S` is
*the different* `Diff_S(B)` of `B` on `S` if there is a pair `(σ, ρ)` of nonzero rational top
forms on `X` and on `S` with `ρ = Res_S σ` (`Mori.IsTopFormResidue`) such that `div_X(σ) + S + B`
is `ℝ`-Cartier, and `Θ = Diff^{σ',ρ'}_S(B)` (`Mori.RDivisor.IsDifferent`) for every such pair
`(σ', ρ')`. Thus the different does not depend on the choice of forms.

## Main definitions

* `Mori.RDivisor.IsFormIndependentDifferent`: `Θ` is the different `Diff_S(B)` of `B` on `S`.

## Implementation notes

As for `Mori.RDivisor.IsDifferent`, the divisor `S` is given by a morphism `j : S ⟶ X` together
with a prime divisor `P` of `X` (in the intended situation `j` is a closed immersion with image
`P`), `S` enters `div_X(σ) + S + B` as the `ℝ`-divisor `1 · P`, and the forms have degrees `n + 1`
on `X` and `n` on `S`. Being `ℝ`-Cartier is `Flips.IsCartierCombination`.

The standing hypotheses of [BCHM] (normality, `dim X ≥ 1`, `coeff_S B = 0`) are hypotheses of
the results about the different, not of the definition. If `coeff_S B ≠ 0`, then no `Θ` satisfies
the predicate, since `coeff_S div_X(σ) = -1` for a residue pair, so `div_X(σ) + S + B` has
nonzero coefficient along `S` and has no restriction to `S`. [BCHM] works over `ℂ`; the
definition is stated over any field.

The universally quantified pairs `(σ', ρ')` are, like the existential one, pairs of nonzero forms.
When `j` is a closed immersion onto `P`, a residue pair is automatically nonzero, so this
restriction changes nothing there.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Definition–Lemma on adjunction
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

variable {k : Type u} [Field k] {X S : Scheme.{u}}
  [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
  [IsIntegral S] [IsLocallyNoetherian S] [CompactSpace S] [IsNormal S]

/-- **The different.** Let `j : S ⟶ X` be a morphism of normal integral schemes of finite type
over `k` (in practice the inclusion of the prime divisor `P`) and `B` an `ℝ`-divisor on `X`. An
`ℝ`-divisor `Θ` on `S` is *the different* `Diff_S(B)` of `B` on `S` if there is a pair of
nonzero rational forms `σ` of degree `n + 1` on `X` and `ρ` of degree `n` on `S` with
`ρ = Res_S σ` and `div_X(σ) + P + B` `ℝ`-Cartier, and if `Θ = Diff^{σ',ρ'}_S(B)` for every pair
`(σ', ρ')` of nonzero forms with `ρ' = Res_S σ'` and `div_X(σ') + P + B` `ℝ`-Cartier. -/
@[mmp "def_bpr_different_choice_free"]
public def RDivisor.IsFormIndependentDifferent (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX]
    (j : S ⟶ X) [LocallyOfFiniteType (j ≫ sX)] (P : PrimeDivisor X) (n : ℕ) (B : RDivisor X)
    (Θ : RDivisor S) : Prop :=
  (∃ (σ : RationalTopForms sX (n + 1)) (ρ : RationalTopForms (j ≫ sX) n),
    σ ≠ 0 ∧ ρ ≠ 0 ∧ IsTopFormResidue sX j σ ρ ∧
    MMP.Flips.IsCartierCombination
      (Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P 1 + B)) ∧
  ∀ (σ' : RationalTopForms sX (n + 1)) (ρ' : RationalTopForms (j ≫ sX) n),
    σ' ≠ 0 → ρ' ≠ 0 → IsTopFormResidue sX j σ' ρ' →
    MMP.Flips.IsCartierCombination
      (Divisor.toRDivisor (formDivisor sX σ') + Finsupp.single P 1 + B) →
    RDivisor.IsDifferent sX j P σ' ρ' B Θ

end MMP.Mori

end
