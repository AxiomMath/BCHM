module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.DeRham.RationalForms.FormDivisor
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResidue
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs

/-!
# The different of a boundary, computed with a pair of forms

Let `X` be a normal variety over a field `k`, `S` a normal prime divisor of `X` with inclusion
`j : S ⟶ X`, and `B` an `ℝ`-divisor on `X` with `coeff_S B = 0`. Let `σ` be a rational top form
on `X` and `ρ = Res_S σ` its residue on `S` (`IsTopFormResidue`), and suppose that
`D_σ = div_X(σ) + S + B` is `ℝ`-Cartier with `coeff_S D_σ = 0`. An `ℝ`-divisor `Θ` on `S` is the
*different* `Diff^{σ,ρ}_S(B)` of `B` on `S` computed with `(σ, ρ)` if `Θ = G - div_S(ρ)` for a
restriction `G` of `D_σ` to `S` (`RDivisor.IsRestriction`). With `K_X = div_X(σ)` and
`K_S = div_S(ρ)` this is the adjunction formula `(K_X + S + B)|_S = K_S + Θ`.

## Main definitions

* `RDivisor.IsDifferent`: `Θ` is the different of `B` on `S` computed with `(σ, ρ)`.

## Implementation notes

The divisor `S` is given, as for `RDivisor.IsRestriction`, by a morphism `j : S ⟶ X` together
with a prime divisor `P` of `X` (in the intended situation `j` is a closed immersion with image
`P`), and `S` enters `D_σ` as the `ℝ`-divisor `1 · P`. The forms have the degrees of
`IsTopFormResidue`: `σ` has degree `n + 1` and `ρ` degree `n`.

The predicate is `G = Θ + div_S(ρ)` for a restriction `G` of `D_σ`, i.e. `Θ = G - div_S(ρ)`.
The standing hypotheses of [BCHM] (`ρ = Res_S σ`, `σ, ρ ≠ 0`, `coeff_S B = 0`, normality,
`dim X ≥ 1`) are not part of the definition; they are hypotheses of the results about the
different. The conditions that `D_σ` be `ℝ`-Cartier with `coeff_S D_σ = 0` are implied by the
predicate, since a divisor with a restriction is a real combination of Cartier divisors with
coefficient zero along `P`. [BCHM] works over `ℂ`; the definition is stated over any field.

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

/-- **The different computed with a pair of forms.** Let `j : S ⟶ X` be a morphism of normal
integral schemes of finite type over `k` (in practice the inclusion of the prime divisor `P`),
`σ` a rational `(n + 1)`-form on `X`, `ρ` a rational `n`-form on `S` and `B` an `ℝ`-divisor on
`X`. An `ℝ`-divisor `Θ` on `S` is the *different* `Diff^{σ,ρ}_S(B)` if `Θ = G - div_S(ρ)` for a
restriction `G` of `D_σ = div_X(σ) + P + B` to `P` along `j`; that is,
`(K_X + S + B)|_S = K_S + Θ` with `K_X = div_X(σ)` and `K_S = div_S(ρ)`. -/
@[mmp "def_bpr_different"]
public def RDivisor.IsDifferent (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX] (j : S ⟶ X)
    [LocallyOfFiniteType (j ≫ sX)] (P : PrimeDivisor X) {n : ℕ}
    (σ : RationalTopForms sX (n + 1)) (ρ : RationalTopForms (j ≫ sX) n) (B : RDivisor X)
    (Θ : RDivisor S) : Prop :=
  RDivisor.IsRestriction j P
    (Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P 1 + B)
    (Θ + Divisor.toRDivisor (formDivisor (j ≫ sX) ρ))

end MMP.Mori

end
