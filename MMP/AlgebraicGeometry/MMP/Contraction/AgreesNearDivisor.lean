module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver

/-!
# Agreement of birational contractions near a divisor

For rational maps `ψ : X ⤏ Z` and `ψ' : X ⤏ Z'` and a divisor `D` on `X`, write
`ψ_* D = Mori.RationalMap.transformDivisor ψ D` for the pushforward of `D` on `Z`, and likewise
`ψ'_* D` on `Z'`. The map `ψ'` *agrees with `ψ` near `D`* if there are opens `O ⊆ Z` containing the
support of `ψ_* D` and `O' ⊆ Z'` containing the support of `ψ'_* D` such that the rational
map `χ = ψ' ∘ ψ⁻¹ : Z ⤏ Z'` restricts to an isomorphism `O ≅ O'`.

## Main definitions

* `BCHM.RationalMap.AgreesNear`: `ψ'` agrees with `ψ` near `D`.

## Implementation notes

The birational map `χ = ψ' ∘ ψ⁻¹` is the rational map `χ : Z ⤏ Z'` with `χ ∘ ψ = ψ'`, written
`ψ.comp χ = ψ'` with Mathlib's `AlgebraicGeometry.Scheme.RationalMap.comp` (diagrammatic order).
Forming the composite needs `X` irreducible, `Z` nonempty and `ψ` dominant, which are instance
arguments. When `ψ` is birational this equation determines `χ`. That `χ` restricts to an
isomorphism `ι : O ≅ O'` means that some representative `g` of `χ` is defined on `O` and equals
`ι` followed by the inclusion of `O'` there.

In [BCHM] the notion is stated for a prime divisor `S`; it is stated here for a divisor `D` with
coefficients in any additive commutative monoid, the case of `S` being `Finsupp.single S 1`. The
hypotheses that `ψ`, `ψ'` are birational contractions
(`BCHM.RationalMap.IsBirationalContractionOver`) and that the varieties are normal are not part of
the predicate.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace MMP.BCHM.RationalMap

open MMP.Mori

variable {X Z Z' : Scheme.{u}} {R : Type v} [AddCommMonoid R]

/-- Let `ψ : X ⤏ Z` (dominant) and `ψ' : X ⤏ Z'` be rational maps and `D` a divisor on `X`.
`ψ'` *agrees with `ψ` near `D`* if the rational map `χ : Z ⤏ Z'` with `χ ∘ ψ = ψ'` restricts to
an isomorphism `ι : O ≅ O'` between opens `O ⊆ Z` containing `Supp (ψ_* D)` and `O' ⊆ Z'`
containing `Supp (ψ'_* D)`: some representative `g` of `χ` is defined on `O` and equals `ι`
followed by the inclusion of `O'` there. -/
@[mmp "def_bnv_agree"]
public def AgreesNear [PreirreducibleSpace X] [Nonempty Z] (ψ : X.RationalMap Z) [ψ.IsDominant]
    (ψ' : X.RationalMap Z') (D : DivisorWithCoeffs R X) : Prop :=
  ∃ χ : Z.RationalMap Z', ψ.comp χ = ψ' ∧
    ∃ (O : Z.Opens) (O' : Z'.Opens),
      ((Mori.RationalMap.transformDivisor ψ D).supp : Set Z) ⊆ O ∧
      ((Mori.RationalMap.transformDivisor ψ' D).supp : Set Z') ⊆ O' ∧
      ∃ ι : O.toScheme ≅ O'.toScheme, ∃ g : Z.PartialMap Z', g.toRationalMap = χ ∧
        ∃ hO : O ≤ g.domain, Z.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι

end MMP.BCHM.RationalMap

end
