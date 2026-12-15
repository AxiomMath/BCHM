module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialFibration

/-!
# The fibration induced by a base change

Let `f : X ⟶ Y` be a morphism of normal varieties over a field `k`, `Ω` a rational top form on `X`
with `K_X = div_X(Ω)`, `B` an `ℝ`-divisor on `X` with `K_X + B` `ℝ`-Cartier, and `α : Y' ⟶ Y` a
dominant morphism from a normal variety. Let `Z` be the closure, with its reduced structure, of the
image of `X ×_Y Spec k(Y') → X ×_Y Y'`, and assume that `Z` is integral and dominates `X`. The
*fibration induced by `α`* is `f' : (X', B') → Y'`, where `ν_Z : X' → Z` is the normalization,
`ν_X : X' → X` and `f' : X' → Y'` are the composites of `ν_Z` with the projections of `X ×_Y Y'` to
`X` and `Y'`, `K_{X'} = div_{X'}(ν_X^* Ω)` and `B' = ν_X^*(K_X + B) - K_{X'}`. If `f : (X, B) → Y`
is a klt-trivial fibration (`Flips.IsKltTrivialFibration`) with data `(r, φ, D)`, consisting of an
integer `r`, a rational function `φ` on `X` and a `ℚ`-divisor `D` on `Y`, then `f' : (X', B') → Y'`
carries the data `(r, ν_X^* φ, α^* D)`.

## Main definitions

* `Flips.IsInducedFibration`: `f' : (X', B') → Y'`, with `ν_X : X' ⟶ X`, a rational function `φ'`
  on `X'` and a `ℚ`-divisor `D'` on `Y'`, is the fibration induced by `α` from `f : (X, B) → Y`,
  and `φ' = ν_X^* φ`, `D' = α^* D` for a rational function `φ` on `X` and a `ℚ`-divisor `D` on `Y`.

## Implementation notes

The fibration `f' : (X', B') → Y'` induced by `α` is determined up to isomorphism, so
`Flips.IsInducedFibration` is a predicate on `(X', ν_X, f', B', φ', D')`: it asks for an
isomorphism of `X'` with the normalization of `Z` under which `ν_X` and `f'` are the composites
with the projections to `X` and `Y'`. The closed subscheme `Z` is the vanishing ideal sheaf of the
closure of the image of `X ×_Y Spec k(Y')` in `X ×_Y Y'`, which is the reduced induced structure,
and the normalization of the integral scheme `Z` is the relative normalization of `Z` in
`Spec k(Z) → Z`. The point `Spec k(Y') → Y'` is the canonical morphism from the spectrum of the
stalk at the generic point of `Y'`.

The hypothesis that `Z` dominates `X` is the instance argument `IsDominant ν_X` (the normalization
of `Z` is surjective, so `ν_X` is dominant exactly when `Z → X` is); it is needed for the
pull-backs along `ν_X` of forms and rational functions. The pull-back `ν_X^*(K_X + B)` of an
`ℝ`-Cartier divisor is the relation `Flips.IsRCartierPullback`, so the clause
`B' = ν_X^*(K_X + B) - K_{X'}` reads: `K_{X'} + B'` is a pull-back of `K_X + B`; in particular
`K_X + B` is `ℝ`-Cartier. The pull-back `α^* D` of the `ℚ`-Cartier `ℚ`-divisor `D` is the relation
`Mori.QDivisor.IsPullback`. The rational function `φ` is a unit of the ring `K(X)` of rational
functions (`RationalFunctions X`), and `ν_X^* φ` is its image under `ν_X^* : k(X) → k(X')`,
transported through the isomorphisms `K(X) ≅ k(X)` and `K(X') ≅ k(X')` with the function fields.
The integer `r` is the same for `f` and `f'` and does not appear.

`Flips.IsInducedFibration` assumes neither that `f` is proper and surjective, nor that `α` is
generically finite, nor that `Y'` is a variety over `k`. The instance arguments on `X'`
(Noetherian, normal, integral, of finite type over `k`) are those needed for `div_{X'}` and for the
pull-backs to be defined.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- Let `f : X ⟶ Y` be a morphism, `α : Y' ⟶ Y` a morphism from a normal integral scheme, `Ω` a
rational `n`-form on `X`, `B` an `ℝ`-divisor on `X`, `φ` a unit of `K(X)` and `D` a `ℚ`-divisor
on `Y`. Then `f' : (X', B') → Y'`, with `ν_X : X' ⟶ X` and the data `(φ', D')`, is the
*fibration induced by `α`* if, `Z` being the closure with reduced structure of the image of
`X ×_Y Spec k(Y') → X ×_Y Y'`, `Z` is integral, `X'` is isomorphic to the normalization
`ν_Z : Z̃ → Z` with `ν_X` and `f'` the composites of `ν_Z` with the projections to `X` and `Y'`,
`B' = ν_X^*(K_X + B) - K_{X'}` for `K_X = div_X(Ω)` and `K_{X'} = div_{X'}(ν_X^* Ω)`,
`φ' = ν_X^* φ` and `D' = α^* D`. The dominance of `Z` over `X` is the instance
`IsDominant ν_X`. -/
@[mmp "def_cbf_induced_fibration"]
public def IsInducedFibration {Y Y' : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y']
    (f : X ⟶ Y) (α : Y' ⟶ Y) (n : ℕ) (Ω : RationalPluriForms sX n 1) (B : RDivisor X)
    (φ : (RationalFunctions X)ˣ) (D : QDivisor Y)
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    (νX : X' ⟶ X) [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] (f' : X' ⟶ Y')
    (B' : RDivisor X') (φ' : (RationalFunctions X')ˣ) (D' : QDivisor Y') : Prop :=
  let g : pullback f (Y'.fromSpecStalk (genericPoint Y') ≫ α) ⟶ pullback f α :=
    pullback.map _ _ _ _ (𝟙 X) (Y'.fromSpecStalk (genericPoint Y')) (𝟙 Y) (by simp) (by simp)
  let Z := Scheme.IdealSheafData.vanishingIdeal ⟨closure (Set.range g), isClosed_closure⟩
  ∃ (_ : IsIntegral Z.subscheme)
    (e : X' ≅ (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).normalization),
    νX = e.hom ≫ (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization ≫
      Z.subschemeι ≫ pullback.fst f α ∧
    f' = e.hom ≫ (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization ≫
      Z.subschemeι ≫ pullback.snd f α ∧
    IsRCartierPullback νX (Divisor.toRDivisor (divisorOfForm Ω) + B)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) + B') ∧
    φ' = Units.map ((rationalFunctionsEquivFunctionField X').symm.toRingHom.comp
      ((functionFieldMap νX).comp (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom
        φ ∧
    ∃ hD : ∀ T : irreducibleComponents Y', α (componentGenericPoint Y' T) ∉ D.supp,
      D.IsPullback α hD D'

end MMP.Flips

end
