module
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs

/-!
# Klt-trivial fibrations

Let `f : X ⟶ Y` be a contraction of normal varieties over a field `k`, `Ω` a nonzero rational top
form on `X` with canonical divisor `K_X = div_X(Ω)`, and `B` a `ℚ`-divisor on `X` with `K_X + B`
`ℚ`-Cartier. Given an integer `r ≥ 1`, a unit `φ` of `k(X)` and a `ℚ`-Cartier `ℚ`-divisor `D` on
`Y` with `K_X + B + (1/r) div_X(φ) = f^*D`, the fibration `f : (X, B) → Y` is *klt-trivial with
data `(r, φ, D)`* if

1. `a(F, X, B) > -1` for every divisor `F` of `k(X)` with nonempty centre on `X` dominating `Y`;
2. the `k(Y)`-submodule `S` of `k(X)` of those `c` with `ord_F(c) + ⌈a(F, X, B)⌉ ≥ 0` for every
   divisor `F` of `k(X)` with nonempty centre on `X` dominating `Y` has dimension one over `k(Y)`.

## Main definitions

* `Flips.IsKltTrivialFibration`: `f : (X, B) → Y`, with the form `Ω` and the data `(r, φ, D)`, is a
  klt-trivial fibration.

## Implementation notes

A divisor `F` of `k(X)` with nonempty centre on `X` is the valuation `ord_E` of a divisor
`(Z, g, E)` over `X` (`Flips.ProperDivisorOver`), and its centre `g(E)` dominates `Y` exactly when
the generic point of `E` maps to the generic point of `Y`; the bound `a(F, X, B) > -1` and the
definition of `S` quantify over these divisors `(Z, g, E)`. The discrepancy `a(F, X, B)` is the
relation `Flips.IsDiscrepancy`, computed with `K_X = div_X(Ω)` and `B` regarded as an `ℝ`-divisor,
and the bound and the definition of `S` use every value of `a(F, X, B)` that `Flips.IsDiscrepancy`
allows (over a perfect field there is exactly one).

In Mathlib's multiplicative convention `ord_E(c) = n` means `ord_E c = exp (-n)`, so the
inequality `ord_E(c) + ⌈a⌉ ≥ 0` is `ord_E c ≤ exp ⌈a⌉`, which holds for `c = 0`. The set `S` is a
`k(Y)`-submodule of `k(X)` (through `f^* : k(Y) → k(X)`), so `S` equals its span, and "dimension
one" is `Module.finrank k(Y) (span S) = 1`.

The unit `φ` is a unit of the ring of rational functions `K(X)`, which is `k(X)` for integral `X`,
as in the argument of `Mori.principalDivisor`. The base field `k` is arbitrary, whereas [Ambro2004]
works over `ℂ`. The dominance of `f`, which a contraction has, is an instance argument, since the
extension of function fields `f^*` needs dominance.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- Let `f : X ⟶ Y` be a morphism of `k`-schemes, `Ω` a rational `n`-form on `X`, `B` a
`ℚ`-divisor on `X`, `r` a natural number, `φ` a unit of `K(X)` and `D` a `ℚ`-divisor on `Y`. Then
`f : (X, B) → Y`, with `Ω` and the data `(r, φ, D)`, is a *klt-trivial fibration* if `f` is a
contraction of normal varieties, `Ω ≠ 0` with `K_X = div_X(Ω)` a canonical divisor of dimension
`n`, `K_X + B` is `ℚ`-Cartier, `r ≥ 1`, `D` is `ℚ`-Cartier with
`K_X + B + (1/r) div_X(φ) = f^*D`, and, `F = ord_E` ranging over the divisors `(Z, g, E)` over `X`
whose centre dominates `Y`:
1. `a(F, X, B) > -1`;
2. the `k(Y)`-module `S = {c ∈ k(X) : ord_F(c) + ⌈a(F, X, B)⌉ ≥ 0 for every such F}` has
   dimension one. -/
@[mmp "def_cbf_klt_trivial_fibration"]
public def IsKltTrivialFibration {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] (f : X ⟶ Y) [IsDominant f] (n : ℕ)
    (Ω : RationalPluriForms sX n 1) (B : QDivisor X) (r : ℕ) (φ : (RationalFunctions X)ˣ)
    (D : QDivisor Y) : Prop :=
  IsContraction k sY sX f ∧ IsNormalVariety k sX ∧ IsNormalVariety k sY ∧
    Ω ≠ 0 ∧ (divisorOfForm Ω).IsCanonicalDivisor sX n ∧
    (Divisor.toQDivisor (divisorOfForm Ω) + B).IsQCartier ∧ 0 < r ∧ D.IsQCartier ∧
    (∃ hD : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ D.supp,
      D.IsPullback f hD (Divisor.toQDivisor (divisorOfForm Ω) + B +
        (r : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor φ))) ∧
    (∀ E : ProperDivisorOver k sX, f (E.f E.E.genericPoint) = genericPoint Y →
      ∀ a : ℝ, IsDiscrepancy sX n (divisorOfForm Ω) (QDivisor.toRDivisor B) E.valuation a →
        -1 < a) ∧
    letI := functionFieldMapAlgebra f
    Module.finrank Y.functionField (Submodule.span Y.functionField
      {c : X.functionField | ∀ E : ProperDivisorOver k sX,
        f (E.f E.E.genericPoint) = genericPoint Y → ∀ a : ℝ,
          IsDiscrepancy sX n (divisorOfForm Ω) (QDivisor.toRDivisor B) E.valuation a →
            E.valuation c ≤ WithZero.exp ⌈a⌉}) = 1

end MMP.Flips
