module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.HorizontalSections
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialFibration

/-!
# Fujino–Mori models

Let `f : X ⟶ Y` be a contraction of normal projective varieties over a field `k`,
`K_X = div_X(Ω)` for a nonzero rational top form `Ω`, `Δ` a `ℚ`-divisor on `X` with `K_X + Δ`
`ℚ`-Cartier, `b ≥ 1` an integer and `φ` a nonzero rational function on `X`. A *Fujino–Mori model*
of `(f, Ω, Δ, b, φ)` consists of a smooth projective variety `C'` with a projective birational
morphism `σ : C' ⟶ Y`, a normal projective variety `X'` with a proper birational morphism
`ν : X' ⟶ X`, and a contraction `f' : X' ⟶ C'` with `f ∘ ν = σ ∘ f'`, such that, writing
`K_{X'} = div_{X'}(ν^*Ω)`, `Θ' = ν^*(K_X + Δ) - K_{X'}`, `φ' = ν^*φ` and
`G' = div_{X'}(φ') + b(K_{X'} + Θ')`:

* (a) for every prime divisor `Q` of `X'`, the closure of `f'(Q)` is `C'` or a prime divisor of
  `C'`;
* (b) `coeff_Q(G') ≥ 0` and `coeff_Q(Θ') ≥ 0` for every prime divisor `Q` of `X'` dominating `C'`;
* (c) `V(f', ib(K_{X'} + Θ')) = k(C') φ'^i` for every integer `i ≥ 1`, `k(C')` acting through
  `f'^*`;
* (d) `f' : (X', Θ' - (1/b) G') → C'` with data `(b, φ', 0)` is a klt-trivial fibration.

## Main definitions

* `IsFujinoMoriModel`: `(C', σ, X', ν, f')`, with `Θ'`, `φ'` and `G'`, is a Fujino–Mori
  model of `(f, Ω, Δ, b, φ)`.

## Implementation notes

* The model is a predicate on the tuple `(C', σ, X', ν, f')` together with the derived data `Θ'`,
  `φ'` and `G'`, which are explicit arguments determined by the clauses
  `Θ' = ν^*(K_X + Δ) - K_{X'}`, `φ' = ν^*φ` and `G' = div_{X'}(φ') + b(K_{X'} + Θ')`. The pull-back
  of a `ℚ`-Cartier `ℚ`-divisor is the relation `QDivisor.IsPullback`, so
  `Θ' = ν^*(K_X + Δ) - K_{X'}` reads: `K_{X'} + Θ'` is the pull-back of `K_X + Δ` along `ν`. The
  function `φ' = ν^*φ` is the image of `φ` under `ν^* : k(X) → k(X')`, transported through
  `K(X) ≅ k(X)` and `K(X') ≅ k(X')`.
* The standing assumptions on `(f, Ω, Δ, b, φ)` are clauses of the definition: `f` is a
  contraction of projective varieties (normality is the instance `IsNormal`), `Ω ≠ 0` with
  `div_X(Ω)` a canonical divisor of dimension `n`, `K_X + Δ` is `ℚ`-Cartier and `b ≥ 1`; `φ` is a
  unit of the ring of rational functions `K(X)`.
* The varieties `C'` and `X'` are `k`-schemes through `s_{C'}` and `ν ≫ s_X`; `σ` is a morphism of
  `k`-varieties (`σ ≫ s_Y = s_{C'}`), smoothness of `C'` is `IsSmoothScheme`, and projectivity
  of `σ` is Mathlib's `AlgebraicGeometry.IsProjective`.
* The closure of `f'(Q)` is `C'` exactly when `f'` maps the generic point of `Q` to the generic
  point of `C'`, and it is a prime divisor `P` exactly when `f'` maps the generic point of `Q` to
  that of `P`; (a) and (b) are written in these terms.
* In (c) the multiple `ib(K_{X'} + Θ')` is `i • (b • (K_{X'} + Θ'))` and the line `k(C') φ'^i`
  is the `k(C')`-span of `φ'^i` in `k(X')`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], 4.4
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- Let `f : X ⟶ Y` be a morphism of `k`-schemes, `Ω` a rational `n`-form on `X`, `Δ` a
`ℚ`-divisor on `X`, `b` a natural number and `φ` a unit of `K(X)`. Then `(C', σ, X', ν, f')`, with
the `ℚ`-divisor `Θ'`, the unit `φ'` of `K(X')` and the `ℚ`-divisor `G'`, is a *Fujino–Mori model*
of `(f, Ω, Δ, b, φ)` if `f` is a contraction of normal projective varieties, `Ω ≠ 0` with
`K_X = div_X(Ω)` canonical, `K_X + Δ` is `ℚ`-Cartier and `b ≥ 1`; `C'` is a smooth projective
variety and `σ : C' ⟶ Y` a projective birational morphism; `X'` is a normal projective variety,
`ν : X' ⟶ X` is proper and birational and `f' : X' ⟶ C'` is a contraction with
`ν ≫ f = f' ≫ σ`; `Θ' = ν^*(K_X + Δ) - K_{X'}` with `K_{X'} = div_{X'}(ν^*Ω)`, `φ' = ν^*φ` and
`G' = div_{X'}(φ') + b(K_{X'} + Θ')`; and
* (a) the generic point of every prime divisor `Q` of `X'` maps to the generic point of `C'` or of
  a prime divisor of `C'`;
* (b) `coeff_Q(G') ≥ 0` and `coeff_Q(Θ') ≥ 0` for every prime divisor `Q` of `X'` dominating `C'`;
* (c) `V(f', ib(K_{X'} + Θ')) = k(C') φ'^i` for every `i ≥ 1`;
* (d) `f' : (X', Θ' - (1/b) G') → C'`, with the form `ν^*Ω` and the data `(b, φ', 0)`, is a
  klt-trivial fibration. -/
@[mmp "def_cbf_fm_model"]
public def IsFujinoMoriModel {k : Type u} [Field k] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (f : X ⟶ Y) [IsDominant f] (n : ℕ) (Ω : RationalPluriForms sX n 1) (Δ : QDivisor X)
    (b : ℕ) (φ : (RationalFunctions X)ˣ)
    {C' : Scheme.{u}} (sC : C' ⟶ Spec (.of k)) [IsIntegral C'] [IsLocallyNoetherian C']
    [IsNormal C'] (σ : C' ⟶ Y)
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    (ν : X' ⟶ X) [IsDominant ν] [LocallyOfFiniteType (ν ≫ sX)] (f' : X' ⟶ C') [IsDominant f']
    (Θ' : QDivisor X') (φ' : (RationalFunctions X')ˣ) (G' : QDivisor X') : Prop :=
  -- the standing assumptions on `(f, Ω, Δ, b, φ)`
  IsContraction k sY sX f ∧ Mori.IsProjectiveVariety k sX ∧ Mori.IsProjectiveVariety k sY ∧
    Ω ≠ 0 ∧ (divisorOfForm Ω).IsCanonicalDivisor sX n ∧
    (Divisor.toQDivisor (divisorOfForm Ω) + Δ).IsQCartier ∧ 1 ≤ b ∧
  -- the model `(C', σ, X', ν, f')`
    Mori.IsProjectiveVariety k sC ∧ IsSmoothScheme sC ∧ σ ≫ sY = sC ∧ IsProjective σ ∧
    IsBirationalMorphism σ ∧ Mori.IsProjectiveVariety k (ν ≫ sX) ∧ IsProper ν ∧
    IsBirationalMorphism ν ∧ IsContraction k sC (ν ≫ sX) f' ∧ ν ≫ f = f' ≫ σ ∧
  -- `Θ' = ν^*(K_X + Δ) - K_{X'}`, `φ' = ν^*φ` and `G' = div(φ') + b(K_{X'} + Θ')`
    (∃ hD : ∀ Z : irreducibleComponents X',
        ν (componentGenericPoint X' Z) ∉ (Divisor.toQDivisor (divisorOfForm Ω) + Δ).supp,
      (Divisor.toQDivisor (divisorOfForm Ω) + Δ).IsPullback ν hD
        (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX ν Ω)) + Θ')) ∧
    φ' = Units.map ((rationalFunctionsEquivFunctionField X').symm.toRingHom.comp
      ((functionFieldMap ν).comp (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom
        φ ∧
    G' = Divisor.toQDivisor (principalDivisor φ') +
      (b : ℚ) • (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX ν Ω)) + Θ') ∧
  -- (a) `f'(Q)` is dense in `C'` or in a prime divisor of `C'`
    (∀ Q : Mori.PrimeDivisor X', f' Q.genericPoint = _root_.genericPoint C' ∨
      ∃ P : Mori.PrimeDivisor C', f' Q.genericPoint = P.genericPoint) ∧
  -- (b) `G'` and `Θ'` are effective along the prime divisors dominating `C'`
    (∀ Q : Mori.PrimeDivisor X', f' Q.genericPoint = _root_.genericPoint C' →
      0 ≤ G'.coeff Q ∧ 0 ≤ Θ'.coeff Q) ∧
  -- (c) `V(f', ib(K_{X'} + Θ')) = k(C') φ'^i` for `i ≥ 1`
    (letI := functionFieldMapAlgebra f'
      ∀ i : ℕ, 1 ≤ i →
        horizontalSections f' (i • ((b : ℚ) •
          (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX ν Ω)) + Θ'))) =
          Submodule.span C'.functionField
            {rationalFunctionsEquivFunctionField X' (φ' : RationalFunctions X') ^ i}) ∧
  -- (d) `f' : (X', Θ' - (1/b) G') → C'` with data `(b, φ', 0)` is klt-trivial
    IsKltTrivialFibration (ν ≫ sX) sC f' n (pullbackRationalPluriForms sX ν Ω)
      (Θ' - (b : ℚ)⁻¹ • G') b φ' 0

end MMP.Flips
