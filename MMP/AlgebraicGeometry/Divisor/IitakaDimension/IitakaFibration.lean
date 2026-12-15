module
public import MMP.AlgebraicGeometry.Positivity.Big.IitakaDimension
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree

/-!
# Iitaka fibrations

Let `X` be a normal integral scheme over a field `k` and `L` a divisor on `X` with
`κ(X, L) ≥ 0`. An *Iitaka fibration* of `L` is a tuple `(m₀, X', μ, Y, f, A, u)` consisting of an
integer `m₀ ≥ 1`, a smooth projective variety `X'`, a projective birational morphism
`μ : X' ⟶ X`, a normal projective variety `Y`, a contraction `f : X' ⟶ Y`, an ample Cartier
divisor `A` on `Y` and a unit `u` of the function field `k(X') = k(X)`, such that

1. `H⁰(X, 𝒪_X(m₀L)) ≠ 0`;
2. `k(L; m) ⊆ f^* k(Y)` inside `k(X') = k(X)` for every `m ≥ 1` with `H⁰(X, 𝒪_X(mL)) ≠ 0`, where
   `k(L; m)` is the ratio field of `Mori.RDivisor.iitakaDimension`;
3. `dim Y = κ(X, L)`;
4. `μ^*(m₀L) - f^*A - div_{X'}(u) ≥ 0`.

Condition 1 already forces `κ(X, L) ≥ 0`.

## Main definitions

* `Mori.Divisor.IsIitakaFibration`: `(m₀, X', μ, Y, f, A, u)` is an Iitaka fibration of `L`.

## Implementation notes

* In [FujinoMori2000] the base field is `ℂ` and `X` is a smooth projective variety. Here the base
  is any field `k`, and `X` is only assumed normal, integral and locally Noetherian, which is
  what `κ(X, L)` and pull-backs of divisors along `μ` need. Since `X` need not be smooth, the
  definition asks that `m₀L` be Cartier, so that `μ^*(m₀L)` is the pull-back of a Cartier
  divisor; on a smooth `X` every divisor is Cartier.
* As in `Mori.RDivisor.iitakaDimension`, the section spaces `H⁰(X, 𝒪_X(mL))` and the ratio fields
  `k(L; m)` are those of `L` regarded as an `ℝ`-divisor, through `⌊m L⌋ = m L`.
* The function field `k(X)` is identified with `k(X')` by `μ^* = functionFieldMap μ`, and
  `f^* k(Y)` is the image of `functionFieldMap f`. The dominance of `μ` and of `f`, consequences
  of `μ` being birational and `f` being a contraction, are instance arguments, needed to write
  these maps. Accordingly the unit `u ∈ k(X)^×` is given as a unit of `K(X')`, which is the
  ring the principal divisor `div_{X'}` is defined on.
* The pull-backs `μ^*(m₀L)` and `f^*A` are the relation `Mori.Divisor.IsPullback`, so condition 4
  reads: some pull-backs `P` of `m₀L` and `Q` of `A` satisfy `P - Q - div_{X'}(u) ≥ 0`. Both are
  pull-backs of Cartier divisors, hence unique (`Mori.Divisor.IsPullback.eq`).
* "Ample" is ampleness over `Spec k`, `Flips.IsRelativelyAmpleCartier` for the structure morphism
  of `Y`, and the dimension of `Y` is its Krull dimension, as in `Flips.IsBirationalContraction`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §5
* [R. Lazarsfeld, *Positivity in algebraic geometry I*][Lazarsfeld2004], §2.1
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.Divisor

open MMP.Flips

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- `(m₀, X', μ, Y, f, A, u)` is an *Iitaka fibration* of the divisor `L` on `X`: `m₀ ≥ 1`, `X'`
is a smooth projective variety, `μ : X' ⟶ X` a projective birational morphism of `k`-schemes,
`Y` a normal projective variety, `f : X' ⟶ Y` a contraction, `A` an ample Cartier divisor on `Y`
and `u` a unit of `K(X') = k(X)`, such that `m₀L` is Cartier, `H⁰(X, 𝒪_X(m₀L)) ≠ 0`, the ratio
field `k(L; m)` lies in `f^* k(Y) ⊆ k(X')` for every `m ≥ 1` with `H⁰(X, 𝒪_X(mL)) ≠ 0`,
`dim Y = κ(X, L)`, and `μ^*(m₀L) - f^*A - div_{X'}(u) ≥ 0`. -/
@[mmp "def_iit_iitaka_fibration"]
public structure IsIitakaFibration (L : Divisor X) (m₀ : ℕ)
    {X' : Scheme.{u}} (sX' : X' ⟶ Spec (.of k)) [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormal X'] [CompactSpace X'] (μ : X' ⟶ X) [IsDominant μ]
    {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] (f : X' ⟶ Y) [IsDominant f] (A : Divisor Y) (u : (RationalFunctions X')ˣ) :
    Prop where
  /-- `m₀ ≥ 1`. -/
  one_le : 1 ≤ m₀
  /-- `X'` is a smooth variety. -/
  isSmoothVariety : IsSmoothVariety k sX'
  /-- `X'` is a projective variety. -/
  isProjectiveVariety : Mori.IsProjectiveVariety k sX'
  /-- `μ` is a morphism of `k`-schemes. -/
  comp_eq : μ ≫ sX = sX'
  /-- `μ` is projective. -/
  isProjectiveMorphism : IsProjectiveMorphism μ
  /-- `μ` is birational. -/
  isBirationalMorphism : IsBirationalMorphism μ
  /-- `Y` is a projective variety. -/
  isProjectiveVariety_target : Mori.IsProjectiveVariety k sY
  /-- `f` is a contraction. -/
  isContraction : IsContraction k sY sX' f
  /-- `A` is an ample Cartier divisor on `Y`. -/
  isRelativelyAmpleCartier : IsRelativelyAmpleCartier sY A
  /-- `m₀L` is a Cartier divisor. -/
  isCartier_nsmul : (m₀ • L).IsCartier
  /-- (1) `H⁰(X, 𝒪_X(m₀L)) ≠ 0`. -/
  divisorialSubmodule_ne_bot :
    (DivisorWithCoeffs.roundDown (m₀ • Divisor.toRDivisor L)).divisorialSubmodule ⊤ ≠ ⊥
  /-- (2) `μ^* k(L; m) ⊆ f^* k(Y)` for every `m ≥ 1` with `H⁰(X, 𝒪_X(mL)) ≠ 0`. -/
  functionFieldMap_mem_range : letI := functionFieldAlgebra sX
    ∀ m : ℕ, 0 < m →
      (DivisorWithCoeffs.roundDown (m • Divisor.toRDivisor L)).divisorialSubmodule ⊤ ≠ ⊥ →
      ∀ x ∈ IntermediateField.adjoin k
        {x : X.functionField | ∃ φ ψ :
            (DivisorWithCoeffs.roundDown (m • Divisor.toRDivisor L)).divisorialSubmodule ⊤,
          ψ ≠ 0 ∧ x = rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ) /
            rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions ψ)},
        functionFieldMap μ x ∈ (functionFieldMap f).range
  /-- (3) `dim Y = κ(X, L)`. -/
  topologicalKrullDim_eq :
    topologicalKrullDim Y = RDivisor.iitakaDimension sX (Divisor.toRDivisor L)
  /-- (4) `μ^*(m₀L) - f^*A - div_{X'}(u) ≥ 0`. -/
  exists_isPullback : ∃ (hL : ∀ Z : irreducibleComponents X',
      μ (componentGenericPoint X' Z) ∉ (m₀ • L).supp)
    (hA : ∀ Z : irreducibleComponents X', f (componentGenericPoint X' Z) ∉ A.supp)
    (P Q : Divisor X'), (m₀ • L).IsPullback μ hL P ∧ A.IsPullback f hA Q ∧
      0 ≤ P - Q - principalDivisor u

end MMP.Mori.Divisor

end
