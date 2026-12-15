module
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.SmallestRationalAffineHull
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.FixedDivisorOver
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.FiniteType
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.StableFixedDivisor

/-!
# Finite generation in a given dimension

Finite generation in dimension `n` is the following assertion. Let `π : X ⟶ Z` be a projective
morphism from a normal variety `X` of dimension `n` to a normal projective variety `Z`, let
`A ≥ 0` be a `ℚ`-Cartier `ℚ`-divisor ample over `Z` and `B ≥ 0` an `ℝ`-divisor such that
`(X, Δ)`, `Δ = A + B`, is klt and `K_X + Δ` is pseudo-effective over `Z`. Then

1. `K_X + Δ` has a log terminal model over `Z`;
1'. if `K_X + Δ` is `ℚ`-Cartier, its section algebra `R(π, K_X + Δ)` is finitely generated
   over `Z`;
2. there is `δ > 0` such that every prime divisor in the stable fixed divisor of `K_X + Δ` over
   `Z` lies in the stable fixed divisor of `K_X + Ξ` over `Z`, for every `Ξ = A + B'` with `B' ≥ 0`
   in the span `V` of the components of `Δ`, `(X, Ξ)` lc and `‖Ξ - Δ‖ < δ`;
3. there are `η > 0` and an integer `r ≥ 1` such that for every `Ξ` in the smallest rational
   affine hull `W(Δ)` of `Δ` with `‖Ξ - Δ‖ < η` and every integer `k ≥ 1` with `k(K_X + Ξ)/r`
   Cartier, every component of `Fix(k(K_X + Ξ)/Z)` lies in the stable fixed divisor of
   `K_X + Δ` over `Z`.

## Main definitions

* `BCHM.FiniteGeneration`: finite generation holds in dimension `n`.

## Implementation notes

Varieties over `ℂ` live in `Scheme.{0}`; a variety is a scheme with a structure morphism to
`Spec ℂ`, and the scheme-theoretic properties under which the predicates on divisors are stated
(integral, locally Noetherian, normal, quasi-compact, locally of finite type) are quantified as
instances. The morphism `π` is a morphism over `ℂ`, `π ≫ s_Z = s_X`, and so is the structure
morphism `π_Y` of the log terminal model.

The canonical divisor `K_X` is a divisor `K` with `Mori.Divisor.IsCanonicalDivisor sX n K`, which
also records that `X` has dimension `n`. The klt condition is
`Flips.IsKawamataLogTerminal sX n K Δ`, which contains that `X` is a normal variety, that `Δ` is a
boundary and that `K + Δ` is `ℝ`-Cartier; with `A, B ≥ 0` this makes `(X, Δ)` a log pair, so
neither is a separate hypothesis.

The span `V` of the components of `Δ` is the submodule `Finsupp.supported ℝ ℝ Supp Δ` of
`ℝ`-divisors supported on `Supp Δ`. The norm `‖Ξ - Δ‖` is the maximum of the absolute values of
the coefficients of `Ξ - Δ`, so `‖Ξ - Δ‖ < δ` reads `|coeff_P Ξ - coeff_P Δ| < δ` for every
prime divisor `P`; all norms on the finite-dimensional space `V` are equivalent, so this changes
only the values of `δ` and `η`.

"`K_X + Δ` is `ℚ`-Cartier" means that `K_X + Δ` is the image of a `ℚ`-Cartier `ℚ`-divisor. In
the assertion on fixed divisors, `k(K_X + Ξ)/r` is a Cartier divisor `D`, so `k(K_X + Ξ) = rD` as
integral divisors, and its fixed divisor over `Z` is `Mori.Divisor.fixedDivisorOver π (r • D)`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem F
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- Finite generation holds in dimension `n`: for every projective morphism `π : X ⟶ Z` over `ℂ`
from a normal variety `X` of dimension `n`, with canonical divisor `K`, to a normal projective
variety `Z`, every effective `ℚ`-Cartier `ℚ`-divisor `A` ample over `Z` and every effective
`ℝ`-divisor `B` such that `(X, Δ)`, `Δ = A + B`, is klt and `K + Δ` is pseudo-effective over `Z`:
1. `K + Δ` has a log terminal model over `Z`;
1'. if `K + Δ` is `ℚ`-Cartier, the section algebra `R(π, K + Δ)` is finitely generated over `Z`;
2. for some `δ > 0`, every prime divisor in the stable fixed divisor of `K + Δ` over `Z` is in the
   stable fixed divisor of `K + Ξ` over `Z`, for all `Ξ = A + B'` with `B' ≥ 0` supported on
   `Supp Δ`, `(X, Ξ)` lc and coefficients within `δ` of those of `Δ`;
3. for some `η > 0` and integer `r ≥ 1`, for all `Ξ ∈ W(Δ)` with coefficients within `η` of those
   of `Δ` and all integers `k ≥ 1` with `k(K + Ξ)/r = D` Cartier, every component of the fixed
   divisor `Fix(rD/Z)` lies in the stable fixed divisor of `K + Δ` over `Z`. -/
@[expose, mmp "def_bqp_thm_f"]
public def FiniteGeneration (n : ℕ) : Prop :=
  ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (.of ℂ)) [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (Z : Scheme.{0}) (sZ : Z ⟶ Spec (.of ℂ)) [IsNormal Z], Mori.IsProjectiveVariety ℂ sZ →
    ∀ (π : X ⟶ Z), IsGrothendieckProjective π → π ≫ sZ = sX →
    ∀ (K : Divisor X), K.IsCanonicalDivisor sX n →
    ∀ (A : QDivisor X), 0 ≤ A → A.IsQCartier → IsRelativelyAmple π A.toRDivisor →
    ∀ (B : RDivisor X), 0 ≤ B →
    IsKawamataLogTerminal sX n K (A.toRDivisor + B) →
    (Divisor.toRDivisor K + (A.toRDivisor + B)).IsPseudoEffectiveOver π →
    -- (1) a log terminal model over `Z`
    (∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (sY : Y ⟶ Spec (.of ℂ))
        (πY : Y ⟶ Z) (φ : X.RationalMap Y), πY ≫ sZ = sY ∧
        RationalMap.IsLogTerminalModel sX sY π πY n K (A.toRDivisor + B) φ) ∧
    -- (1') finite generation of the section algebra when `K + Δ` is `ℚ`-Cartier
    (∀ D : QDivisor X, D.toRDivisor = Divisor.toRDivisor K + (A.toRDivisor + B) →
        D.IsQCartier →
        (Divisor.toRDivisor K + (A.toRDivisor + B)).SectionAlgebraFiniteType π) ∧
    -- (2) persistence of the stable fixed divisor near `Δ` in `A + V`
    (∃ δ : ℝ, 0 < δ ∧
      ∀ G ∈ RDivisor.stableFixedDivisorOver π (Divisor.toRDivisor K + (A.toRDivisor + B)),
      ∀ B' : RDivisor X,
        B' ∈ Finsupp.supported ℝ ℝ (↑(A.toRDivisor + B).support : Set (Mori.PrimeDivisor X)) →
        0 ≤ B' → IsLogCanonical sX n K (A.toRDivisor + B') →
        (∀ P, |(A.toRDivisor + B').coeff P - (A.toRDivisor + B).coeff P| < δ) →
        G ∈ RDivisor.stableFixedDivisorOver π (Divisor.toRDivisor K + (A.toRDivisor + B'))) ∧
    -- (3) fixed divisors of divisible multiples near `Δ` in `W(Δ)`
    (∃ η : ℝ, 0 < η ∧ ∃ r : ℕ, 1 ≤ r ∧
      ∀ Ξ ∈ RDivisor.smallestRationalAffineHull (A.toRDivisor + B),
        (∀ P, |Ξ.coeff P - (A.toRDivisor + B).coeff P| < η) →
        ∀ k : ℕ, 1 ≤ k → ∀ D : Divisor X, D.IsCartier →
          ((k : ℝ) / r) • (Divisor.toRDivisor K + Ξ) = Divisor.toRDivisor D →
          Divisor.fixedDivisorOver π ((r : ℤ) • D) ⊆
            RDivisor.stableFixedDivisorOver π (Divisor.toRDivisor K + (A.toRDivisor + B)))

end MMP.BCHM
