module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Singularities.PairClasses

/-!
# Non-vanishing in a given dimension

Non-vanishing over a projective base holds in dimension `n` if for every normal projective
variety `U`, every projective morphism `π : X ⟶ U` from a normal variety `X` of dimension `n` and
every klt pair `(X, Δ)` with `Δ` big over `U` and `K_X + Δ` pseudo-effective over `U`, there is an
`ℝ`-divisor `D ≥ 0` with `K_X + Δ ∼_{ℝ,U} D`.

## Main definitions

* `BCHM.Nonvanishing`: non-vanishing over a projective base holds in dimension `n`.

## Implementation notes

Varieties over `ℂ` live in `Scheme.{0}`; a variety is a scheme with a structure morphism to
`Spec ℂ`, and the scheme-theoretic properties that the predicates on divisors are stated under
(integral, locally Noetherian, normal, quasi-compact, locally of finite type) are quantified as
instances. These are propositions implied by being a normal variety, so quantifying over them adds
no data. The morphism `π` is a morphism over `ℂ`, `π ≫ s_U = s_X`.

The klt condition is `Flips.IsKawamataLogTerminal sX n K Δ`, which takes a canonical divisor `K`
of `X` for dimension `n` as an explicit argument. It contains that `(X, Δ)` is a log pair (`X` is a
normal variety, `Δ` is a boundary, hence effective, and `K + Δ` is `ℝ`-Cartier), and since
`K.IsCanonicalDivisor sX n` forces `dim X = n`, it also encodes the dimension of `X`. The
definition asks for the conclusion for every such canonical divisor `K`. Bigness and
pseudo-effectivity over `U` are `Mori.RDivisor.IsBigOver` and
`Mori.RDivisor.IsPseudoEffectiveOver` along `π`, and `∼_{ℝ,U}` is
`Mori.RDivisor.RLinearlyEquivalentOver`. The condition `D ≥ 0` is the pointwise order `0 ≤ D` on
`ℝ`-divisors.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- Non-vanishing holds in dimension `n`: for every normal projective variety `U` over `ℂ`, every
projective morphism `π : X ⟶ U` over `ℂ`, every canonical divisor `K` of `X` of dimension `n` and
every `ℝ`-divisor `Δ` on `X` such that `(X, Δ)` is klt, `Δ` is big over `U` and `K + Δ` is
pseudo-effective over `U`, there is an `ℝ`-divisor `D ≥ 0` with `K + Δ ∼_{ℝ,U} D`. -/
@[expose, mmp "def_bqp_thm_d"]
public def Nonvanishing (n : ℕ) : Prop :=
  ∀ (U : Scheme.{0}) (sU : U ⟶ Spec (.of ℂ)) [IsNormal U], Mori.IsProjectiveVariety ℂ sU →
    ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (.of ℂ)) [IsIntegral X] [IsLocallyNoetherian X]
      [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (π : X ⟶ U),
      IsGrothendieckProjective π → π ≫ sU = sX →
      ∀ (K : Divisor X) (Δ : RDivisor X), IsKawamataLogTerminal sX n K Δ →
        Δ.IsBigOver π → (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π →
        ∃ D : RDivisor X, 0 ≤ D ∧ (Divisor.toRDivisor K + Δ).RLinearlyEquivalentOver π D

end MMP.BCHM
