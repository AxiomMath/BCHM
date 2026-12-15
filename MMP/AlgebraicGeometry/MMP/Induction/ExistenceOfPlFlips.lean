module
public import MMP.AlgebraicGeometry.MMP.Flip.PlFlip

/-!
# Existence of pl-flips

The proposition `BCHM.ExistenceOfPlFlips`, for a natural number `n`, asserts that every
pl-flipping contraction of an `n`-dimensional plt log pair over `ℂ` onto a normal projective
variety over `ℂ` has a pl-flip.

## Main definitions

* `BCHM.ExistenceOfPlFlips`: the proposition that pl-flips exist in dimension `n : ℕ`.

## Implementation notes

Varieties over `ℂ` live in `Scheme.{0}`; a variety is a scheme with a structure morphism to
`Spec ℂ`. The scheme-theoretic hypotheses of `BCHM.IsPlFlippingContraction` and `BCHM.IsPlFlip`
(integral, locally Noetherian, normal, quasi-compact, locally of finite type) are instance
arguments, each a proposition implied by being a normal variety and carrying no data. The dimension
of a variety `X` is the topological Krull dimension of `X`.

For an `ℝ`-divisor `Δ` on a variety `X` and a morphism `f : X ⟶ Z` of varieties,
`BCHM.IsPlFlippingContraction` asserts that `(X, Δ)` is a plt log pair (`BCHM.IsPurelyLogTerminal`,
which extends `BCHM.IsLogPair`) and that `Z` is a normal variety, so `BCHM.ExistenceOfPlFlips` has
no separate plt or normality hypothesis; projectivity of `Z` is `Mori.IsProjectiveVariety`. A
pl-flip of `f` is a projective morphism `f⁺ : X⁺ ⟶ Z` from a normal variety `X⁺` together with a
rational map `g : X ⤏ X⁺` satisfying `BCHM.IsPlFlip`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM], Theorem A
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- Pl-flips exist in dimension `n`: for every plt log pair `(X, Δ)` over `ℂ` with `dim X = n`,
every normal projective variety `Z` and every pl-flipping contraction `f : X ⟶ Z` of `(X, Δ)`,
there are a normal variety `X⁺`, a projective morphism `f⁺ : X⁺ ⟶ Z` and a map `g : X ⤏ X⁺`
such that `(f⁺, g)` is a pl-flip of `f`. -/
@[expose, mmp "def_bqp_thm_a"]
public def ExistenceOfPlFlips (n : ℕ) : Prop :=
  ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (.of ℂ)) [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX],
    topologicalKrullDim X = n →
    ∀ (Z : Scheme.{0}) (sZ : Z ⟶ Spec (.of ℂ)), Mori.IsProjectiveVariety ℂ sZ →
    ∀ (Δ : RDivisor X) (f : X ⟶ Z), IsPlFlippingContraction sX sZ Δ f →
      ∃ (X' : Scheme.{0}) (_ : IsLocallyNoetherian X') (_ : IsNormal X') (_ : CompactSpace X')
        (sX' : X' ⟶ Spec (.of ℂ)) (fp : X' ⟶ Z) (g : X.RationalMap X'),
        IsPlFlip sX sZ sX' Δ f fp g

end MMP.BCHM
