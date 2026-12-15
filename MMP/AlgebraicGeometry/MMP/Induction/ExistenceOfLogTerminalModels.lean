module
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver

/-!
# Existence of log terminal models in a given dimension

The existence of log terminal models in dimension `n` asserts that every klt pair of dimension `n`
with big boundary whose log canonical divisor is effective up to `ℝ`-linear equivalence has a log
terminal model: for every normal projective variety `U`, every projective morphism `π : X ⟶ U` from
a normal variety `X` of dimension `n` and every klt pair `(X, Δ)` with `Δ` big over `U`, if
`K_X + Δ ∼_{ℝ,U} D` for some `ℝ`-divisor `D ≥ 0`, then `K_X + Δ` has a log terminal model over `U`.

## Main definitions

* `ExistenceOfLogTerminalModels`: log terminal models exist in dimension `n`.

## Implementation notes

Varieties over `ℂ` live in `Scheme.{0}`; a variety is a scheme with a structure morphism to
`Spec ℂ`, and the scheme-theoretic properties that the predicates on divisors are stated under
(integral, locally Noetherian, normal, quasi-compact, locally of finite type) are quantified as
instances. These are propositions implied by being a normal variety, so quantifying over them adds
no data. The morphisms `π : X ⟶ U` and `π_Y : Y ⟶ U` are morphisms over `ℂ`.

The canonical divisor `K` of `X` is an explicit divisor, and the pair `(X, Δ)` being klt is
`IsKawamataLogTerminal` with respect to `K`. That predicate contains that `X` is a normal variety,
that `Δ` is a boundary and that `K + Δ` is `ℝ`-Cartier, so `(X, Δ)` is a log pair (`IsLogPair`);
and `K` being a canonical divisor for dimension `n` contains `dim X = n`. Bigness of `Δ` over `U`
(`RDivisor.IsBigOver`) contains the projectivity of `π`. None of these is repeated as a separate
hypothesis.

The log terminal model is a normal variety `Y` with a morphism `π_Y : Y ⟶ U` over `ℂ` and a
rational map `φ : X ⤏ Y` with `RationalMap.IsLogTerminalModel`, which contains the projectivity
of `π_Y`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem C
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- Existence of log terminal models in dimension `n`: for every normal projective variety `U` over
`ℂ`, every morphism `π : X ⟶ U` over `ℂ`, every canonical divisor `K` of `X` of dimension `n` and
every `ℝ`-divisor `Δ` such that `(X, Δ)` is klt and `Δ` is big over `U` (so `π` is projective), if
`K + Δ ∼_{ℝ,U} D` for some `ℝ`-divisor `D ≥ 0`, then there are a normal variety `Y`, a morphism
`π_Y : Y ⟶ U` over `ℂ` and a map `φ : X ⤏ Y` which is a log terminal model of `K + Δ` over `U`. -/
@[expose, mmp "def_bqp_thm_c"]
public def ExistenceOfLogTerminalModels (n : ℕ) : Prop :=
  ∀ (U : Scheme.{0}) (sU : U ⟶ Spec (.of ℂ)) [IsNormal U], Mori.IsProjectiveVariety ℂ sU →
  ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (.of ℂ)) [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (π : X ⟶ U), π ≫ sU = sX →
  ∀ (K : Divisor X) (Δ : RDivisor X), IsKawamataLogTerminal sX n K Δ → Δ.IsBigOver π →
  ∀ D : RDivisor X, D.IsEffective → (Divisor.toRDivisor K + Δ).RLinearlyEquivalentOver π D →
    ∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (sY : Y ⟶ Spec (.of ℂ))
      (πY : Y ⟶ U) (φ : X.RationalMap Y),
      πY ≫ sU = sY ∧ RationalMap.IsLogTerminalModel sX sY π πY n K Δ φ

end MMP.BCHM
