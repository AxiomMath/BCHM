module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedBaseLocus
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program

/-!
# Neutral models

Let `π : X ⟶ U` be a projective morphism and `(X, Δ = A + B)` a `ℚ`-factorial dlt log pair with
`A ≥ 0` and `B ≥ 0`, and let `D ≥ 0` be an `ℝ`-divisor on `X`. A *neutral model* over `U` for
`(X, Δ)` with respect to `A` and `D` is a birational contraction `f : X ⤏ Y` over `U` such that

* every `f`-exceptional prime divisor of `X` is a component of `D`;
* `Y` is a `ℚ`-factorial normal variety, projective over `U`;
* the augmented base locus `𝐁₊(f_* A / U)` contains no non-klt centre of `(Y, Γ)`, where
  `Γ = f_* Δ`;
* `(Y, Γ)` is a dlt pair and `K_Y + Γ` is nef over `U`.

## Main definitions

* `BCHM.RationalMap.IsNeutralModel`: `f : X ⤏ Y` is a neutral model over `U` for
  `(X, A + B)` with respect to `A` and `D`.

## Implementation notes

The varieties are `k`-schemes with structure morphisms `sX : X ⟶ Spec k` and `sY : Y ⟶ Spec k`,
for an arbitrary field `k`, whereas [BCHM] works over `ℂ`. The standing assumptions on `X`, `A`,
`B` and `D` are fields of the predicate, so a neutral model carries them. The assumption that `U`
is a normal projective variety is not: none of the conditions refers to it.

The canonical divisor `K` of `X`, of dimension `n`, is an explicit argument, as in
`BCHM.RationalMap.IsLogTerminalModel`, and `K_Y + Γ` is written `f_* (K + Δ)`, the birational
transform `Mori.RationalMap.transformDivisor` of `K + Δ`; since `f` is a birational contraction,
`f_* K` is a canonical divisor of `Y` and `f_* (K + Δ) = K_Y + f_* Δ`.

The projectivity of `π` and `π_Y : Y ⟶ U` is part of
`BCHM.RationalMap.IsBirationalContractionOver`. `ℚ`-factoriality `Fourfold.IsQFactorial` contains
that the scheme is a normal variety; the instances on `Y` needed to speak of divisors, dlt pairs,
non-klt centres and nefness on `Y` (integrality, quasi-compactness, finite type over `k`) are read
off the field `isQFactorial_target`, while local noetherianity and normality of `Y` are instance
arguments. A prime divisor `P` of `X` is a component of `D` when its coefficient in `D` is nonzero.
"`𝐁₊(f_* A / U)` contains no non-klt centre" says that no closed subset `Z ⊆ Y` which is a non-klt
centre of `(Y, Γ)` (`BCHM.IsNonKltCentre`) is contained in
`Mori.RDivisor.augmentedBaseLocusOver π_Y (f_* A)`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5, definition of neutral models
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

/-- A rational map `f : X ⤏ Y` is a *neutral model* over `U` (with `π : X ⟶ U`,
`π_Y : Y ⟶ U`) for the `ℚ`-factorial dlt pair `(X, Δ = A + B)`, `A, B ≥ 0`, with respect to
`A` and an `ℝ`-divisor `D ≥ 0`, where `K` is a canonical divisor of `X` of dimension `n`, if `f`
is a birational contraction over `U` whose exceptional prime divisors are components of `D`, `Y`
is a `ℚ`-factorial normal variety, `𝐁₊(f_* A / U)` contains no non-klt centre of `(Y, f_* Δ)`,
`(Y, f_* Δ)` is dlt and `K_Y + f_* Δ = f_* (K + Δ)` is nef over `U`. -/
@[mmp "def_bsl_neutral_model"]
public structure IsNeutralModel {k : Type u} [Field k] {X Y U : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsLocallyNoetherian Y] [IsNormal Y]
    (π : X ⟶ U) (πY : Y ⟶ U) (n : ℕ) (K : Divisor X) (A B D : RDivisor X)
    (f : X.RationalMap Y) : Prop where
  /-- `K` is a canonical divisor of `X`, of dimension `n`. -/
  isCanonicalDivisor : K.IsCanonicalDivisor sX n
  /-- `X` is `ℚ`-factorial. -/
  isQFactorial : Fourfold.IsQFactorial sX
  /-- `(X, A + B)` is a dlt pair. -/
  isDivisoriallyLogTerminal : IsDivisoriallyLogTerminal sX (A + B)
  /-- `A ≥ 0`. -/
  nonneg_left : 0 ≤ A
  /-- `B ≥ 0`. -/
  nonneg_right : 0 ≤ B
  /-- `D ≥ 0`. -/
  nonneg_divisor : 0 ≤ D
  /-- `f` is a birational contraction over `U`; in particular `π_Y` is projective. -/
  isBirationalContractionOver : IsBirationalContractionOver π πY f
  /-- Every `f`-exceptional prime divisor of `X` is a component of `D`. -/
  coeff_ne_zero_of_isExceptional :
    ∀ P : Mori.PrimeDivisor X, Mori.RationalMap.IsExceptional f P → D.coeff P ≠ 0
  /-- `Y` is a `ℚ`-factorial normal variety. -/
  isQFactorial_target : Fourfold.IsQFactorial sY
  /-- `𝐁₊(f_* A / U)` contains no non-klt centre of `(Y, f_* (A + B))`. -/
  not_subset_augmentedBaseLocusOver :
    haveI := isQFactorial_target.1.1
    haveI := QuasiCompact.compactSpace_of_compactSpace sY
    ∀ Z : Set Y, IsNonKltCentre sY (Mori.RationalMap.transformDivisor f (A + B)) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver πY (Mori.RationalMap.transformDivisor f A) : Set Y)
  /-- `(Y, f_* (A + B))` is a dlt pair. -/
  isDivisoriallyLogTerminal_target :
    haveI := isQFactorial_target.1.1
    haveI := QuasiCompact.compactSpace_of_compactSpace sY
    IsDivisoriallyLogTerminal sY (Mori.RationalMap.transformDivisor f (A + B))
  /-- `K_Y + f_* (A + B) = f_* (K + A + B)` is nef over `U`. -/
  isRelativelyNef :
    haveI := isQFactorial_target.1.1
    IsRelativelyNef k sY πY (Mori.RationalMap.transformDivisor f (Divisor.toRDivisor K + (A + B)))

end MMP.BCHM.RationalMap

end
