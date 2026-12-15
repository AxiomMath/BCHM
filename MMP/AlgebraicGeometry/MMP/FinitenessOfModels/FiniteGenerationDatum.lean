module
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Singularities.PairClasses

/-!
# Finite generation data

Let `n ≥ 0`. A *finite generation datum of dimension `n`* is a triple `(π, A, B)`: a morphism
`π : X ⟶ Z` from a normal projective variety `X` of dimension `n` to a normal projective variety
`Z`, an effective `ℚ`-Cartier `ℚ`-divisor `A` on `X` which is ample over `Z`, and an effective
`ℝ`-divisor `B` on `X`, such that, with `Δ = A + B`, `(X, Δ)` is a klt pair and `K_X + Δ` is
pseudo-effective over `Z`.

## Main definitions

* `BCHM.IsFiniteGenerationDatum`: `(π, A, B)` is a finite generation datum of dimension `n`.

## Implementation notes

The varieties are `k`-schemes with structure morphisms `sX : X ⟶ Spec k` and `sZ : Z ⟶ Spec k`,
for an arbitrary field `k`, where [BCHM] works over `ℂ`. The morphism `π` is over `k`,
`π ≫ sZ = sX`. The canonical divisor `K` of `X` is an explicit argument, as in
`Flips.IsKawamataLogTerminal`; the condition `K.IsCanonicalDivisor sX n` records that `dim X = n`.

The `ℚ`-divisor `A` enters the boundary `Δ = A + B` and ampleness through
`Mori.QDivisor.toRDivisor`; being ample over `Z` is `Flips.IsRelativelyAmple π A.toRDivisor` and
being `ℚ`-Cartier is `Mori.QDivisor.IsQCartier`. The klt condition is
`Flips.IsKawamataLogTerminal`, which contains that `X` is a normal variety, that `K + Δ` is
`ℝ`-Cartier and that `Δ` is a boundary; with `A, B ≥ 0` it makes `(X, Δ)` a log pair in the sense
of `BCHM.IsLogPair`, so that is not a separate field. Pseudo-effectivity over `Z` is
`Mori.RDivisor.IsPseudoEffectiveOver`, which contains the projectivity of `π`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- `(π, A, B)` is a *finite generation datum of dimension `n`*: `π : X ⟶ Z` is a morphism over
`k` of normal projective varieties, `K` is a canonical divisor of `X` with `dim X = n`, `A ≥ 0` is
a `ℚ`-Cartier `ℚ`-divisor ample over `Z` and `B ≥ 0` is an `ℝ`-divisor such that, with
`Δ = A + B`, `(X, Δ)` is klt and `K + Δ` is pseudo-effective over `Z`. -/
@[mmp "def_bfm_f_datum"]
public structure IsFiniteGenerationDatum {k : Type u} [Field k] {X Z : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sZ : Z ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (π : X ⟶ Z) (n : ℕ) (K : Divisor X)
    (A : QDivisor X) (B : RDivisor X) : Prop where
  /-- `π` is a morphism over `k`. -/
  comp_eq : π ≫ sZ = sX
  /-- `X` is a normal variety. -/
  isNormalVariety : IsNormalVariety k sX
  /-- `X` is projective. -/
  isProjectiveVariety : Mori.IsProjectiveVariety k sX
  /-- `Z` is a normal variety. -/
  isNormalVariety_base : IsNormalVariety k sZ
  /-- `Z` is projective. -/
  isProjectiveVariety_base : Mori.IsProjectiveVariety k sZ
  /-- `K` is a canonical divisor of `X`, which has dimension `n`. -/
  isCanonicalDivisor : K.IsCanonicalDivisor sX n
  /-- `A` is effective. -/
  nonneg_A : 0 ≤ A
  /-- `A` is `ℚ`-Cartier. -/
  isQCartier : A.IsQCartier
  /-- `A` is ample over `Z`. -/
  isRelativelyAmple : IsRelativelyAmple π A.toRDivisor
  /-- `B` is effective. -/
  nonneg_B : 0 ≤ B
  /-- `(X, A + B)` is klt. -/
  isKawamataLogTerminal : IsKawamataLogTerminal sX n K (A.toRDivisor + B)
  /-- `K + A + B` is pseudo-effective over `Z`. -/
  isPseudoEffectiveOver : (Divisor.toRDivisor K + (A.toRDivisor + B)).IsPseudoEffectiveOver π

end MMP.BCHM

end
