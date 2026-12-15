module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program

/-!
# Weak log canonical models with a fixed exceptional set

Let `U` be a normal projective variety and `π : X ⟶ U` a projective morphism from a `ℚ`-factorial
normal variety `X`. Fix a set `V` of `ℝ`-divisors on `X`, a sum `S` of finitely many distinct prime
divisors of `X`, a `ℚ`-divisor `A ≥ 0` and a set `𝔉` of prime divisors of `X`. The family
`𝔐(V, S, A, 𝔉)` consists of the birational contractions `φ : X ⤏ Y` over `U` onto a `ℚ`-factorial
normal variety `Y` projective over `U` whose exceptional prime divisors are exactly the elements of
`𝔉`, and which are weak log canonical models of `K_X + S + A + B` over `U` for some `B ∈ V` with
`B ≥ 0` and `(X, S + A + B)` a log canonical pair.

## Main definitions

* `BCHM.RationalMap.IsInSpecialFamily`: `φ : X ⤏ Y` belongs to `𝔐(V, S, A, 𝔉)`.

## Implementation notes

The targets `Y` vary, so `𝔐(V, S, A, 𝔉)` is a predicate on `φ : X ⤏ Y` with `Y` a parameter
rather than a `Set`. The conditions on `U`, `X`, `π`, `V` and `A` (normality, projectivity,
`ℚ`-factoriality, `V` finite dimensional affine, `A ≥ 0`, `𝔉` finite) are not part of the
predicate; only the conditions on `Y` and `φ` are fields.

The varieties are `k`-schemes over an arbitrary field `k`, where [BCHM] works over `ℂ`. The
variety `Y` is a variety over `k` through `U`: its structure morphism `s_Y` satisfies
`π_Y ≫ s_U = s_Y`.

The divisor `S` is `∑_{P ∈ S} P` for a finite set `S` of prime divisors, and a prime divisor `P`
of `X` is `φ`-exceptional when its birational transform `φ_* P`
(`Mori.RationalMap.transformDivisor`) vanishes.

That `φ` is a birational contraction over `U` with `π_Y` projective, that `Y` is quasi-projective,
and that `(X, S + A + B)` is a log canonical log pair (with some canonical divisor `K` of `X`, of
dimension `n`) are all contained in `BCHM.RationalMap.IsWeakLogCanonicalModel`. Normality of `Y`
is contained in `Fourfold.IsQFactorial`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Theorem B
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori

/-- A rational map `φ : X ⤏ Y` belongs to the family `𝔐(V, S, A, 𝔉)` over `U` (with
`π : X ⟶ U`, `π_Y : Y ⟶ U`): `Y` is a `ℚ`-factorial normal variety over `k` through `U`, the
`φ`-exceptional prime divisors of `X` are exactly the elements of `𝔉`, and `φ` is a weak log
canonical model over `U` of `K_X + S + A + B` for some `B ∈ V` with `B ≥ 0`, where
`S = ∑_{P ∈ S} P`. In particular `φ` is a birational contraction over `U`, `π_Y` is projective and
`(X, S + A + B)` is a log canonical log pair. -/
@[mmp "def_bsl_special_family"]
public structure IsInSpecialFamily {k : Type u} [Field k] {X Y U : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) (sU : U ⟶ Spec (.of k)) [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] (π : X ⟶ U) (πY : Y ⟶ U) (V : Set (RDivisor X))
    (S : Finset (Mori.PrimeDivisor X)) (A : QDivisor X) (𝔉 : Set (Mori.PrimeDivisor X))
    (φ : X.RationalMap Y) : Prop where
  /-- `Y` lies over `U`. -/
  comp_eq_target : πY ≫ sU = sY
  /-- `Y` is a `ℚ`-factorial normal variety. -/
  isQFactorial_target : Fourfold.IsQFactorial sY
  /-- The `φ`-exceptional prime divisors of `X` are exactly the elements of `𝔉`. -/
  transformDivisor_single_eq_zero_iff : ∀ P : Mori.PrimeDivisor X,
    Mori.RationalMap.transformDivisor φ (Finsupp.single P (1 : ℝ)) = 0 ↔ P ∈ 𝔉
  /-- `φ` is a weak log canonical model of `K_X + S + A + B` over `U` for some `B ∈ V`,
  `B ≥ 0`. -/
  exists_isWeakLogCanonicalModel : ∃ (n : ℕ) (K : Divisor X) (B : RDivisor X), B ∈ V ∧ 0 ≤ B ∧
    IsWeakLogCanonicalModel sX sY π πY n K
      (∑ P ∈ S, Finsupp.single P (1 : ℝ) + QDivisor.toRDivisor A + B) φ

end MMP.BCHM.RationalMap

end
