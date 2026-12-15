module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Dimension.LocallyOfFiniteType

/-!
# Components of an effective divisor with zero push-forward are exceptional

Let `q : W ⟶ Y` be a proper birational morphism of normal varieties and `E ≥ 0` an `ℝ`-divisor on
`W` with `q_* E = 0`. Then every prime divisor `G` of `W` with nonzero coefficient in `E` is
exceptional over `Y`: otherwise `q_* G` is a prime divisor `P` of `Y`, and since `E` is effective
the coefficient of `q_* E` along `P` is at least `coeff_G E > 0`.

## Main results

* `BCHM.isExceptionalPrimeDivisor_of_transformDivisor_eq_zero`: a component of an effective
  `ℝ`-divisor whose push-forward vanishes is exceptional over `Y`.

## Implementation notes

The push-forward `q_* E` is the birational transform of `E` under the rational map of `q`,
`Mori.RationalMap.transformDivisor q.toRationalMap E`. That `G` is exceptional over `Y` means
that the divisor `(W, q, G)` over `Y` is exceptional, `Flips.IsExceptionalPrimeDivisor sY q G`.
The result is stated over an arbitrary base field `k`.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- The coefficient of the linear extension of a partial map on prime divisors at `Q` is at least
`D P` for an effective `ℝ`-divisor `D`, when `φ P = some Q`. -/
private theorem le_mapPrimeDivisors_apply_of_eq_some {X Y : Scheme.{u}}
    {φ : Mori.PrimeDivisor X → Option (Mori.PrimeDivisor Y)} {P : Mori.PrimeDivisor X}
    {Q : Mori.PrimeDivisor Y} (hP : φ P = some Q) {D : DivisorWithCoeffs ℝ X} (hD : 0 ≤ D)
    (hPD : P ∈ D.support) : D P ≤ DivisorWithCoeffs.mapPrimeDivisors φ D Q := by
  classical
  have h1 : DivisorWithCoeffs.mapPrimeDivisors φ D Q =
      ∑ a ∈ D.support, DivisorWithCoeffs.mapPrimeDivisors φ (Finsupp.single a (D a)) Q := by
    conv_lhs => rw [← Finsupp.sum_single D, Finsupp.sum, map_sum, Finsupp.finset_sum_apply]
  have h2 : ∀ a, 0 ≤ DivisorWithCoeffs.mapPrimeDivisors φ (Finsupp.single a (D a)) Q := by
    intro a
    rw [DivisorWithCoeffs.mapPrimeDivisors_single]
    rcases φ a with _ | b
    · simp
    · simp only [Option.elim]
      rw [Finsupp.single_apply]
      split_ifs
      · exact hD a
      · exact le_rfl
  rw [h1]
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => h2 a) hPD)
  rw [DivisorWithCoeffs.mapPrimeDivisors_single, hP]
  simp

/-- **Components of an effective divisor with zero push-forward are exceptional.** Let
`q : W ⟶ Y` be a proper birational morphism of normal varieties over `k` and `E ≥ 0` an
`ℝ`-divisor on `W` with `q_* E = 0`. Then every prime divisor `G` of `W` with nonzero coefficient
in `E` is exceptional over `Y`. -/
@[mmp "lem_bcv_model_effective_exceptional"]
public theorem isExceptionalPrimeDivisor_of_transformDivisor_eq_zero
    {k : Type u} [Field k] {W Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}
    (hY : IsNormalVariety k sY) {q : W ⟶ Y} [IsProper q] (hW : IsNormalVariety k (q ≫ sY))
    (hq : IsBirationalMorphism q) {E : RDivisor W} (hE : 0 ≤ E)
    (hqE : Mori.RationalMap.transformDivisor (X := W) q.toRationalMap E = 0)
    {G : Mori.PrimeDivisor W} (hG : E.coeff G ≠ 0) :
    IsExceptionalPrimeDivisor sY q G := by
  classical
  by_contra hexc
  have : IsIntegral Y := hY.1.toIsIntegral
  have : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  have : QuasiCompact sY := hY.1.toQuasiCompact
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  have : IsNormal Y := hY.2
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  have : IsSeparated sY := hY.1.toIsSeparated
  have : IsIntegral W := hW.1.toIsIntegral
  have : IsSeparated (Y ↘ ⊤_ Scheme) := by
    rw [show (Y ↘ ⊤_ Scheme) = sY ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_eq_natCast_of_locallyOfFiniteType sY
  obtain ⟨P, hGP, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hY hn q hW hq hexc
  have hP : Mori.RationalMap.transformPrimeDivisor (X := W) q.toRationalMap G = some P :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff q G P).mpr hGP
  have hG' : E G ≠ 0 := hG
  have h := le_mapPrimeDivisors_apply_of_eq_some hP hE (Finsupp.mem_support_iff.mpr hG')
  change E G ≤ (Mori.RationalMap.transformDivisor (X := W) q.toRationalMap E) P at h
  rw [hqE] at h
  exact hG' (le_antisymm h (hE G))

end MMP.BCHM
