module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient

/-!
# Log discrepancies of non-exceptional divisors under a birational contraction

Let `π : X ⟶ U` and `π_Y : Y ⟶ U` be projective morphisms of normal varieties, `φ : X ⤏ Y` a
birational contraction over `U`, `Δ` an `ℝ`-divisor on `X` with `K_X + Δ` `ℝ`-Cartier, and
`Γ = φ_* Δ` with `K_Y + Γ` `ℝ`-Cartier. If `P` is a prime divisor of `X` with `φ_* P = Q ≠ 0`,
then `a_ℓ(ord_Q, Y, Γ) = a_ℓ(ord_P, X, Δ)`. Indeed, computing on the identity models,
`a_ℓ(ord_P, X, Δ) = 1 - coeff_P(Δ)` and `a_ℓ(ord_Q, Y, Γ) = 1 - coeff_Q(Γ)`, and
`coeff_Q(φ_* Δ) = coeff_P(Δ)` since `P` is the only prime divisor of `X` pushed forward to `Q`.

## Main results

* `BCHM.RationalMap.IsBirationalContractionOver.isLogDiscrepancy_divisorialValuation_iff`:
  `b` is the log discrepancy of `ord_{φ_* P}` with respect to `(Y, φ_* Δ)` exactly when it is the
  log discrepancy of `ord_P` with respect to `(X, Δ)`.

## Implementation notes

The log discrepancy is the predicate `Flips.IsLogDiscrepancy` on its value, computed with a
canonical divisor of dimension `n`, so the equality `a_ℓ(ord_Q, Y, Γ) = a_ℓ(ord_P, X, Δ)` is
stated as an equivalence of these predicates for every real `b`. Each side is computed with a
canonical divisor (`K_X` on `X`, `K_Y` on `Y`) for which the relevant divisor is `ℝ`-Cartier;
the value does not depend on that choice. The valuation `ord_P` is
`Mori.PrimeDivisor.divisorialValuation` of `k(X)`, and `ord_Q` that of `k(Y)`; `φ_* P = Q` is
`Mori.RationalMap.transformPrimeDivisor φ P = some Q`.

[BCHM] works over `ℂ` with quasi-projective varieties and a log pair `(X, Δ)`; the statement here
holds over any perfect field, and neither quasi-projectivity nor the effectivity of `Δ` is used.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap.IsBirationalContractionOver

open MMP.Mori

/-- On a normal variety over a perfect field, the log discrepancy of `ord_P` for a prime divisor
`P` is `1 - coeff_P(Δ)`. -/
private theorem isLogDiscrepancy_divisorialValuation_iff_eq
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : IsNormalVariety k sX) {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (hK : K.IsCanonicalDivisor sX n)
    (hKΔ : Flips.IsCartierCombination (Divisor.toRDivisor K + Δ))
    (P : Mori.PrimeDivisor X) (b : ℝ) :
    Flips.IsLogDiscrepancy sX n K Δ P.divisorialValuation b ↔ b = 1 + -Δ.coeff P := by
  obtain ⟨ω, hω, hωK⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hKω : divisorOfForm ω = K := by
    ext Γ
    exact (hωK Γ).symm ▸ rfl
  subst hKω
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [ha.eq_neg_coeff]
  · intro h
    exact ⟨-Δ.coeff P, Flips.isDiscrepancy_divisorialValuation hX ω hω hK hKΔ P, h⟩

/-- **Log discrepancies of non-exceptional divisors.** Let `φ : X ⤏ Y` be a birational
contraction over `U` of normal varieties, `Δ` an `ℝ`-divisor on `X` and `Γ = φ_* Δ`, with
`K_X + Δ` and `K_Y + Γ` `ℝ`-Cartier. For a prime divisor `P` of `X` with `φ_* P = Q ≠ 0`,
`a_ℓ(ord_Q, Y, Γ) = a_ℓ(ord_P, X, Δ)`. -/
@[mmp "lem_bcv_model_nonexceptional_discrepancy"]
public theorem isLogDiscrepancy_divisorialValuation_iff
    {k : Type u} [Field k] [PerfectField k] {X Y U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y}
    (hφ : IsBirationalContractionOver π πY φ)
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    {n : ℕ} {KX : Divisor X} {KY : Divisor Y} {Δ : RDivisor X}
    (hKX : KX.IsCanonicalDivisor sX n)
    (hKXΔ : Flips.IsCartierCombination (Divisor.toRDivisor KX + Δ))
    (hKY : KY.IsCanonicalDivisor sY n)
    (hKYΓ : Flips.IsCartierCombination
      (Divisor.toRDivisor KY + Mori.RationalMap.transformDivisor φ Δ))
    {P : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y}
    (hPQ : Mori.RationalMap.transformPrimeDivisor φ P = some Q) (b : ℝ) :
    Flips.IsLogDiscrepancy sY n KY (Mori.RationalMap.transformDivisor φ Δ)
        Q.divisorialValuation b ↔
      Flips.IsLogDiscrepancy sX n KX Δ P.divisorialValuation b := by
  rw [isLogDiscrepancy_divisorialValuation_iff_eq hY hKY hKYΓ Q b,
    isLogDiscrepancy_divisorialValuation_iff_eq hX hKX hKXΔ P b,
    MMP.BCHM.RationalMap.IsBirationalContractionOver.coeff_transformDivisor hX.1 hY hφ hPQ Δ]

end MMP.BCHM.RationalMap.IsBirationalContractionOver
