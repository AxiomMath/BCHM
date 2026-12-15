module
public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveContractionDiscrepancy
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient
public import MMP.AlgebraicGeometry.Morphisms.Birational.BirationalFunctionField
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyExistence

/-!
# Non-positive birational contractions preserve klt singularities

Let `k` be a perfect field, let `U` be a scheme, and let `φ : X ⤏ Y` be a birational contraction
over `U` of normal varieties over `k`, with canonical divisors `K_X` and `K_Y`. Let `(X, Δ)` be a
klt pair such that `φ` is `(K_X + Δ)`-non-positive, and put `Γ = φ_* Δ`. If `K_Y + Γ` is
`ℝ`-Cartier, then `(Y, Γ)` is klt.

The divisor `Γ` is a boundary: every prime divisor `Q` of `Y` is the strict transform of a prime
divisor `P` of `X`, and the coefficient of `Q` in `Γ` equals the coefficient of `P` in `Δ`, which
lies in `[0, 1)`. Every divisor `F` over `Y` with nonempty center on `Y` is realized on a common
resolution of `X` and `Y`, hence is also a divisor over `X`, and its log discrepancy with respect
to `(Y, Γ)` is at least its log discrepancy with respect to `(X, Δ)`, which is positive, by
`BCHM.RationalMap.IsNonPositive.le_of_isLogDiscrepancy`.

## Main results

* `BCHM.RationalMap.IsNonPositive.isKawamataLogTerminal`: `(Y, φ_* Δ)` is klt.

## Implementation notes

The canonical divisor `K_Y` of `Y` is arbitrary, not necessarily `φ_* K_X`: log discrepancies,
hence the klt property, do not depend on the canonical divisor chosen.

Birkar, Cascini, Hacon and McKernan work over `ℂ` with projective morphisms of normal
quasi-projective varieties. Here `k` is any perfect field, over which log discrepancies are well
defined, and quasi-projectivity is not assumed. The projectivity of the structure morphisms `X ⟶ U`
and `Y ⟶ U` is part of `BCHM.RationalMap.IsBirationalContractionOver`, which
`BCHM.RationalMap.IsNonPositive` contains. The effectivity of `Δ` is part of the klt condition,
which requires `Δ` to be a boundary.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X Y U : Scheme.{u}}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- A divisor over `W` for one structure morphism is a divisor over `W` for an equal one, with the
same valuation. -/
private theorem exists_properDivisorOver_of_eq_aux {W : Scheme.{u}} [IsIntegral W]
    {sW sW' : W ⟶ Spec (.of k)} (h : sW = sW') (D : ProperDivisorOver k sW) :
    ∃ D' : ProperDivisorOver k sW', D'.valuation = D.valuation := by
  subst h
  exact ⟨D, rfl⟩

/-- **Non-positive maps preserve klt.** Let `φ : X ⤏ Y` be a birational contraction over `U`
of normal varieties over a perfect field `k`, `(X, Δ)` a klt pair (computed with a canonical
divisor `K_X`) such that `φ` is `(K_X + Δ)`-non-positive, and `K_Y` a canonical divisor of `Y`
with `K_Y + φ_* Δ` `ℝ`-Cartier. Then `(Y, φ_* Δ)` is klt. -/
@[mmp "lem_bcv_model_negative_klt"]
public theorem IsNonPositive.isKawamataLogTerminal [PerfectField k]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [LocallyOfFiniteType sX]
    [LocallyOfFiniteType sY] {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y}
    {n n' : ℕ} {K : Divisor X} {KY : Divisor Y} {Δ : RDivisor X}
    (hΔ : IsKawamataLogTerminal sX n K Δ)
    (hφ : IsNonPositive sX sY π πY φ (Divisor.toRDivisor K + Δ))
    (hY : IsNormalVariety k sY) (hKY : KY.IsCanonicalDivisor sY n')
    (hKYΓ : IsCartierCombination
      (Divisor.toRDivisor KY + Mori.RationalMap.transformDivisor φ Δ)) :
    IsKawamataLogTerminal sY n' KY (Mori.RationalMap.transformDivisor φ Δ) := by
  classical
  have hXn : IsNormalVariety k sX := hΔ.1.isNormalVariety
  have hXv : Mori.IsVariety k sX := hXn.1
  have hbc := hφ.isBirationalContractionOver
  refine ⟨⟨hY, fun Q => ?_⟩, hKY, hKYΓ, ?_⟩
  · obtain ⟨P, hPQ⟩ : ∃ P, Mori.RationalMap.transformPrimeDivisor φ P = some Q := by
      by_contra hne
      exact hbc.not_isInverseExceptional Q fun P hP => hne ⟨P, hP⟩
    rw [hbc.coeff_transformDivisor hXv hY hPQ]
    exact hΔ.1.isBoundary P
  · intro F hF b hb
    obtain ⟨-, E, rfl⟩ := hF
    obtain ⟨W, p, q, hpq, hWl, hWnor, pD, qD, hpD, hqD, hE0, -⟩ := hφ.exists_commonResolution
    haveI := hWl
    haveI := hWnor
    have hYv : Mori.IsVariety k sY := hY.1
    have hWv : IsNormalVariety k (p ≫ sX) := hpq.isNormalVariety
    have hqs : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
    have hWq : IsNormalVariety k (q ≫ sY) := by rw [hqs]; exact hWv
    haveI : IsIntegral W := hWv.1.toIsIntegral
    haveI : LocallyOfFiniteType (p ≫ sX) := hWv.1.toLocallyOfFiniteType
    haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
    haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
    haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
    haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
    haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
    obtain ⟨θ, hθ⟩ := hbc.isBirational.exists_functionField_ringHom
    obtain ⟨h', hinv, hq⟩ := hpq.exists_isInverse_compHom
    obtain ⟨D₁, hD₁, -⟩ := ProperDivisorOver.exists_comap_functionFieldMap_valuation_eq hYv q
      hWq.1 hpq.isBirationalMorphism_snd E
    obtain ⟨D₂, hD₂⟩ := exists_properDivisorOver_of_eq_aux hqs D₁
    haveI := D₂.isProper
    have hD₃p : IsProper (MMP.Mori.compDivisorOver p hWv hpq.isBirationalMorphism_fst
        D₂.toDivisorOver).f := (inferInstance : IsProper (D₂.f ≫ p))
    let D₃ : ProperDivisorOver k sX :=
      ⟨MMP.Mori.compDivisorOver p hWv hpq.isBirationalMorphism_fst D₂.toDivisorOver, hD₃p⟩
    have hD₃v : D₃.valuation = D₂.valuation.comap (functionFieldMap p) :=
      MMP.Mori.valuation_compDivisorOver p hWv hpq.isBirationalMorphism_fst D₂.toDivisorOver
    have hcen : HasNonemptyCenter k sX D₃.valuation := D₃.hasNonemptyCenter
    have hFeq : D₃.valuation.comap θ = E.valuation := by
      rw [hD₃v]
      ext y
      have hy := Helpers_lem_voc_sections_non_positive.functionFieldMap_apply_eq_of_ht φ p q h'
        hinv hq θ hθ y
      change D₂.valuation (functionFieldMap p (θ y)) = E.valuation y
      rw [hy, hD₂, ← hD₁]
      rfl
    obtain ⟨b₀, hb₀⟩ :=
      MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor hXn
        hΔ.2.1 hΔ.2.2.1 D₃
    have hpos := hΔ.2.2.2 _ hcen b₀ hb₀
    have hb' : IsLogDiscrepancy sY n' KY (Mori.RationalMap.transformDivisor φ Δ)
        (D₃.valuation.comap θ) b := by
      rw [hFeq]; exact hb
    exact lt_of_lt_of_le hpos (hφ.le_of_isLogDiscrepancy θ hθ hb₀ hb')

end MMP.BCHM.RationalMap
