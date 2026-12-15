module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.AmpleModelBoundariesClosure
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.WeakModelBoundaries
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.WeakModelBoundariesClosed
public import MMP.AlgebraicGeometry.MMP.AmpleModel.SemiampleModelAmplePushforward
public import MMP.AlgebraicGeometry.MMP.AmpleModel.BirationalAmpleModelSemiample
public import MMP.AlgebraicGeometry.MMP.AmpleModel.BirationalAmpleModelPushforward
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveOfEffectivePushforward
public import MMP.AlgebraicGeometry.Positivity.BigOverPseudoEffective
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveContractionBig
public import MMP.AlgebraicGeometry.Positivity.PseudoEffectiveDominant
public import MMP.AlgebraicGeometry.Singularities.Dlt.SmallPerturbationLc
public import MMP.AlgebraicGeometry.Positivity.RelativeNefPlusAmple
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveCommonResolution
public import MMP.AlgebraicGeometry.Divisor.Birational.NumericallyTrivialPullbacks
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardNumericallyTrivial
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Singularities.LogResolution.AntiAmpleCommonResolution
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleNumericalInvariance
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Intersection.RIntersectionNumber
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Positivity.RelativeNefSum
public import MMP.AlgebraicGeometry.MMP.Compactification.KltCompactificationExistsAux
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
import MMP.AlgebraicGeometry.Positivity.BoundaryLinearity
import MMP.AlgebraicGeometry.MMP.Flip.FlippedCurveDiscrepancy

/-!
# Weak log canonical models are limits of ample models

Let `π : X ⟶ U` be a morphism of normal projective varieties over `ℂ`, with `X` `ℚ`-factorial,
and let `(X, Δ)` be a dlt pair with `Δ = S + B`, `S = ⌊Δ⌋`, such that every `ℝ`-divisor on `X`
is numerically equivalent over `U` to a real linear combination of components of `B`. Let
`φ : X ⤏ Y` be a weak log canonical model of `K_X + Δ` over `U` with `Y` `ℚ`-factorial, and `V`
a finite-dimensional affine subspace of the space of Weil `ℝ`-divisors on `X` containing every
real linear combination of components of `B`. Then `𝓦_{φ,S,π}(V) = 𝓐̄_{φ,S,π}(V)`: the
boundaries in `S + V` for which `φ` is a weak log canonical model are exactly the limits of
boundaries for which `φ` is an ample model.

The inclusion `𝓐̄ ⊆ 𝓦` holds because an ample model is a weak log canonical model and `𝓦` is
closed in `S + V`. For the converse, a common resolution of `φ` produces a combination `B'` of
components of `B` with `φ_* B'` ample over `U` and `p^* B' - q^* φ_* B'` exceptional; for
`Δ' ∈ 𝓦` and small `s₀ > 0`, the boundaries `(1 - t) Δ' + t (Δ + s₀ B')`, `0 < t ≤ 1`, lie in
`𝓐` and tend to `Δ'`.

## Main results

* `BCHM.RationalMap.IsWeakLogCanonicalModel.weakLogCanonicalModelBoundaries_eq_closure`:
  `𝓦_{φ,S,π}(V) = 𝓐̄_{φ,S,π}(V)`.

## Implementation notes

The varieties are `ℂ`-schemes with structure morphisms `s_X`, `s_Y`, `s_U`, and `π`, `π_Y` are
morphisms over `ℂ`. The canonical divisor `K` of `X`, of dimension `n`, is explicit, as in
`BCHM.weakLogCanonicalModelBoundaries` and `BCHM.closureAmpleModelBoundaries`. `ℚ`-factoriality
is `Fourfold.IsQFactorial`, which contains normality of the variety.

The reduced part `S = ⌊Δ⌋` is `Flips.reducedPart Δ`, and `B` is given with `Δ = S + B`; the
hypothesis `B ≥ 0` of [BCHM] is omitted, since `Δ - ⌊Δ⌋ ≥ 0` always. A real linear combination
of components of `B` is an `ℝ`-divisor `B'` with `supp B' ⊆ supp B`. The space `V` is an
`AffineSubspace` with finite-dimensional direction. Numerical equivalence over `U` is
`Flips.IsWeilNumericallyEquivalentOver`.

The instances `QuasiCompact s_X` and `CompactSpace Y` follow from the projectivity of `X` and of
`Y` (which is projective over the projective `U`); they are the ones under which numerical
equivalence and `𝓐̄` are stated.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 3.6.12
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips
open scoped Pointwise

section Aux

/-- The push-forward of a real multiple is the multiple of the push-forward. -/
private theorem transformDivisor_smul_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y') (c : ℝ)
    (D : RDivisor X') :
    Mori.RationalMap.transformDivisor φ (c • D) = c • Mori.RationalMap.transformDivisor φ D :=
  (Mori.RationalMap.transformDivisorₗ ℝ φ).map_smul c D

/-- The push-forward of a combination of two divisors. -/
private theorem transformDivisor_smul_add_smul_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (a b : ℝ) (D E : RDivisor X') :
    Mori.RationalMap.transformDivisor φ (a • D + b • E) =
      a • Mori.RationalMap.transformDivisor φ D + b • Mori.RationalMap.transformDivisor φ E := by
  rw [map_add, transformDivisor_smul_aux, transformDivisor_smul_aux]

/-- Real linear equivalence over a base is reflexive. -/
private theorem rLE_refl_aux {X' U' : Scheme.{0}} [IsLocallyNoetherian X'] [CompactSpace X']
    [IsNormal X'] (π' : X' ⟶ U') (D : RDivisor X') : RDivisor.RLinearlyEquivalentOver π' D D :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

/-- An ample `ℝ`-divisor is semiample. -/
private theorem isSemiampleOver_of_isRelativelyAmple_aux {Y' U' : Scheme.{0}} [IsIntegral Y']
    [IsLocallyNoetherian Y'] [IsNormal Y'] [CompactSpace Y'] {πY' : Y' ⟶ U'} [IsProper πY']
    {D : RDivisor Y'} (hD : IsRelativelyAmple πY' D) : RDivisor.IsSemiampleOver πY' D := by
  obtain ⟨ma, ra, La, hma, hra, hLa, hHa⟩ := id hD
  have hid : IsRCartierPullback (𝟙 Y') D D :=
    Helpers_thm_bqp_klt_compactification.isRCartierPullback_id' (fun j => (hLa j).1) hHa
  exact ⟨Y', inferInstance, inferInstance, inferInstance, πY', 𝟙 Y', D, D, inferInstance,
    inferInstance, Category.id_comp _, hD, hid, rLE_refl_aux πY' D⟩

section LogCanonical

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A convex combination of two log canonical boundaries on a `ℚ`-factorial variety is log
canonical. -/
private theorem isLogCanonical_smul_add_smul_aux (hQ : ∀ D : RDivisor X, IsCartierCombination D)
    {n : ℕ} {K : Divisor X} {D₁ D₂ : RDivisor X} (h₁ : IsLogCanonical sX n K D₁)
    (h₂ : IsLogCanonical sX n K D₂) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsLogCanonical sX n K ((1 - t) • D₁ + t • D₂) := by
  refine ⟨⟨h₁.1.isNormalVariety, fun E => ?_⟩, h₁.2.1, hQ _, fun F hF a ha => ?_⟩
  · have b1 := h₁.1.isBoundary E
    have b2 := h₂.1.isBoundary E
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
    constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2]
  · obtain ⟨q, hq⟩ := ha.exists_linearMap_isDiscrepancy_sub
    have e1 := h₁.2.2.2 F hF _ (hq D₁ (hQ _))
    have e2 := h₂.2.2.2 F hF _ (hq D₂ (hQ _))
    have hzero : (1 - t) * q (D₁ - ((1 - t) • D₁ + t • D₂)) +
        t * q (D₂ - ((1 - t) • D₁ + t • D₂)) = 0 := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      have : (1 - t) • (D₁ - ((1 - t) • D₁ + t • D₂)) + t • (D₂ - ((1 - t) • D₁ + t • D₂)) = 0 := by
        module
      rw [this, map_zero]
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) (show 0 ≤ a - q (D₁ - ((1 - t) • D₁ + t • D₂)) + 1 by
      linarith), mul_nonneg ht0 (show 0 ≤ a - q (D₂ - ((1 - t) • D₁ + t • D₂)) + 1 by linarith)]

end LogCanonical

section Direction

variable {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
  {sU : U ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [LocallyOfFiniteType sX] [QuasiCompact sX] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
  [CompactSpace Y] [LocallyOfFiniteType sY] [QuasiCompact sY] [IsLocallyNoetherian U] [IsNormal U]
  [U.IsSeparated] {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y}

/-- **An ample direction.** Let `(W, p, q)` be a common resolution of the birational contraction
`φ : X ⤏ Y`. If every `ℝ`-divisor on `X` is numerically equivalent over `U` to a real combination
of components of `B`, there is such a combination `B'` with `φ_* B'` ample over `U` and
`p_* (p^* B' - q^* φ_* B') = 0`. -/
private theorem exists_ample_direction_aux
    (hXQ : Fourfold.IsQFactorial sX) (hXp : Mori.IsProjectiveVariety ℂ sX)
    (hYQ : Fourfold.IsQFactorial sY) (hYp : Mori.IsProjectiveVariety ℂ sY)
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    (hπ : π ≫ sU = sX) (hπY : πY ≫ sU = sY)
    (hbc : IsBirationalContractionOver π πY φ) {B : RDivisor X}
    (hB : ∀ D : RDivisor X, ∃ B' : RDivisor X, B'.support ⊆ B.support ∧
      IsWeilNumericallyEquivalentOver ℂ sX π D B')
    {W : Scheme.{0}} {p : W ⟶ X} {q : W ⟶ Y} [IsLocallyNoetherian W] [IsNormal W]
    [CompactSpace W] (hpq : IsCommonResolution sX sY φ p q) :
    ∃ (B' : RDivisor X) (pB' qB' : RDivisor W), B'.support ⊆ B.support ∧
      IsRelativelyAmple πY (Mori.RationalMap.transformDivisor φ B') ∧
      IsRCartierPullback p B' pB' ∧
      IsRCartierPullback q (Mori.RationalMap.transformDivisor φ B') qB' ∧
      Mori.RationalMap.transformDivisor (X := W) p.toRationalMap (pB' - qB') = 0 := by
  classical
  have hXn : IsNormalVariety ℂ sX := ⟨hXp.toIsVariety, inferInstance⟩
  have hYn : IsNormalVariety ℂ sY := ⟨hYp.toIsVariety, inferInstance⟩
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hYq : Mori.IsQuasiProjectiveVariety ℂ sY :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sY
  have hUq : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hqY : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hqY]; exact hWp
  haveI : IsIntegral W := hWp.1.toIsIntegral
  have hpb := hpq.isBirationalMorphism_fst
  have hqb := hpq.isBirationalMorphism_snd
  haveI : IsDominant p := hpb.isDominant
  haveI : IsDominant q := hqb.isDominant
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsProper πY := hbc.isGrothendieckProjective_target.isProper
  obtain ⟨L0, hL0⟩ :=
    (relativelyAmple_basics sY sU hYn hUn πY hπY).1 hbc.isGrothendieckProjective_target
  have hHamp : IsRelativelyAmple πY (Divisor.toRDivisor L0) :=
    ⟨1, fun _ => 1, fun _ => L0, le_rfl, fun _ => one_pos, fun _ => hL0, by simp⟩
  have hHc : IsCartierCombination (Divisor.toRDivisor L0) :=
    ⟨1, fun _ => 1, fun _ => L0, fun _ => hL0.1, by simp [toRDivisor_eq_mapCoeffs]⟩
  obtain ⟨qH, hqH, -⟩ := MMP.Flips.existsUnique_isRCartierPullback q hHc
  set G : RDivisor X := Mori.RationalMap.transformDivisor (X := W) p.toRationalMap qH with hG
  have hqH0 : Mori.RationalMap.transformDivisor (X := W) q.toRationalMap qH =
      Divisor.toRDivisor L0 := transformDivisor_of_isRCartierPullback hYn hWq hqb hqH
  have hφG : Mori.RationalMap.transformDivisor φ G = Divisor.toRDivisor L0 := by
    rw [← hqH0, hpq.transformDivisor_snd_eq hXn hYn hbc qH]
  obtain ⟨B1, hB1s, hB1⟩ := hB (-G)
  set B' : RDivisor X := -B1 with hB'
  have hB's : B'.support ⊆ B.support := by
    rw [hB', Finsupp.support_neg]; exact hB1s
  set N : RDivisor X := B' - G with hNdef
  have hN : IsWeilNumericallyEquivalentOver ℂ sX π N 0 := by
    have : N - 0 = -G - B1 := by rw [hNdef, hB']; abel
    show IsNumericallyTrivialOver ℂ sX π (N - 0)
    rw [this]; exact hB1
  have hNc : IsCartierCombination (Mori.RationalMap.transformDivisor φ N) :=
    hYQ.isCartierCombination _
  have hNy := hbc.isWeilNumericallyEquivalentOver_transformDivisor hXq hYq hUq hπ hπY hN hNc
  have hφB' : Mori.RationalMap.transformDivisor φ B' =
      Mori.RationalMap.transformDivisor φ N + Divisor.toRDivisor L0 := by
    have : B' = N + G := by rw [hNdef]; abel
    rw [this, map_add, hφG]
  have hamp : IsRelativelyAmple πY (Mori.RationalMap.transformDivisor φ B') := by
    refine IsRelativelyAmple.of_isWeilNumericallyEquivalentOver hYp hUp hπY hHamp ?_
    have : Mori.RationalMap.transformDivisor φ B' - Divisor.toRDivisor L0 =
        Mori.RationalMap.transformDivisor φ N - 0 := by rw [hφB']; abel
    show IsNumericallyTrivialOver ℂ sY πY (_ - _)
    rw [this]; exact hNy
  obtain ⟨pN, hpN, -⟩ := existsUnique_isRCartierPullback p (hXQ.isCartierCombination N)
  obtain ⟨qN, hqN, -⟩ := existsUnique_isRCartierPullback q hNc
  have hpNq : pN = qN :=
    hbc.isRCartierPullback_eq_of_numericallyTrivial hXn hXq hYn hpq hN hpN hqN
  obtain ⟨pG, hpG, -⟩ := existsUnique_isRCartierPullback p (hXQ.isCartierCombination G)
  have hpB' : IsRCartierPullback p B' (pN + pG) := by
    have := IsRCartierPullback.smul_add_smul hpN hpG 1 1
    have e : (1 : ℝ) • N + (1 : ℝ) • G = B' := by rw [hNdef]; module
    rw [e] at this
    simpa only [one_smul] using this
  have hqB' : IsRCartierPullback q (Mori.RationalMap.transformDivisor φ B') (qN + qH) := by
    have := IsRCartierPullback.smul_add_smul hqN hqH 1 1
    simp only [one_smul] at this
    rwa [← hφB'] at this
  refine ⟨B', pN + pG, qN + qH, hB's, hamp, hpB', hqB', ?_⟩
  have h1 : Mori.RationalMap.transformDivisor (X := W) p.toRationalMap pG =
      G := transformDivisor_of_isRCartierPullback hXn hWp hpb hpG
  have e : pN + pG - (qN + qH) = pG - qH := by rw [hpNq]; abel
  rw [e, map_sub, h1]
  simp [hG]

/-- A log canonical pair is a log pair. -/
private theorem isLogPair_of_isLogCanonical_aux [LocallyOfFiniteType sX]
    (hXQ : Fourfold.IsQFactorial sX) {n : ℕ} {K : Divisor X} {D : RDivisor X}
    (h : IsLogCanonical sX n K D) : IsLogPair sX D :=
  ⟨h.1.isNormalVariety, DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => (h.1.isBoundary P).1,
    n, K, h.2.1, hXQ.isCartierCombination _⟩

/-- **The convex combinations are semiample models.** Let `φ : X ⤏ Y` be a weak log canonical
model of `K + Δ₀` and of `K + Δ₁`, and `B'` a divisor with `φ_* B'` ample over `U` and
`p_* (p^* B' - q^* φ_* B') = 0` on a common resolution `(W, p, q)`. Then `φ` is a semiample model
of `K + (1 - t) Δ₀ + t (Δ₁ + s B')`, with ample push-forward, for `0 < t ≤ 1` and `s > 0`. -/
private theorem isSemiampleModel_smul_add_smul_aux
    (hXQ : Fourfold.IsQFactorial sX) (hXp : Mori.IsProjectiveVariety ℂ sX)
    (hYQ : Fourfold.IsQFactorial sY) (hYp : Mori.IsProjectiveVariety ℂ sY)
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    (hπ : π ≫ sU = sX) (hπY : πY ≫ sU = sY)
    {n : ℕ} {K : Divisor X} {Δ₀ Δ₁ B' : RDivisor X}
    (hφ₀ : IsWeakLogCanonicalModel sX sY π πY n K Δ₀ φ)
    (hφ₁ : IsWeakLogCanonicalModel sX sY π πY n K Δ₁ φ)
    {W : Scheme.{0}} {p : W ⟶ X} {q : W ⟶ Y} [IsLocallyNoetherian W] [IsNormal W]
    [CompactSpace W] (hpq : IsCommonResolution sX sY φ p q) {pB' qB' : RDivisor W}
    (hamp : IsRelativelyAmple πY (Mori.RationalMap.transformDivisor φ B'))
    (hpB' : IsRCartierPullback p B' pB')
    (hqB' : IsRCartierPullback q (Mori.RationalMap.transformDivisor φ B') qB')
    (hpush0 : Mori.RationalMap.transformDivisor (X := W) p.toRationalMap (pB' - qB') = 0)
    {t s : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hs : 0 < s) :
    IsSemiampleModel sX sY π πY φ
        (Divisor.toRDivisor K + ((1 - t) • Δ₀ + t • (Δ₁ + s • B'))) ∧
      IsRelativelyAmple πY (Mori.RationalMap.transformDivisor φ
        (Divisor.toRDivisor K + ((1 - t) • Δ₀ + t • (Δ₁ + s • B')))) := by
  classical
  have hbc : IsBirationalContractionOver π πY φ := hφ₀.isNonPositive.isBirationalContractionOver
  have hXn : IsNormalVariety ℂ sX := ⟨hXp.toIsVariety, inferInstance⟩
  have hYn : IsNormalVariety ℂ sY := ⟨hYp.toIsVariety, inferInstance⟩
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hYq : Mori.IsQuasiProjectiveVariety ℂ sY :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sY
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  haveI : IsProper πY := hbc.isGrothendieckProjective_target.isProper
  haveI : AlgebraicGeometry.IsVariety ℂ sY := hYp.toIsVariety
  have hΔ₀ := isLogPair_of_isLogCanonical_aux hXQ hφ₀.isLogCanonical
  have hΔ₁ := isLogPair_of_isLogCanonical_aux hXQ hφ₁.isLogCanonical
  have hK : K.IsCanonicalDivisor sX n := hφ₀.isLogCanonical.2.1
  obtain ⟨pD₀, hpD₀, -⟩ :=
    existsUnique_isRCartierPullback p (hXQ.isCartierCombination (Divisor.toRDivisor K + Δ₀))
  obtain ⟨pD₁, hpD₁, -⟩ :=
    existsUnique_isRCartierPullback p (hXQ.isCartierCombination (Divisor.toRDivisor K + Δ₁))
  obtain ⟨qD₀, hqD₀, -⟩ := existsUnique_isRCartierPullback q (hYQ.isCartierCombination
    (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ₀)))
  obtain ⟨qD₁, hqD₁, -⟩ := existsUnique_isRCartierPullback q (hYQ.isCartierCombination
    (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ₁)))
  have eD : Divisor.toRDivisor K + ((1 - t) • Δ₀ + t • (Δ₁ + s • B')) =
      (1 : ℝ) • ((1 - t) • (Divisor.toRDivisor K + Δ₀) + t • (Divisor.toRDivisor K + Δ₁)) +
        (t * s) • B' := by module
  rw [eD]
  have hpD := IsRCartierPullback.smul_add_smul
    (IsRCartierPullback.smul_add_smul hpD₀ hpD₁ (1 - t) t) hpB' 1 (t * s)
  have hqD := IsRCartierPullback.smul_add_smul
    (IsRCartierPullback.smul_add_smul hqD₀ hqD₁ (1 - t) t) hqB' 1 (t * s)
  have eφ : Mori.RationalMap.transformDivisor φ
      ((1 : ℝ) • ((1 - t) • (Divisor.toRDivisor K + Δ₀) + t • (Divisor.toRDivisor K + Δ₁)) +
        (t * s) • B') =
      (1 : ℝ) • ((1 - t) • Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ₀) +
        t • Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ₁)) +
        (t * s) • Mori.RationalMap.transformDivisor φ B' := by
    rw [transformDivisor_smul_add_smul_aux, transformDivisor_smul_add_smul_aux]
  rw [← eφ] at hqD
  have hnef : IsRelativelyNef ℂ sY πY ((1 - t) •
      Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ₀) +
      t • Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ₁)) :=
    (hφ₀.isRelativelyNef.smul (sub_nonneg.2 ht1)).add (hφ₁.isRelativelyNef.smul ht0.le)
  have hampt : IsRelativelyAmple πY (Mori.RationalMap.transformDivisor φ
      ((1 : ℝ) • ((1 - t) • (Divisor.toRDivisor K + Δ₀) + t • (Divisor.toRDivisor K + Δ₁)) +
        (t * s) • B')) := by
    rw [eφ, one_smul]
    exact IsRelativelyNef.isRelativelyAmple_add_of_isGrothendieckProjective hUn
      hbc.isGrothendieckProjective_target hπY hnef
      (hamp.smul (mul_pos ht0 hs))
  refine ⟨⟨hYn, ?_, isSemiampleOver_of_isRelativelyAmple_aux hampt⟩, hampt⟩
  have e₀ := hφ₀.isNonPositive.transformDivisor_sub_nonneg hXq hYq hK hΔ₀ hpq hpD₀ hqD₀
  have e₁ := hφ₁.isNonPositive.transformDivisor_sub_nonneg hXq hYq hK hΔ₁ hpq hpD₁ hqD₁
  have hpush : 0 ≤ Mori.RationalMap.transformDivisor (X := W) p.toRationalMap
      (((1 : ℝ) • ((1 - t) • pD₀ + t • pD₁) + (t * s) • pB') -
        ((1 : ℝ) • ((1 - t) • qD₀ + t • qD₁) + (t * s) • qB')) := by
    have : ((1 : ℝ) • ((1 - t) • pD₀ + t • pD₁) + (t * s) • pB') -
        ((1 : ℝ) • ((1 - t) • qD₀ + t • qD₁) + (t * s) • qB') =
        (1 - t) • (pD₀ - qD₀) + t • (pD₁ - qD₁) + (t * s) • (pB' - qB') := by module
    rw [this, map_add, map_add, transformDivisor_smul_aux, transformDivisor_smul_aux,
      transformDivisor_smul_aux, hpush0, smul_zero, add_zero]
    intro P
    have h0 := e₀ P
    have h1 := e₁ P
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.coe_zero, Pi.zero_apply] at h0 h1 ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) h0, mul_nonneg ht0.le h1]
  exact (hbc.isNonPositive_of_transformDivisor_nonneg hXn hXq hYn hYq hpq hpD hqD
    (hampt.isRelativelyNef sY) hpush).1

/-- If an `ℝ`-divisor on `X` is pseudo-effective over `U`, the structure morphism of a common
resolution forces `π_Y` to be dominant. -/
private theorem isDominant_of_isPseudoEffectiveOver_aux
    (hbc : IsBirationalContractionOver π πY φ) {D : RDivisor X} (hD : D.IsPseudoEffectiveOver π)
    {W : Scheme.{0}} {p : W ⟶ X} {q : W ⟶ Y} [IsLocallyNoetherian W] [IsNormal W]
    [CompactSpace W] [IsDominant p] (hpq : IsCommonResolution sX sY φ p q) : IsDominant πY := by
  haveI : IsDominant π := hD.isDominant
  have hπpq : p ≫ π = q ≫ πY := hpq.comp_eq_comp_of_isOver hbc.isOver
  have h1 : IsDominant (q ≫ πY) := by rw [← hπpq]; infer_instance
  refine ⟨Dense.mono ?_ h1.denseRange⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨q x, by simp [Scheme.Hom.comp_apply]⟩

/-- A `D`-non-positive birational contraction with ample push-forward makes `D` pseudo-effective
over `U` as soon as `π_Y` is dominant. -/
private theorem isPseudoEffectiveOver_of_ample_aux
    (hXn : IsNormalVariety ℂ sX) (hYn : IsNormalVariety ℂ sY)
    (hUv : Mori.IsQuasiProjectiveVariety ℂ sU)
    {D : RDivisor X} (hnp : IsNonPositive sX sY π πY φ D) [IsDominant πY]
    (hamp : IsRelativelyAmple πY (Mori.RationalMap.transformDivisor φ D)) :
    D.IsPseudoEffectiveOver π := by
  have hπYp : IsGrothendieckProjective πY :=
    hnp.isBirationalContractionOver.isGrothendieckProjective_target
  have hbigY : RDivisor.IsBigOver πY (Mori.RationalMap.transformDivisor φ D) :=
    RDivisor.isBigOver_of_rLinearlyEquivalentOver_add
      ((isQuasiProjectiveVariety_iff ℂ sU).1 hUv).1 πY hπYp hamp (le_refl 0)
      (by rw [add_zero]; exact rLE_refl_aux _ _)
  exact RDivisor.IsBigOver.isPseudoEffectiveOver_of_isQuasiProjectiveVariety hUv
    ((hnp.isBigOver_iff hXn hYn).2 hbigY)

/-- An ample model is a weak log canonical model. -/
private theorem isWeakLogCanonicalModel_of_isAmpleModel_aux
    (hXp : Mori.IsProjectiveVariety ℂ sX) (hYp : Mori.IsProjectiveVariety ℂ sY)
    (hYq : Mori.IsQuasiProjectiveVariety ℂ sY)
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    (hπ : π ≫ sU = sX) (hπY : πY ≫ sU = sY) (hbc : IsBirationalContractionOver π πY φ)
    {n : ℕ} {K : Divisor X} {D₀ : RDivisor X} (hlc : IsLogCanonical sX n K D₀) {H : RDivisor Y}
    (h : IsAmpleModel sX sY π πY φ (Divisor.toRDivisor K + D₀) H) :
    IsWeakLogCanonicalModel sX sY π πY n K D₀ φ := by
  have hXn : IsNormalVariety ℂ sX := ⟨hXp.toIsVariety, inferInstance⟩
  have hsemi := h.isSemiampleModel hXn hXp hUp hπ hπY hbc.isBirational
  have hlin := h.rLinearlyEquivalentOver_transformDivisor hXn hXp hUn hUp hπ hπY hbc.isBirational
  have hnum := hlin.isWeilNumericallyEquivalentOver (k := ℂ) (sX := sY)
  have hamp := IsRelativelyAmple.of_isWeilNumericallyEquivalentOver hYp hUp hπY
    h.isRelativelyAmple hnum
  exact ⟨hlc, hYq, hsemi.isNonPositive, hamp.isRelativelyNef sY⟩

/-- **The closure of the ample model locus lies in the weak log canonical model locus.** -/
private theorem closure_subset_weak_aux [Mori.IsQuasiProjectiveVariety ℂ sU]
    (hXQ : Fourfold.IsQFactorial sX) (hXp : Mori.IsProjectiveVariety ℂ sX)
    (hYp : Mori.IsProjectiveVariety ℂ sY) (hYq : Mori.IsQuasiProjectiveVariety ℂ sY)
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    (hπ : π ≫ sU = sX) (hπY : πY ≫ sU = sY) (hbc : IsBirationalContractionOver π πY φ)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) (S : RDivisor X)
    (V : AffineSubspace ℝ (RDivisor X)) [FiniteDimensional ℝ V.direction]
    (h0 : (0 : RDivisor X) ∈ V) {Δ₀ : RDivisor X}
    (hΔ₀ : Δ₀ ∈ closureAmpleModelBoundaries sX sY n K π πY φ S (V : Set (RDivisor X))) :
    Δ₀ ∈ weakLogCanonicalModelBoundaries sX sY n K π πY φ S (V : Set (RDivisor X)) := by
  classical
  obtain ⟨hmem, hcl⟩ := hΔ₀
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  set b := Module.finBasis ℝ V.direction with hb
  set d := Module.finrank ℝ V.direction with hd
  let L : (Fin d → ℝ) →ₗ[ℝ] RDivisor X :=
    V.direction.subtype ∘ₗ (b.equivFun.symm : (Fin d → ℝ) ≃ₗ[ℝ] V.direction).toLinearMap
  let f : (Fin d → ℝ) →ᵃ[ℝ] RDivisor X := AffineMap.const ℝ _ S + L.toAffineMap
  have hfx : ∀ x, f x = S + L x := fun x => rfl
  have hLV : ∀ x, L x ∈ V := fun x => by
    have hx : L x ∈ V.direction := (b.equivFun.symm x).2
    simpa using AffineSubspace.vadd_mem_of_mem_direction hx h0
  have hrange : Set.range f ⊆ S +ᵥ (V : Set (RDivisor X)) := by
    rintro _ ⟨x, rfl⟩
    exact Set.mem_vadd_set.2 ⟨L x, hLV x, by rw [hfx]; rfl⟩
  have hsurj : ∀ Δ₁ ∈ S +ᵥ (V : Set (RDivisor X)), ∃ x, f x = Δ₁ := by
    intro Δ₁ hΔ₁
    obtain ⟨v, hv, rfl⟩ := Set.mem_vadd_set.1 hΔ₁
    have hvd : v ∈ V.direction := by
      simpa using AffineSubspace.vsub_mem_direction hv h0
    refine ⟨b.equivFun ⟨v, hvd⟩, ?_⟩
    rw [hfx]
    simp [L]
  have hclosed := isClosed_preimage_weakLogCanonicalModelBoundaries sU hXq hXQ hYq hπ hπY hbc hK
    S (V : AffineSubspace ℝ (RDivisor X)) f hrange
  let L2 : (Fin d → ℝ) →ₗ[ℝ] (Mori.PrimeDivisor X → ℝ) := Finsupp.lcoeFun ∘ₗ L
  have hL2 : LinearMap.ker L2 = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    have h1 : L x = L y := DFunLike.coe_injective hxy
    exact b.equivFun.symm.injective (Subtype.ext h1)
  have hemb : Topology.IsClosedEmbedding L2 := LinearMap.isClosedEmbedding_of_injective hL2
  let c : (Fin d → ℝ) → (Mori.PrimeDivisor X → ℝ) := fun x => ⇑(f x)
  have hc : c = fun x => (⇑S) + L2 x := by
    funext x; change ⇑(f x) = _; rw [hfx]; rfl
  have hcemb : Topology.IsClosedEmbedding c := by
    rw [hc]
    exact (Homeomorph.addLeft (⇑S : Mori.PrimeDivisor X → ℝ)).isClosedEmbedding.comp hemb
  set T := ⇑f ⁻¹' weakLogCanonicalModelBoundaries sX sY n K π πY φ S (V : Set (RDivisor X))
    with hT
  have hsub : (fun D : RDivisor X => (⇑D : Mori.PrimeDivisor X → ℝ)) ''
      ampleModelBoundaries sX sY n K π πY φ S (V : Set (RDivisor X)) ⊆ c '' T := by
    rintro _ ⟨D, hD, rfl⟩
    obtain ⟨⟨⟨hvadd, hpair, hlc⟩, hpe⟩, H, hH⟩ := hD
    have hvadd' : D ∈ S +ᵥ (V : Set (RDivisor X)) := by
      obtain ⟨B1, ⟨hB1V, -⟩, hB1⟩ := Set.mem_vadd_set.1 hvadd
      exact Set.mem_vadd_set.2 ⟨B1, hB1V, hB1⟩
    obtain ⟨x, hx⟩ := hsurj D hvadd'
    refine ⟨x, ?_, by simp [c, hx]⟩
    show f x ∈ weakLogCanonicalModelBoundaries sX sY n K π πY φ S (V : Set (RDivisor X))
    rw [hx]
    exact ⟨⟨⟨hvadd, hpair, hlc⟩, hpe⟩,
      isWeakLogCanonicalModel_of_isAmpleModel_aux hXp hYp hYq hUn hUp hπ hπY hbc hlc hH⟩
  have hclosedImg : IsClosed (c '' T) := hcemb.isClosedMap _ hclosed
  have hmem' : (⇑Δ₀ : Mori.PrimeDivisor X → ℝ) ∈ c '' T := by
    have := closure_mono hsub hcl
    rwa [hclosedImg.closure_eq] at this
  obtain ⟨x₀, hx₀T, hx₀⟩ := hmem'
  obtain ⟨y, hy⟩ := hsurj Δ₀ hmem
  have hxy : x₀ = y := hcemb.injective (hx₀.trans (by simp [c, hy]))
  subst hxy
  rw [← hy]
  exact hx₀T

/-- **Weak log canonical models are limits of ample models.** -/
private theorem weak_subset_closure_aux [Mori.IsQuasiProjectiveVariety ℂ sU]
    (hXQ : Fourfold.IsQFactorial sX) (hXp : Mori.IsProjectiveVariety ℂ sX)
    (hYQ : Fourfold.IsQFactorial sY) (hYp : Mori.IsProjectiveVariety ℂ sY)
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    (hπ : π ≫ sU = sX) (hπY : πY ≫ sU = sY)
    {n : ℕ} {K : Divisor X} {Δ B : RDivisor X} (hK : K.IsCanonicalDivisor sX n)
    (hΔ : IsDivisoriallyLogTerminal sX Δ)
    (hΔB : Δ = Divisor.toRDivisor (reducedPart Δ) + B)
    (hB : ∀ D : RDivisor X, ∃ B' : RDivisor X, B'.support ⊆ B.support ∧
      IsWeilNumericallyEquivalentOver ℂ sX π D B')
    (hφ : IsWeakLogCanonicalModel sX sY π πY n K Δ φ)
    (V : AffineSubspace ℝ (RDivisor X))
    (hV : ∀ B' : RDivisor X, B'.support ⊆ B.support → B' ∈ V) {Δ' : RDivisor X}
    (hΔ' : Δ' ∈ weakLogCanonicalModelBoundaries sX sY n K π πY φ
      (Divisor.toRDivisor (reducedPart Δ)) (V : Set (RDivisor X))) :
    Δ' ∈ closureAmpleModelBoundaries sX sY n K π πY φ
      (Divisor.toRDivisor (reducedPart Δ)) (V : Set (RDivisor X)) := by
  classical
  set S : RDivisor X := Divisor.toRDivisor (reducedPart Δ) with hS
  have hbc : IsBirationalContractionOver π πY φ := hφ.isNonPositive.isBirationalContractionOver
  have hXn : IsNormalVariety ℂ sX := ⟨hXp.toIsVariety, inferInstance⟩
  have hYn : IsNormalVariety ℂ sY := ⟨hYp.toIsVariety, inferInstance⟩
  have hQ : ∀ D : RDivisor X, IsCartierCombination D := fun D => hXQ.isCartierCombination D
  obtain ⟨⟨⟨hvadd, hpair', hlc'⟩, hpe'⟩, hφ'⟩ := hΔ'
  obtain ⟨B'', ⟨hB''V, hB''e⟩, hB''eq⟩ := Set.mem_vadd_set.1 hvadd
  have hΔ'eq : Δ' = S + B'' := by rw [← hB''eq]; rfl
  have hmem : Δ' ∈ S +ᵥ (V : Set (RDivisor X)) := Set.mem_vadd_set.2 ⟨B'', hB''V, hB''eq⟩
  refine ⟨hmem, ?_⟩
  obtain ⟨W, p, q, hpq, -, hWln, hWn, hWc, -⟩ :=
    MMP.Mori.RationalMap.IsBirational.exists_isCommonResolution_isRelativelyAmpleCartier_neg sU
      hXn hYn hbc.isGrothendieckProjective hbc.isGrothendieckProjective_target hπ hπY
      hbc.isBirational hbc.isOver
  haveI := hWln
  haveI := hWn
  haveI := hWc
  haveI : IsIntegral W := hpq.isNormalVariety.1.toIsIntegral
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  obtain ⟨B', pB', qB', hB'supp, hamp, hpB', hqB', hpush0⟩ :=
    exists_ample_direction_aux hXQ hXp hYQ hYp hUn hUp hπ hπY hbc hB hpq
  have hdiff : Δ - Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ) = B := by
    rw [sub_eq_iff_eq_add']; exact hΔB
  have hsuppB : (B'.supp : Set X) ⊆
      (Δ - Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)).supp := by
    rw [hdiff, DivisorWithCoeffs.coe_supp, DivisorWithCoeffs.coe_supp]
    intro x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨E, hE, hx⟩ := hx
    exact ⟨E, hB'supp hE, hx⟩
  obtain ⟨s0, hs0, hlc0⟩ := hΔ.exists_pos_isLogCanonical_add_smul hXQ hsuppB hK
  have hlc1 : IsLogCanonical sX n K (Δ + s0 • B') := hlc0 s0 hs0.le le_rfl
  have hVd : ∀ D, D ∈ V.direction ↔ D ∈ V := fun D => by
    simpa using AffineSubspace.vsub_right_mem_direction_iff_mem (hV 0 (by simp)) D
  have hBV : B ∈ V.direction := (hVd B).2 (hV B subset_rfl)
  have hB'V : B' ∈ V.direction := (hVd B').2 (hV B' hB'supp)
  have hΔb : IsBoundary Δ := hΔ.isBoundary
  have hlb : IsBoundary (Δ + s0 • B') := hlc1.1.isBoundary
  have hnonneg : ∀ P : Mori.PrimeDivisor X, 0 ≤ B.coeff P + s0 * B'.coeff P := by
    intro P
    have hSP : S.coeff P = (⌊Δ.coeff P⌋ : ℝ) := by simp [hS]
    have heq : Δ.coeff P = S.coeff P + B.coeff P := by
      have := congrArg (fun D : RDivisor X => D.coeff P) hΔB
      simpa using this
    by_cases h0 : S.coeff P = 0
    · have hb := (hlb P).1
      simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul] at hb
      linarith
    · have hfl : (⌊Δ.coeff P⌋ : ℝ) ≠ 0 := by rwa [hSP] at h0
      have hΔP := hΔb P
      have hfl0 : 0 ≤ ⌊Δ.coeff P⌋ := Int.floor_nonneg.2 hΔP.1
      have hfl1 : 1 ≤ ⌊Δ.coeff P⌋ := by
        have : ⌊Δ.coeff P⌋ ≠ 0 := by exact_mod_cast hfl
        omega
      have hΔ1 : 1 ≤ Δ.coeff P := by
        have h1 := Int.floor_le (Δ.coeff P)
        have h2 : (1 : ℝ) ≤ ⌊Δ.coeff P⌋ := by exact_mod_cast hfl1
        linarith
      have hΔeq1 : Δ.coeff P = 1 := le_antisymm hΔP.2 hΔ1
      have hfloor1 : ⌊Δ.coeff P⌋ = 1 := by rw [hΔeq1]; simp
      have hBP : B.coeff P = 0 := by
        rw [hSP, hfloor1] at heq
        push_cast at heq
        linarith
      have hB'P : B'.coeff P = 0 := by
        by_contra hne
        have hmemB' : P ∈ B'.support := Finsupp.mem_support_iff.2 hne
        exact (Finsupp.mem_support_iff.1 (hB'supp hmemB')) hBP
      rw [hBP, hB'P]; simp
  have hmemA : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (1 - t) • Δ' + t • (Δ + s0 • B') ∈
        ampleModelBoundaries sX sY n K π πY φ S (V : Set (RDivisor X)) := by
    intro t ht0 ht1
    have hlct := isLogCanonical_smul_add_smul_aux hQ hlc' hlc1 ht0.le ht1
    obtain ⟨hsm, hampt⟩ := isSemiampleModel_smul_add_smul_aux hXQ hXp hYQ hYp hUn hUp hπ hπY
      hφ' hφ hpq hamp hpB' hqB' hpush0 ht0 ht1 hs0
    have hBt : (1 - t) • B'' + t • (B + s0 • B') ∈ V :=
      (hVd _).1 <| add_mem (Submodule.smul_mem _ _ ((hVd _).2 hB''V))
        (Submodule.smul_mem _ _ (add_mem hBV (Submodule.smul_mem _ _ hB'V)))
    have hBte : ((1 - t) • B'' + t • (B + s0 • B')).IsEffective := by
      refine DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => ?_
      have h1 : 0 ≤ B'' P := DivisorWithCoeffs.isEffective_iff_nonneg.1 hB''e P
      have h2 : 0 ≤ B P + s0 * B' P := hnonneg P
      show (0 : ℝ) ≤ ((1 - t) • B'' + t • (B + s0 • B')) P
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg (sub_nonneg.2 ht1) h1, mul_nonneg ht0.le h2]
    have hvadd_t : (1 - t) • Δ' + t • (Δ + s0 • B') ∈
        S +ᵥ {B₀ ∈ (V : Set (RDivisor X)) | B₀.IsEffective} := by
      refine Set.mem_vadd_set.2 ⟨_, ⟨hBt, hBte⟩, ?_⟩
      show S + _ = _
      rw [hΔ'eq, hΔB]
      module
    haveI : IsDominant πY := isDominant_of_isPseudoEffectiveOver_aux hbc hpe' hpq
    have hpe_t := isPseudoEffectiveOver_of_ample_aux hXn hYn
      ‹Mori.IsQuasiProjectiveVariety ℂ sU› hsm.isNonPositive hampt
    exact ⟨⟨⟨hvadd_t, isLogPair_of_isLogCanonical_aux hXQ hlct, hlct⟩, hpe_t⟩, _,
      IsSemiampleModel.isAmpleModel_transformDivisor hXp hUp hπ hπY hsm hampt⟩
  refine mem_closure_of_tendsto (f := fun t : ℝ =>
    (⇑((1 - t) • Δ' + t • (Δ + s0 • B')) : Mori.PrimeDivisor X → ℝ))
    (b := nhdsWithin (0 : ℝ) (Set.Ioi 0)) ?_ ?_
  · refine tendsto_pi_nhds.2 fun P => ?_
    have hc : Continuous fun t : ℝ => (1 - t) * Δ' P + (t * Δ P + t * (s0 * B' P)) := by
      fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact ⟨_, hmemA t ht.1 ht.2.le, rfl⟩

end Direction

end Aux

/-- **Weak log canonical models are limits of ample models** (BCHM, Lemma 3.6.12). Let
`π : X ⟶ U` be a morphism of normal projective varieties over `ℂ` with `X` `ℚ`-factorial, `K` a
canonical divisor of `X` of dimension `n`, and `(X, Δ)` a dlt pair with `Δ = ⌊Δ⌋ + B`, such that
every `ℝ`-divisor on `X` is numerically equivalent over `U` to a real linear combination of
components of `B`. Let `φ : X ⤏ Y` be a weak log canonical model of `K + Δ` over `U` with `Y`
`ℚ`-factorial, and `V` a finite-dimensional affine subspace of `ℝ`-divisors on `X` containing every
real linear combination of components of `B`. Then `𝓦_{φ,⌊Δ⌋,π}(V) = 𝓐̄_{φ,⌊Δ⌋,π}(V)`. -/
@[mmp "lem_bcv_ample_trick"]
public theorem IsWeakLogCanonicalModel.weakLogCanonicalModelBoundaries_eq_closure
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [QuasiCompact sX] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {n : ℕ} {K : Divisor X} {Δ B : RDivisor X}
    (hXq : Fourfold.IsQFactorial sX) (hXp : Mori.IsProjectiveVariety ℂ sX)
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    (hπ : π ≫ sU = sX) (hπY : πY ≫ sU = sY) (hK : K.IsCanonicalDivisor sX n)
    (hΔ : IsDivisoriallyLogTerminal sX Δ)
    (hΔB : Δ = Divisor.toRDivisor (reducedPart Δ) + B)
    (hB : ∀ D : RDivisor X, ∃ B' : RDivisor X, B'.support ⊆ B.support ∧
      IsWeilNumericallyEquivalentOver ℂ sX π D B')
    (hφ : IsWeakLogCanonicalModel sX sY π πY n K Δ φ) (hYq : Fourfold.IsQFactorial sY)
    (V : AffineSubspace ℝ (RDivisor X)) [FiniteDimensional ℝ V.direction]
    (hV : ∀ B' : RDivisor X, B'.support ⊆ B.support → B' ∈ V) :
    weakLogCanonicalModelBoundaries sX sY n K π πY φ (Divisor.toRDivisor (reducedPart Δ)) V =
      closureAmpleModelBoundaries sX sY n K π πY φ (Divisor.toRDivisor (reducedPart Δ)) V := by
  classical
  have hbc : IsBirationalContractionOver π πY φ := hφ.isNonPositive.isBirationalContractionOver
  have hYv : AlgebraicGeometry.IsVariety ℂ sY := hφ.isQuasiProjectiveVariety_target.toIsVariety
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  have hYp : Mori.IsProjectiveVariety ℂ sY :=
    IsProjectiveVariety.of_isProjective hUp hbc.isGrothendieckProjective_target hπY
  haveI : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  haveI hUv : AlgebraicGeometry.IsVariety ℂ sU := hUn.1
  haveI : IsNormal U := hUn.2
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  have hV0 : (0 : RDivisor X) ∈ V := hV 0 (by simp)
  refine Set.ext fun Δ' => ⟨fun h => ?_, fun h => ?_⟩
  · exact weak_subset_closure_aux hXq hXp hYq hYp hUn hUp hπ hπY hK hΔ hΔB hB hφ V hV h
  · exact closure_subset_weak_aux hXq hXp hYp hφ.isQuasiProjectiveVariety_target hUn hUp hπ hπY
      hbc hK _ V hV0 h

end MMP.BCHM.RationalMap
