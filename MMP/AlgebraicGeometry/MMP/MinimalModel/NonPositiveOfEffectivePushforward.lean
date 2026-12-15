module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.MMP.Contraction.NonPositiveContraction
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Intersection.CurveProjectionFormula
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveFieldExtension
public import MMP.AlgebraicGeometry.Divisor.Negativity.NegativityLemma
public import MMP.Combinatorics.WeightedGraph.ChainDeterminant
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeBridge
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Divisor.Birational.EffectiveZeroPushforwardExceptional
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Intersection.PullbackCurveDegree

/-!
# Non-positivity of a birational contraction from an effective push-forward

Let `k` be a field of characteristic zero, `U` a separated scheme, `π : X ⟶ U` and `πY : Y ⟶ U`
projective morphisms of normal quasi-projective varieties `X` and `Y` over `k`, `φ : X ⤏ Y` a
birational contraction over `U`, `D` an `ℝ`-Cartier divisor on `X` such that `D' = φ_* D` is
`ℝ`-Cartier and nef over `U`, `(W, p, q)` a common resolution of `φ` with `p : W ⟶ X` and
`q : W ⟶ Y`, and `p^* D` and `q^* D'` pull-backs of `D` and `D'` to `W`. Put `E = p^* D - q^* D'`.
If `p_* E ≥ 0`, then `E ≥ 0`, every prime divisor of `W` with nonzero coefficient in `E` is
exceptional over `Y`, and `φ` is `D`-non-positive in the sense of
`BCHM.RationalMap.IsNonPositive`.

The divisor `-E` is `p`-nef. For a curve `C` in `W` contracted by `p`, `p^* D · C = 0`, and
`q^* D' · C` is either `0` or a positive multiple of `D' · q(C)`. The curve `q(C)` lies over a
point of `U` and `D'` is nef over `U`, which gives `D' · q(C) ≥ 0`. Applying
`Flips.isEffective_of_isRelativelyNef_neg_of_isEffective_transformDivisor` to `p` and `E` gives
`E ≥ 0`. The push-forward `q_* E` equals `φ_* D - D' = 0`, and a nonnegative divisor on `W` with
zero push-forward along `q` has all its components `q`-exceptional.

## Main results

* `BCHM.RationalMap.IsBirationalContractionOver.isNonPositive_of_transformDivisor_nonneg`: if
  `p_* (p^* D - q^* D') ≥ 0`, then `φ` is `D`-non-positive, `p^* D - q^* D' ≥ 0`, and every
  component of `p^* D - q^* D'` is exceptional over `Y`.

## Implementation notes

The hypothesis `CharZero k` is used only by
`Flips.isEffective_of_isRelativelyNef_neg_of_isEffective_transformDivisor`.

Separatedness of `U` is used only to obtain `π ∘ p = πY ∘ q`. The `ℝ`-Cartier conditions on `D`
and `D'` are stated as `Flips.IsRCartierPullback p D (p^* D)` and
`Flips.IsRCartierPullback q D' (q^* D')`. Push-forward `p_*` along `p` is
`Mori.RationalMap.transformDivisor` applied to `p.toRationalMap`.

`BCHM.RationalMap.IsNonPositive` quantifies existentially over common resolutions and pull-backs.
The theorem asserts, in addition to `BCHM.RationalMap.IsNonPositive`, that `p^* D - q^* D' ≥ 0` and
that every component of `p^* D - q^* D'` is exceptional over `Y`, for the common resolution
`(W, p, q)` and the pull-backs `p^* D` and `q^* D'` appearing in the hypotheses.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 3.6.3
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

/-- **Non-positivity from an effective push-forward** ([BCHM], Lemma 3.6.3). Let `φ : X ⤏ Y` be a
birational contraction over a separated scheme `U` of normal quasi-projective varieties over a
field of characteristic zero, `(W, p, q)` a common resolution of `φ`, `D` an `ℝ`-Cartier divisor on
`X` such that `D' = φ_* D` is `ℝ`-Cartier and nef over `U`, and `p^* D`, `q^* D'` pull-backs. If
`p_* (p^* D - q^* D') ≥ 0`, then `φ` is `D`-non-positive on the resolution `(W, p, q)`:
`p^* D - q^* D' ≥ 0` and every prime divisor of `W` with nonzero coefficient in `p^* D - q^* D'` is
exceptional over `Y`. -/
@[mmp "lem_bcv_enough_i"]
public theorem IsBirationalContractionOver.isNonPositive_of_transformDivisor_nonneg
    {k : Type u} [Field k] [CharZero k] {X Y U W : Scheme.{u}} [U.IsSeparated]
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsLocallyNoetherian W] [IsNormal W]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [QuasiCompact sY]
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {p : W ⟶ X} {q : W ⟶ Y}
    (hX : IsNormalVariety k sX) (hXq : Mori.IsQuasiProjectiveVariety k sX)
    (hY : IsNormalVariety k sY) (hYq : Mori.IsQuasiProjectiveVariety k sY)
    (hφ : IsBirationalContractionOver π πY φ) (hpq : IsCommonResolution sX sY φ p q)
    {D : RDivisor X} {pD qD' : RDivisor W}
    (hpD : IsRCartierPullback p D pD)
    (hqD' : IsRCartierPullback q (Mori.RationalMap.transformDivisor φ D) qD')
    (hnef : IsRelativelyNef k sY πY (Mori.RationalMap.transformDivisor φ D))
    (hpush : 0 ≤ Mori.RationalMap.transformDivisor (X := W) p.toRationalMap (pD - qD')) :
    IsNonPositive sX sY π πY φ D ∧ 0 ≤ pD - qD' ∧
      ∀ G : Mori.PrimeDivisor W, (pD - qD').coeff G ≠ 0 → IsExceptionalPrimeDivisor sY q G := by
  classical
  have hW : IsNormalVariety k (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsSeparated sX := hX.1.toIsSeparated
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : QuasiCompact sX := hX.1.toQuasiCompact
  haveI : IsSeparated sY := hY.1.toIsSeparated
  haveI : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  haveI : QuasiCompact (p ≫ sX) := hW.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  have hqY : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hW' : IsNormalVariety k (q ≫ sY) := by rw [hqY]; exact hW
  have hπpq : p ≫ π = q ≫ πY := hpq.comp_eq_comp_of_isOver hφ.isOver
  have hpproj : IsProjectiveMorphism p := by
    haveI : AlgebraicGeometry.IsQuasiProjectiveVariety k (p ≫ sX) :=
      (isQuasiProjectiveVariety_iff k _).2 ⟨hW.1, IsQuasiProjective.comp p sX
        (isQuasiProjective_of_isProjective hpq.isGrothendieckProjective_fst)
        ((isQuasiProjectiveVariety_iff k sX).1 hXq).2⟩
    haveI := hX.1
    exact MMP.isProjectiveMorphism_of_isProper_of_isQuasiProjectiveVariety (p ≫ sX) sX p rfl
  obtain ⟨m, r, L, L', hL, hDL, hpb, hpDeq⟩ := id hpD
  choose hBp hLp using hpb
  obtain ⟨m', s, M, M', hM, hDM, hqb, hqDeq⟩ := id hqD'
  choose hBq hMq using hqb
  have hL'c : ∀ j, (L' j).IsCartier := fun j => by
    rw [← (hLp j).pullback_eq (hL j)]
    exact (hL j).isCartier_pullback p (hBp j)
  have hM'c : ∀ i, (M' i).IsCartier := fun i => by
    rw [← (hMq i).pullback_eq (hM i)]
    exact (hM i).isCartier_pullback q (hBq i)
  have hcart : ∀ j, (Fin.append M' L' j).IsCartier := fun j =>
    Fin.addCases (motive := fun j => (Fin.append M' L' j).IsCartier)
      (fun i => by simpa using hM'c i) (fun i => by simpa using hL'c i) j
  have heq : pD - qD' =
      ∑ j, Fin.append (-s) r j • Divisor.toRDivisor (Fin.append M' L' j) := by
    rw [hpDeq, hqDeq, Fin.sum_univ_add]
    simp [neg_smul, Finset.sum_neg_distrib]
    abel
  have heq' : -(pD - qD') =
      ∑ j, Fin.append s (-r) j • Divisor.toRDivisor (Fin.append M' L' j) := by
    rw [hpDeq, hqDeq, Fin.sum_univ_add]
    simp [neg_smul, Finset.sum_neg_distrib]
    abel
  have hCC : IsCartierCombination (pD - qD') :=
    ⟨m' + m, Fin.append (-s) r, Fin.append M' L', hcart,
      by simpa only [MMP.Flips.toRDivisor_eq_mapCoeffs] using heq⟩
  have hnefE : IsRelativelyNef k (p ≫ sX) p (-(pD - qD')) := by
    refine ⟨m' + m, Fin.append s (-r), Fin.append M' L', hcart, heq', ?_⟩
    intro C hC x hx
    obtain ⟨hLc, d, -, hd, hxs⟩ := hx
    have hdeg : ∀ j, (d j : ℤ) =
        (Fin.append M' L' j).degreeOn k (p ≫ sX) C.ι C.dim_le (hLc j) := fun j =>
      (isCartierIntersectionNumber_iff_eq_degreeOn C _ (hLc j) (d j)).1 (hd j)
    have hp0 : ∀ j : Fin m, d (Fin.natAdd m' j) = 0 := by
      intro j
      rw [hdeg]
      have hpb' : (L j).IsPullback p (hBp j) (Fin.append M' L' (Fin.natAdd m' j)) := by
        simpa using hLp j
      have hnc : ¬ IsProperCurve sX (p C.point) :=
        C.not_isProperCurve_of_forall_eq p (y := p C.point) fun z => hC _ (by
          rw [← C.range_ι]; exact ⟨z, rfl⟩)
      exact hpb'.degreeOn_eq_zero_of_not_isProperCurve rfl (hL j) _ C hnc
    have hxs' : x = ∑ i : Fin m', s i * (d (Fin.castAdd m i) : ℝ) := by
      rw [hxs, Fin.sum_univ_add]
      simp [hp0]
    rw [hxs']
    by_cases hc : IsProperCurve sY (q C.point)
    · obtain ⟨Γ, hΓ⟩ : ∃ Γ : ProperCurve sY, Γ.point = q C.point := ⟨⟨_, hc⟩, rfl⟩
      have hq1 : ∀ i : Fin m', d (Fin.castAdd m i) = (residueFieldDegree q C.point : ℤ) *
          (M i).degreeOn k sY Γ.ι Γ.dim_le (hM i) := by
        intro i
        rw [hdeg]
        have hpb' : (M i).IsPullback q (hBq i) (Fin.append M' L' (Fin.castAdd m i)) := by
          simpa using hMq i
        exact hpb'.degreeOn_eq_residueFieldDegree_mul hqY (hM i) _ C hΓ
      have hΓc : Γ.IsContractedBy πY := hC.of_comp_eq_comp hπpq hΓ
      have h1 : IsRIntersectionNumber k sY (Mori.RationalMap.transformDivisor φ D) s M Γ
          (∑ i, s i * ((M i).degreeOn k sY Γ.ι Γ.dim_le (hM i) : ℝ)) :=
        ⟨hM, fun i => (M i).degreeOn k sY Γ.ι Γ.dim_le (hM i), hDM,
          fun i => (isCartierIntersectionNumber_iff_eq_degreeOn Γ _ (hM i) _).2 rfl, rfl⟩
      obtain ⟨m'', r'', L'', hL'', hD'', hnn⟩ := hnef
      have h2 : IsRIntersectionNumber k sY (Mori.RationalMap.transformDivisor φ D) r'' L'' Γ
          (∑ j, r'' j * ((L'' j).degreeOn k sY Γ.ι Γ.dim_le (hL'' j) : ℝ)) :=
        ⟨hL'', fun j => (L'' j).degreeOn k sY Γ.ι Γ.dim_le (hL'' j), hD'',
          fun j => (isCartierIntersectionNumber_iff_eq_degreeOn Γ _ (hL'' j) _).2 rfl, rfl⟩
      have h3 := (IsRIntersectionNumber.eq_and_linear k sY Γ).1 _ s M r'' L'' _ _ h1 h2
      have h4 := hnn Γ hΓc _ h2
      rw [← h3] at h4
      have h5 : ∑ i : Fin m', s i * (d (Fin.castAdd m i) : ℝ) =
          (residueFieldDegree q C.point : ℝ) *
            ∑ i, s i * ((M i).degreeOn k sY Γ.ι Γ.dim_le (hM i) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hq1 i]
        push_cast
        ring
      rw [h5]
      exact mul_nonneg (Nat.cast_nonneg _) h4
    · have : ∀ i : Fin m', d (Fin.castAdd m i) = 0 := by
        intro i
        rw [hdeg]
        have hpb' : (M i).IsPullback q (hBq i) (Fin.append M' L' (Fin.castAdd m i)) := by
          simpa using hMq i
        exact hpb'.degreeOn_eq_zero_of_not_isProperCurve hqY (hM i) _ C hc
      simp [this]
  have hEeff := isEffective_of_isRelativelyNef_neg_of_isEffective_transformDivisor k sX
    (p ≫ sX) hX hW p rfl hpproj hpq.isBirationalMorphism_fst hCC hnefE
    (DivisorWithCoeffs.isEffective_iff_nonneg.2 hpush)
  have hE : 0 ≤ pD - qD' := DivisorWithCoeffs.isEffective_iff_nonneg.1 hEeff
  have hq0 : Mori.RationalMap.transformDivisor (X := W) q.toRationalMap (pD - qD') = 0 := by
    rw [map_sub, IsBirationalContractionOver.transformDivisor_of_isRCartierPullback hX hY hφ hpq
      hpD, MMP.Flips.transformDivisor_of_isRCartierPullback hY hW' hpq.isBirationalMorphism_snd
      hqD', sub_self]
  have hexc : ∀ G : Mori.PrimeDivisor W, (pD - qD').coeff G ≠ 0 →
      IsExceptionalPrimeDivisor sY q G := fun G hG =>
    MMP.BCHM.isExceptionalPrimeDivisor_of_transformDivisor_eq_zero hY hW'
      hpq.isBirationalMorphism_snd hE hq0 hG
  exact ⟨⟨hφ, W, p, q, hpq, inferInstance, inferInstance, pD, qD', hpD, hqD', hE, hexc⟩, hE,
    hexc⟩

end MMP.BCHM.RationalMap
