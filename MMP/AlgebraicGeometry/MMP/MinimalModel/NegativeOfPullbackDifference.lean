module
public import MMP.AlgebraicGeometry.MMP.Contraction.NegativeContraction
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.MMP.Fourfold.TerminalChain.ComparisonLemmas
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeBridge
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Divisor.Birational.EffectiveZeroPushforwardExceptional
public import MMP.AlgebraicGeometry.Divisor.Birational.StrictTransform
public import MMP.AlgebraicGeometry.Intersection.PullbackCurveDegree

/-!
# Negativity of a birational contraction from the push-forward of `p^* D - q^* D'`

Let `π : X ⟶ U` and `π_Y : Y ⟶ U` be projective morphisms of normal quasi-projective varieties,
`φ : X ⤏ Y` a birational contraction over `U`, `D` an `ℝ`-Cartier divisor on `X` such that
`D' = φ_* D` is `ℝ`-Cartier and nef over `U`, and `(W, p, q)` a common resolution of `φ`. Put
`E = p^* D - q^* D'`. If `p_* E ≥ 0` and the support of `p_* E` contains every `φ`-exceptional
prime divisor of `X`, then `(W, p, q)` with the pull-backs `p^* D`, `q^* D'` witnesses that `φ` is
`D`-negative.

## Main results

* `BCHM.RationalMap.IsBirationalContractionOver.isNegative_of_transformDivisor_nonneg`:
  `φ` is `D`-negative.

## Implementation notes

The `ℝ`-Cartier hypotheses on `D` and `D' = φ_* D` are carried by the pull-backs
`Flips.IsRCartierPullback p D (p^* D)` and `Flips.IsRCartierPullback q D' (q^* D')`, each of which
contains a presentation of the divisor as a real combination of Cartier divisors.

A prime divisor `P` of `X` lies in the support of the `ℝ`-divisor `p_* E` exactly when its
coefficient in `p_* E` is nonzero; the support condition is stated in this form, which is the form
in which `BCHM.RationalMap.IsNegative` records its last condition.

In [BCHM] the base `U` is a normal quasi-projective variety. Only its separatedness enters the
argument (through `p ≫ π = q ≫ π_Y`, which makes a curve contracted by `p` lie over a point of `U`
after mapping by `q`), so `U` is an arbitrary separated scheme here.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 3.6.3
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Aux

/-- Over a prime divisor `P` of `Z` not exceptional over `Y`, if `h_* B` is effective, then the
coefficient of `P` in `B` is nonnegative. -/
private theorem coeff_nonneg_of_not_isExceptionalPrimeDivisor_real {k : Type u} [Field k]
    {Y Z : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} (hY : IsNormalVariety k sY) (h : Z ⟶ Y)
    (hZ : IsNormalVariety k (h ≫ sY)) [IsProper h] (hhb : IsBirationalMorphism h)
    {B : RDivisor Z}
    (heff : 0 ≤ Mori.RationalMap.transformDivisor (X := Z) h.toRationalMap B)
    (P : MMP.Mori.PrimeDivisor Z) (hP : ¬ IsExceptionalPrimeDivisor sY h P) :
    0 ≤ B.coeff P := by
  have : IsIntegral Y := hY.1.toIsIntegral
  have : IsIntegral Z := hZ.1.toIsIntegral
  have : IsDominant h := hhb.isDominant
  have : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  have : IsNormal Y := hY.2
  have : IsNormal Z := hZ.2
  have hbij := hhb.functionFieldMap_bijective
  have hle : Order.coheight (h P.genericPoint) ≤ 1 := by
    by_contra hlt
    exact hP (MMP.Fourfold.TerminalChainComparison.Negativity.isExceptionalPrimeDivisor_of_two_le_coheight hY h hZ
      hhb P (Order.add_one_le_of_lt (not_le.mp hlt)))
  haveI : ValuationRing (Y.presheaf.stalk (h P.genericPoint)) := by
    rcases lt_or_eq_of_le hle with h0 | h1
    · have hmax : IsMax (h P.genericPoint) :=
        Order.coheight_eq_zero.mp (Order.lt_one_iff.mp h0)
      have hgy : h P.genericPoint = genericPoint Y :=
        Specializes.antisymm (hmax (genericPoint_specializes _))
          (genericPoint_specializes _) |>.eq
      rw [hgy]
      change ValuationRing Y.functionField
      infer_instance
    · set Q : MMP.Mori.PrimeDivisor Y := AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ h1
      have hQ : Q.genericPoint = h P.genericPoint :=
        AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ h1
      have := Q.isDiscreteValuationRing_localRing
      rw [← hQ]
      infer_instance
  haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing h hbij P.genericPoint
  have hco : Order.coheight (h P.genericPoint) = 1 := by
    have h1 := ringKrullDim_eq_of_ringEquiv
      (asIso (h.stalkMap P.genericPoint)).commRingCatIsoToRingEquiv
    rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight,
      P.coheight_genericPoint] at h1
    exact_mod_cast h1
  set Q : MMP.Mori.PrimeDivisor Y := AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hco
  have hQ : Q.genericPoint = h P.genericPoint :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hco
  obtain ⟨E, hE, hiso, hcoeff⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hY hZ hhb Q
  have hEP : E = P := AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    (MMP.Positivity.eq_of_isIso_stalkMap h hbij (x₁ := P.genericPoint) (x₂ := E.genericPoint)
      (hE.trans hQ)).symm
  have := DivisorWithCoeffs.isEffective_iff_nonneg.2 heff Q
  rwa [DivisorWithCoeffs.coeff_apply, hcoeff B, hEP] at this

/-- If `φ` is a birational contraction over `U` with common resolution `(W, p, q)`, `φ_* D` is nef
over `U` and `p_* (p^* D - q^* D') ≥ 0`, then `p^* D - q^* D' ≥ 0` and every prime divisor in its
support is exceptional over `Y`. -/
private theorem nonneg_and_exceptional_of_transformDivisor_nonneg
    {k : Type u} [Field k] {X Y U W : Scheme.{u}} [U.IsSeparated]
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsLocallyNoetherian W] [IsNormal W]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [QuasiCompact sY]
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {p : W ⟶ X} {q : W ⟶ Y}
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    (hφ : IsBirationalContractionOver π πY φ) (hpq : IsCommonResolution sX sY φ p q)
    {D : RDivisor X} {pD qD' : RDivisor W} (hpD : IsRCartierPullback p D pD)
    (hqD' : IsRCartierPullback q (Mori.RationalMap.transformDivisor φ D) qD')
    (hnef : IsRelativelyNef k sY πY (Mori.RationalMap.transformDivisor φ D))
    (hpush : 0 ≤ Mori.RationalMap.transformDivisor (X := W) p.toRationalMap (pD - qD')) :
    0 ≤ pD - qD' ∧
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
  have heq' : -(pD - qD') =
      ∑ j, Fin.append s (-r) j • Divisor.toRDivisor (Fin.append M' L' j) := by
    rw [hpDeq, hqDeq, Fin.sum_univ_add]
    simp [neg_smul, Finset.sum_neg_distrib]
    abel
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
  have hEeff := MMP.Fourfold.TerminalChainComparison.Negativity.isEffective_of_isRelativelyNef_neg k sX
    (p ≫ sX) hX hW p rfl hpq.isBirationalMorphism_fst hnefE
    (fun P hP => coeff_nonneg_of_not_isExceptionalPrimeDivisor_real hX p hW
      hpq.isBirationalMorphism_fst hpush P hP)
  have hE : 0 ≤ pD - qD' := DivisorWithCoeffs.isEffective_iff_nonneg.1 hEeff
  have hq0 : Mori.RationalMap.transformDivisor (X := W) q.toRationalMap (pD - qD') = 0 := by
    rw [map_sub, IsBirationalContractionOver.transformDivisor_of_isRCartierPullback hX hY hφ hpq
      hpD, MMP.Flips.transformDivisor_of_isRCartierPullback hY hW' hpq.isBirationalMorphism_snd
      hqD', sub_self]
  exact ⟨hE, fun G hG =>
    MMP.BCHM.isExceptionalPrimeDivisor_of_transformDivisor_eq_zero hY hW'
      hpq.isBirationalMorphism_snd hE hq0 hG⟩

end Aux

/-- **Negativity from the push-forward** (BCHM Lemma 3.6.3, negative case). Let `π : X ⟶ U` and
`π_Y : Y ⟶ U` be projective morphisms of normal quasi-projective varieties, `φ : X ⤏ Y` a
birational contraction over `U`, `D` an `ℝ`-Cartier divisor on `X` such that `D' = φ_* D` is
`ℝ`-Cartier and nef over `U`, and `(W, p, q)` a common resolution of `φ` with pull-backs `p^* D`,
`q^* D'`. If `p_* (p^* D - q^* D') ≥ 0` and every `φ`-exceptional prime divisor of `X` has nonzero
coefficient in `p_* (p^* D - q^* D')`, then `φ` is `D`-negative. -/
@[mmp "lem_bcv_enough_ii"]
public theorem IsBirationalContractionOver.isNegative_of_transformDivisor_nonneg
    {k : Type u} [Field k] {X Y U W : Scheme.{u}} [U.IsSeparated]
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsLocallyNoetherian W] [IsNormal W]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [QuasiCompact sY]
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {p : W ⟶ X} {q : W ⟶ Y}
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    (hXq : Mori.IsQuasiProjectiveVariety k sX) (hYq : Mori.IsQuasiProjectiveVariety k sY)
    (hφ : IsBirationalContractionOver π πY φ) (hpq : IsCommonResolution sX sY φ p q)
    {D : RDivisor X} {pD qD' : RDivisor W} (hpD : IsRCartierPullback p D pD)
    (hqD' : IsRCartierPullback q (Mori.RationalMap.transformDivisor φ D) qD')
    (hnef : IsRelativelyNef k sY πY (Mori.RationalMap.transformDivisor φ D))
    (hpush : 0 ≤ Mori.RationalMap.transformDivisor (X := W) p.toRationalMap (pD - qD'))
    (hsupp : ∀ P : Mori.PrimeDivisor X, Mori.RationalMap.IsExceptional φ P →
      (Mori.RationalMap.transformDivisor (X := W) p.toRationalMap (pD - qD')).coeff P ≠ 0) :
    IsNegative sX sY π πY φ D := by
  classical
  obtain ⟨hE, hexc⟩ := nonneg_and_exceptional_of_transformDivisor_nonneg hX hY hφ hpq hpD hqD'
    hnef hpush
  have hW : Mori.IsVariety k (p ≫ sX) := hpq.isNormalVariety.1
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  refine ⟨hφ, W, p, q, hpq, inferInstance, inferInstance, pD, qD', hpD, hqD', hE, hexc, ?_⟩
  intro G P hGP hPexc
  obtain ⟨G₀, -, hG₀⟩ := MMP.BCHM.existsUnique_transformPrimeDivisor_eq_some hX hW
    hpq.isBirationalMorphism_fst P
  have hunique : ∀ E' : Mori.PrimeDivisor W,
      Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap E' = some P → E' = G :=
    fun E' hE' => (hG₀ E' hE').trans (hG₀ G hGP).symm
  have hcoeff : (Mori.RationalMap.transformDivisor (X := W) p.toRationalMap (pD - qD')).coeff P
      = (pD - qD').coeff G :=
    MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hGP hunique (pD - qD')
  rw [← hcoeff]
  exact hsupp P hPexc

end MMP.BCHM.RationalMap
