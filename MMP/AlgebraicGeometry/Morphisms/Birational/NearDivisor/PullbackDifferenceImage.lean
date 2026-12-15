module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.MMP.Termination.InducedMap
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallBirationalMap
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveOfEffectivePushforward
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackStrictTransform
public import MMP.AlgebraicGeometry.Divisor.Restriction.StrictTransformPullback
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity
public import MMP.AlgebraicGeometry.Singularities.Adjunction.RestrictionEffective
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Divisor.Birational.IsoInCodimOnePushforward
public import MMP.AlgebraicGeometry.Intersection.PullbackCurveDegree
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Divisor.PrimeDivisorGenericPoint
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.Divisor.Negativity.NegativityLemma
import MMP.AlgebraicGeometry.SpreadingOut.GeometricGenericFibre

/-!
# Image of the difference of pullbacks under a small birational map

Let $U$ be a normal projective variety over a field $k$ of characteristic zero,
$\pi_k : Y_k \to U$ ($k = 1, 2$) projective morphisms from normal varieties and
$\chi : Y_1 \dashrightarrow Y_2$ a small birational map over $U$ with inverse $\psi$. Let $T_1$ be
a normal prime divisor of $Y_1$ whose transform $T_2 = \chi_* T_1$ is a normal prime divisor, such
that the induced map $\sigma = \chi_{T_1} : T_1 \dashrightarrow T_2$ is an isomorphism. Let
$(W, p, q)$ be a common resolution of $\chi$ with $W$ smooth, such that the strict transform
$R = p^{-1}_* T_1$ is smooth and equals $q^{-1}_* T_2$, and $q|_R = \sigma \circ p|_R$. Let $D_2$
be an $\mathbb{R}$-Cartier divisor on $Y_2$, nef over $U$, such that $D_1 = \psi_* D_2$ is
$\mathbb{R}$-Cartier, $\operatorname{coeff}_{T_i} D_i = 0$ and
$D_1|_{T_1} = \sigma^*(D_2|_{T_2})$. Then $p(\operatorname{Supp}(p^* D_1 - q^* D_2))$ is disjoint
from $T_1$.

## Main results

* `MMP.BCHM.RationalMap.IsSmallBirationalMapOver.disjoint_image_supp_of_isIso_inducedMap`:
  $p(\operatorname{Supp}(p^* D_1 - q^* D_2)) \cap T_1 = \emptyset$.

## Implementation notes

The prime divisors $T_i$ and $R$ are regarded as schemes through their reduced structures, and
$T_2 = \chi_* T_1$ means `MMP.Mori.RationalMap.transformPrimeDivisor χ T₁ = some T₂`. That the
induced map `MMP.BCHM.RationalMap.inducedMap` is an isomorphism means that it is represented by an
isomorphism $T_1 \cong T_2$, and the pull-back $\sigma^* G$ of an $\mathbb{R}$-divisor $G$ on $T_2$
along it is the transform $(\sigma^{-1})_* G$ by the inverse isomorphism. The strict transforms
$p^{-1}_* T_1$ and $q^{-1}_* T_2$ are `MMP.Mori.RationalMap.transformPrimeDivisor` of the inverses
of the birational morphisms $p$ and $q$.

Restrictions and pull-backs of $\mathbb{R}$-Cartier divisors are the relations
`MMP.Mori.RDivisor.IsRestriction` and `MMP.Flips.IsRCartierPullback`. A restriction of $D_i$ to
$T_i$ exists only for a presentation of $D_i$ by Cartier divisors with coefficient zero along
$T_i$, so the hypotheses that $D_1$ and $D_2$ are $\mathbb{R}$-Cartier with
$\operatorname{coeff}_{T_i} D_i = 0$ are contained in the existence of the restrictions. Nefness
over $U$ is `MMP.Flips.IsRelativelyNef`. The divisor $D_1 = \psi_* D_2$ is
`MMP.Mori.RationalMap.transformDivisor ψ D₂`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap.IsSmallBirationalMapOver

open MMP.Mori

section Aux

/-- If `(W, p, q)` is a common resolution of `χ` and `ψ` is an inverse of `χ`, then the inverse of
`q` followed by `p` is `ψ`. -/
private theorem exists_isInverse_compHom_symm {Y₁ Y₂ W : Scheme.{u}}
    [IsIntegral Y₁] [IsIntegral Y₂] [IsIntegral W] [IsSeparated (Y₁ ↘ ⊤_ Scheme)]
    {p : W ⟶ Y₁} {q : W ⟶ Y₂} (hpb : IsBirationalMorphism p) (hqb : IsBirationalMorphism q)
    {χ : Y₁.RationalMap Y₂} {ψ : Y₂.RationalMap Y₁} (hψ : Mori.RationalMap.IsInverse χ ψ)
    {h : Y₁.RationalMap W} (hinv : Mori.RationalMap.IsInverse p.toRationalMap h)
    (hcomp : h.compHom q = χ) :
    ∃ h' : Y₂.RationalMap W, Mori.RationalMap.IsInverse q.toRationalMap h' ∧
      h'.compHom p = ψ := by
  haveI : IsDominant p := hpb.isDominant
  haveI : IsDominant q := hqb.isDominant
  have hqbir : Mori.RationalMap.IsBirational q.toRationalMap := hqb
  refine ⟨hqbir.inverse, hqbir.isInverse_inverse, ?_⟩
  have hq' := hqbir.isInverse_inverse
  have hp := hpb.functionFieldMap_bijective
  have hq := hqb.functionFieldMap_bijective
  let ep := RingEquiv.ofBijective (functionFieldMap p) hp
  let θ : Y₂.functionField →+* Y₁.functionField := ep.symm.toRingHom.comp (functionFieldMap q)
  have hθ' : (functionFieldMap p).comp θ = functionFieldMap q :=
    RingHom.ext fun s => ep.apply_symm_apply _
  have hθb : Function.Bijective θ := ep.symm.bijective.comp hq
  haveI : IsIso (CommRingCat.ofHom (functionFieldMap p)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hp
  haveI : IsIso (CommRingCat.ofHom θ) := (ConcreteCategory.isIso_iff_bijective _).mpr hθb
  have key := Helpers_lem_voc_sections_non_positive.specMap_functionFieldMap_fromFunctionField_of_isInverse'
    χ p q h hinv hcomp
  have ht : Spec.map (CommRingCat.ofHom θ) ≫ Y₂.fromSpecStalk (genericPoint Y₂) =
      χ.fromFunctionField := by
    rw [← cancel_epi (Spec.map (CommRingCat.ofHom (functionFieldMap p))), key, ← Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, hθ']
    exact functionFieldMap_fromSpecStalk q
  have h1 := Helpers_lem_voc_sections_non_positive.specMap_comp_fromFunctionField_of_isInverse'
    hψ θ ht
  have h2 := Helpers_lem_voc_sections_non_positive.specMap_comp_fromFunctionField_of_isInverse'
    hq' (functionFieldMap q)
    ((functionFieldMap_fromSpecStalk q).trans
      (Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom' q).symm)
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  rw [MMP.Flips.RationalMap.fromFunctionField_compHom]
  rw [← cancel_epi (Spec.map (CommRingCat.ofHom θ)), h1]
  have hs : Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫ Spec.map (CommRingCat.ofHom θ) =
      Spec.map (CommRingCat.ofHom (functionFieldMap q)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hθ']
  have e1 : Spec.map (CommRingCat.ofHom (functionFieldMap q)) ≫
      (hqbir.inverse).fromFunctionField ≫ p =
      Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫ Y₁.fromSpecStalk (genericPoint Y₁) := by
    rw [← Category.assoc, h2]
    exact (functionFieldMap_fromSpecStalk p).symm
  rw [← hs, Category.assoc] at e1
  exact (cancel_epi (Spec.map (CommRingCat.ofHom (functionFieldMap p)))).1 e1

/-- A common resolution `(W, p, q)` of `χ` gives a common resolution `(W, q, p)` of any inverse
`ψ` of `χ`. -/
private theorem isCommonResolution_symm {k : Type u} [Field k] {Y₁ Y₂ W : Scheme.{u}}
    [IsIntegral Y₁] [IsIntegral Y₂] [IsIntegral W]
    {s₁ : Y₁ ⟶ Spec (.of k)} {s₂ : Y₂ ⟶ Spec (.of k)} [IsSeparated (Y₁ ↘ ⊤_ Scheme)]
    {χ : Y₁.RationalMap Y₂} {ψ : Y₂.RationalMap Y₁} {p : W ⟶ Y₁} {q : W ⟶ Y₂}
    (hpq : IsCommonResolution s₁ s₂ χ p q) (hψ : Mori.RationalMap.IsInverse χ ψ) :
    IsCommonResolution s₂ s₁ ψ q p := by
  refine ⟨by rw [hpq.comp_eq_comp]; exact hpq.isNormalVariety, hpq.isGrothendieckProjective_snd,
    hpq.isBirationalMorphism_snd, hpq.isGrothendieckProjective_fst, hpq.isBirationalMorphism_fst,
    hpq.comp_eq_comp.symm, ?_⟩
  obtain ⟨h, hinv, hcomp⟩ := hpq.exists_isInverse_compHom
  exact exists_isInverse_compHom_symm hpq.isBirationalMorphism_fst hpq.isBirationalMorphism_snd
    hψ hinv hcomp

open MMP.Flips in
/-- If `D'` is nef over `U` on `Y`, `p ≫ π = q ≫ π_Y` and `q` is proper, then `-(p^*D - q^*D')`
is `p`-nef and the difference is `ℝ`-Cartier. -/
private theorem isRelativelyNef_neg_sub_of_isRCartierPullback {k : Type u} [Field k]
    {X Y U W : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y]
    [IsNormal Y] [IsLocallyNoetherian W] [IsNormal W] [IsIntegral W]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [QuasiCompact sY] [IsSeparated sX]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sY] [LocallyOfFiniteType sY]
    {π : X ⟶ U} {πY : Y ⟶ U} {p : W ⟶ X} {q : W ⟶ Y} [QuasiCompact (p ≫ sX)] [IsProper q]
    (hqY : q ≫ sY = p ≫ sX) (hπpq : p ≫ π = q ≫ πY)
    {D : RDivisor X} {D' : RDivisor Y} {pD qD' : RDivisor W}
    (hpD : IsRCartierPullback p D pD) (hqD' : IsRCartierPullback q D' qD')
    (hnef : IsRelativelyNef k sY πY D') :
    IsCartierCombination (pD - qD') ∧ IsRelativelyNef k (p ≫ sX) p (-(pD - qD')) := by
  classical
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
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
  refine ⟨⟨m' + m, Fin.append (-s) r, Fin.append M' L', hcart,
      by simpa only [MMP.Flips.toRDivisor_eq_mapCoeffs] using heq⟩, ?_⟩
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
    have h1 : IsRIntersectionNumber k sY D' s M Γ
        (∑ i, s i * ((M i).degreeOn k sY Γ.ι Γ.dim_le (hM i) : ℝ)) :=
      ⟨hM, fun i => (M i).degreeOn k sY Γ.ι Γ.dim_le (hM i), hDM,
        fun i => (isCartierIntersectionNumber_iff_eq_degreeOn Γ _ (hM i) _).2 rfl, rfl⟩
    obtain ⟨m'', r'', L'', hL'', hD'', hnn⟩ := hnef
    have h2 : IsRIntersectionNumber k sY D' r'' L'' Γ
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

private theorem toRationalMap_ofIso_aux {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.PartialIso.ofIso (asIso f)).toRationalMap = f.toRationalMap := by
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨⊤, dense_univ, le_rfl, le_rfl, ?_⟩
  simp only [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap_hom,
    Scheme.Hom.toPartialMap_hom, Scheme.PartialIso.ofIso, Iso.trans_hom, asIso_hom,
    Iso.symm_hom, Category.assoc, Scheme.toIso_inv_ι, Category.comp_id]
  rfl

private theorem symm_ofIso_aux {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.PartialIso.ofIso (asIso f)).symm = Scheme.PartialIso.ofIso (asIso (inv f)) := by
  refine Scheme.PartialIso.ext _ _ rfl rfl ?_
  ext1
  simp [Scheme.PartialIso.ofIso, Scheme.PartialIso.symm]

private theorem isInverse_of_isIso_aux {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    Mori.RationalMap.IsInverse f.toRationalMap (inv f).toRationalMap := by
  refine ⟨Scheme.PartialIso.ofIso (asIso f), toRationalMap_ofIso_aux f, ?_⟩
  rw [symm_ofIso_aux]
  exact toRationalMap_ofIso_aux (inv f)

/-- Push-forward along the inverse of an isomorphism is the inverse of push-forward along the
isomorphism, on divisors. -/
private theorem transformDivisor_inv_transformDivisor_hom {A B : Scheme.{u}} [IsReduced A]
    [IsReduced B] [A.IsSeparated] [B.IsSeparated] (e : A ≅ B) {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R A) :
    Mori.RationalMap.transformDivisor e.inv.toRationalMap
      (Mori.RationalMap.transformDivisor e.hom.toRationalMap D) = D := by
  have hinv : Mori.RationalMap.IsInverse e.hom.toRationalMap e.inv.toRationalMap := by
    simpa using isInverse_of_isIso_aux e.hom
  have hO : 2 ≤ closedsCodimension (⊤ : A.Opens).compl := by
    rw [le_closedsCodimension_iff]
    intro W hW
    exfalso
    obtain ⟨x, hx⟩ := W.isIrreducible.nonempty
    exact hW hx trivial
  refine Mori.RationalMap.IsInverse.transformDivisor_transformDivisor_of_restrict_eq_iso hinv
    (O := ⊤) (O' := ⊤) hO ((Scheme.topIso A) ≪≫ e ≪≫ (Scheme.topIso B).symm) ?_ D
  refine ⟨(Scheme.PartialIso.ofIso (asIso e.hom)).toPartialMap, toRationalMap_ofIso_aux e.hom,
    le_rfl, ?_⟩
  simp [Scheme.PartialIso.ofIso]
  erw [← Category.assoc, Scheme.homOfLE_ι]

/-- For an isomorphism `e : A ≅ B` of normal varieties and an `ℝ`-Cartier divisor `G` on `B`, the
pull-back of `G` along `e` is the push-forward of `G` along `e⁻¹`. -/
private theorem isRCartierPullback_hom_transformDivisor_inv {k : Type u} [Field k]
    {A B : Scheme.{u}} [IsIntegral A] [IsLocallyNoetherian A] [IsNormal A]
    [IsIntegral B] [IsLocallyNoetherian B] [IsNormal B] [CompactSpace A]
    {sB : B ⟶ Spec (.of k)} (hB : IsNormalVariety k sB) (e : A ≅ B) {G : RDivisor B}
    (hG : MMP.Flips.IsCartierCombination G) :
    MMP.Flips.IsRCartierPullback e.hom G
      (Mori.RationalMap.transformDivisor e.inv.toRationalMap G) := by
  haveI : IsSeparated sB := hB.1.toIsSeparated
  haveI : LocallyOfFiniteType sB := hB.1.toLocallyOfFiniteType
  haveI : QuasiCompact sB := hB.1.toQuasiCompact
  haveI : B.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sB]; infer_instance⟩
  haveI : IsReduced A := inferInstance
  haveI : IsReduced B := inferInstance
  haveI : A.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from e.hom]
    infer_instance⟩
  have hA : IsNormalVariety k (e.hom ≫ sB) :=
    ⟨(isVariety_iff k (e.hom ≫ sB)).mpr ⟨inferInstance, inferInstance, inferInstance,
      inferInstance⟩, inferInstance⟩
  obtain ⟨G', hG', -⟩ := MMP.Flips.existsUnique_isRCartierPullback e.hom hG
  have h1 := MMP.Flips.transformDivisor_of_isRCartierPullback hB hA
    (isBirationalMorphism_of_isIso e.hom) hG'
  have h2 : Mori.RationalMap.transformDivisor e.inv.toRationalMap G = G' := by
    rw [← h1]
    exact transformDivisor_inv_transformDivisor_hom e G'
  rw [h2]
  exact hG'

/-- The coefficient of a divisor with a restriction along the divisor `P` vanishes. -/
private theorem coeff_eq_zero_of_isRestriction_aux {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : Mori.PrimeDivisor X}
    {D : RDivisor X} {G : RDivisor S} (h : D.IsRestriction j P G) : D.coeff P = 0 := by
  obtain ⟨m, r, L, L', -, hLP, hD, -, -⟩ := h
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, hLP i]
  simp

end Aux

/-- **The comparison divisor on a resolution misses the divisor.** Let `π_k : Y_k ⟶ U` be
projective morphisms from normal varieties to a normal projective variety over a field `k` of
characteristic zero, `χ : Y₁ ⤏ Y₂` a small birational map over `U` with inverse `ψ`, and `T₁` a
normal prime divisor of `Y₁` with normal transform `T₂ = χ_* T₁`, such that the induced map
`σ : T₁ ⤏ T₂` is an isomorphism `e`. Let `(W, p, q)` be a common resolution of `χ` with `W` smooth,
`R = p⁻¹_* T₁ = q⁻¹_* T₂` smooth, and restrictions `f = p|_R`, `g = q|_R` with `g = σ ∘ f`. Let
`D₂` be nef over `U`, with restrictions `G₁ = (ψ_* D₂)|_{T₁}` and `G₂ = D₂|_{T₂}` such that
`σ^* G₂ = G₁`. Then `p(Supp(p^*(ψ_* D₂) - q^* D₂))` is disjoint from `T₁`. -/
@[mmp "lem_bsl_morphism_near_divisor_disjoint"]
public theorem disjoint_image_supp_of_isIso_inducedMap
    {k : Type u} [Field k] [CharZero k] {U Y₁ Y₂ W : Scheme.{u}}
    {sU : U ⟶ Spec (.of k)} {s₁ : Y₁ ⟶ Spec (.of k)} {s₂ : Y₂ ⟶ Spec (.of k)}
    [IsIntegral Y₁] [IsLocallyNoetherian Y₁] [IsNormal Y₁] [CompactSpace Y₁]
    [LocallyOfFiniteType s₁]
    [IsIntegral Y₂] [IsLocallyNoetherian Y₂] [IsNormal Y₂] [CompactSpace Y₂]
    [LocallyOfFiniteType s₂] [Y₂.IsSeparated]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    (hUn : IsNormalVariety k sU) (hUp : Mori.IsProjectiveVariety k sU)
    (hY₁ : IsNormalVariety k s₁) (hY₂ : IsNormalVariety k s₂)
    {π₁ : Y₁ ⟶ U} {π₂ : Y₂ ⟶ U} (hπ₁ : IsGrothendieckProjective π₁)
    (hπ₂ : IsGrothendieckProjective π₂) (hs₁ : π₁ ≫ sU = s₁) (hs₂ : π₂ ≫ sU = s₂)
    {χ : Y₁.RationalMap Y₂} (hχ : IsSmallBirationalMapOver π₁ π₂ χ)
    {ψ : Y₂.RationalMap Y₁} (hψ : Mori.RationalMap.IsInverse χ ψ)
    {T₁ : Mori.PrimeDivisor Y₁} {T₂ : Mori.PrimeDivisor Y₂}
    (hT : Mori.RationalMap.transformPrimeDivisor χ T₁ = some T₂)
    [IsNormal T₁.idealSheaf.subscheme] [IsNormal T₂.idealSheaf.subscheme]
    (e : T₁.idealSheaf.subscheme ≅ T₂.idealSheaf.subscheme)
    (he : e.hom.toRationalMap = inducedMap χ hT)
    {p : W ⟶ Y₁} {q : W ⟶ Y₂} (hpq : IsCommonResolution s₁ s₂ χ p q)
    (hW : Smooth (p ≫ s₁)) {R : Mori.PrimeDivisor W}
    (hR₁ : Mori.RationalMap.transformPrimeDivisor
      (Mori.RationalMap.IsBirational.inverse hpq.isBirationalMorphism_fst) T₁ = some R)
    (hR₂ : Mori.RationalMap.transformPrimeDivisor
      (Mori.RationalMap.IsBirational.inverse hpq.isBirationalMorphism_snd) T₂ = some R)
    (hRs : Smooth (R.idealSheaf.subschemeι ≫ p ≫ s₁))
    {f : R.idealSheaf.subscheme ⟶ T₁.idealSheaf.subscheme}
    {g : R.idealSheaf.subscheme ⟶ T₂.idealSheaf.subscheme}
    (hf : f ≫ T₁.idealSheaf.subschemeι = R.idealSheaf.subschemeι ≫ p)
    (hg : g ≫ T₂.idealSheaf.subschemeι = R.idealSheaf.subschemeι ≫ q)
    (hfg : (f ≫ e.hom).toRationalMap = g.toRationalMap)
    {D₂ : RDivisor Y₂} (hnef : Flips.IsRelativelyNef k s₂ π₂ D₂)
    {G₁ : RDivisor T₁.idealSheaf.subscheme} {G₂ : RDivisor T₂.idealSheaf.subscheme}
    (hG₁ : haveI : IsLocallyNoetherian T₁.idealSheaf.subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian (T₁.idealSheaf.subschemeι ≫ s₁)
      RDivisor.IsRestriction T₁.idealSheaf.subschemeι T₁
        (Mori.RationalMap.transformDivisor ψ D₂) G₁)
    (hG₂ : haveI : IsLocallyNoetherian T₂.idealSheaf.subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian (T₂.idealSheaf.subschemeι ≫ s₂)
      RDivisor.IsRestriction T₂.idealSheaf.subschemeι T₂ D₂ G₂)
    (hG : Mori.RationalMap.transformDivisor e.inv.toRationalMap G₂ = G₁)
    {pD₁ qD₂ : RDivisor W}
    (hpD₁ : Flips.IsRCartierPullback p (Mori.RationalMap.transformDivisor ψ D₂) pD₁)
    (hqD₂ : Flips.IsRCartierPullback q D₂ qD₂) :
    Disjoint (p.base '' ((pD₁ - qD₂).supp : Set W)) (T₁.support : Set Y₁) := by
  classical
  haveI : IsSeparated s₁ := hY₁.1.toIsSeparated
  haveI : QuasiCompact s₁ := hY₁.1.toQuasiCompact
  haveI : IsSeparated s₂ := hY₂.1.toIsSeparated
  haveI : LocallyOfFiniteType s₂ := hY₂.1.toLocallyOfFiniteType
  haveI : QuasiCompact s₂ := hY₂.1.toQuasiCompact
  haveI : IsSeparated sU := hUn.1.toIsSeparated
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  haveI : Y₁.IsSeparated := ⟨by rw [← Limits.terminal.comp_from s₁]; infer_instance⟩
  have hsepY₁ : IsSeparated (Y₁ ↘ ⊤_ Scheme) := inferInstance
  have hWn : IsNormalVariety k (p ≫ s₁) := hpq.isNormalVariety
  haveI : QuasiCompact (p ≫ s₁) := hWn.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ s₁)
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hq₂ : q ≫ s₂ = p ≫ s₁ := hpq.comp_eq_comp
  have hWn' : IsNormalVariety k (q ≫ s₂) := by rwa [hq₂]
  have hχc := hχ.isBirationalContractionOver
  have hπpq : p ≫ π₁ = q ≫ π₂ := hpq.comp_eq_comp_of_isOver hχc.isOver
  have hψc : BCHM.RationalMap.IsBirationalContractionOver π₂ π₁ ψ := by
    obtain ⟨ψ₀, hψ₀, hψc₀⟩ := hχ.exists_isInverse
    have := (MMP.Positivity.IsBirational.existsUnique_isInverse hχc.isBirational).unique hψ₀ hψ
    subst this
    exact hψc₀
  have hres' : IsCommonResolution s₂ s₁ ψ q p := isCommonResolution_symm hpq hψ
  have hpush1 : Mori.RationalMap.transformDivisor (X := W) p.toRationalMap pD₁ =
      Mori.RationalMap.transformDivisor ψ D₂ :=
    MMP.Flips.transformDivisor_of_isRCartierPullback hY₁ hWn hpq.isBirationalMorphism_fst hpD₁
  have hpush2 : Mori.RationalMap.transformDivisor (X := W) p.toRationalMap qD₂ =
      Mori.RationalMap.transformDivisor ψ D₂ :=
    BCHM.RationalMap.IsBirationalContractionOver.transformDivisor_of_isRCartierPullback hY₂ hY₁
      hψc hres' hqD₂
  have hpush3 : Mori.RationalMap.transformDivisor (X := W) q.toRationalMap qD₂ = D₂ :=
    MMP.Flips.transformDivisor_of_isRCartierPullback hY₂ hWn' hpq.isBirationalMorphism_snd hqD₂
  have hχD : Mori.RationalMap.transformDivisor χ (Mori.RationalMap.transformDivisor ψ D₂) = D₂ := by
    have := hpq.transformDivisor_snd_eq hY₁ hY₂ hχc qD₂
    rw [hpush3, hpush2] at this
    exact this.symm
  have hYp₁ : Mori.IsProjectiveVariety k s₁ :=
    IsProjectiveVariety.of_isProjective hUp hπ₁ hs₁
  have hYp₂ : Mori.IsProjectiveVariety k s₂ :=
    IsProjectiveVariety.of_isProjective hUp hπ₂ hs₂
  have hq₁ : Mori.IsQuasiProjectiveVariety k s₁ :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k s₁
  have hq₂' : Mori.IsQuasiProjectiveVariety k s₂ :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k s₂
  have hnef' : Flips.IsRelativelyNef k s₂ π₂
      (Mori.RationalMap.transformDivisor χ (Mori.RationalMap.transformDivisor ψ D₂)) := by
    rwa [hχD]
  have hqD₂' : Flips.IsRCartierPullback q
      (Mori.RationalMap.transformDivisor χ (Mori.RationalMap.transformDivisor ψ D₂)) qD₂ := by
    rwa [hχD]
  have hpush0 : 0 ≤ Mori.RationalMap.transformDivisor (X := W) p.toRationalMap (pD₁ - qD₂) := by
    rw [map_sub, hpush1, hpush2, sub_self]
  obtain ⟨-, hE, -⟩ := BCHM.RationalMap.IsBirationalContractionOver.isNonPositive_of_transformDivisor_nonneg
    hY₁ hq₁ hY₂ hq₂' hχc hpq hpD₁ hqD₂' hnef' hpush0
  obtain ⟨hEc, hEnef⟩ := isRelativelyNef_neg_sub_of_isRCartierPullback hq₂ hπpq hpD₁ hqD₂ hnef
  have hfib := fun x => MMP.Flips.preimage_singleton_subset_supp_or_disjoint_of_isRelativelyNef_neg
    k s₁ (p ≫ s₁) hY₁ hWn p rfl hpq.isBirationalMorphism_fst hEc
    (DivisorWithCoeffs.isEffective_iff_nonneg.2 hE) hEnef x
  haveI : IsIntegral T₁.idealSheaf.subscheme := T₁.integral
  haveI : IsIntegral T₂.idealSheaf.subscheme := T₂.integral
  haveI : IsIntegral R.idealSheaf.subscheme := R.integral
  haveI : LocallyOfFiniteType (p ≫ s₁) := hWn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian T₁.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (T₁.idealSheaf.subschemeι ≫ s₁)
  haveI : IsLocallyNoetherian T₂.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (T₂.idealSheaf.subschemeι ≫ s₂)
  haveI : IsLocallyNoetherian R.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (R.idealSheaf.subschemeι ≫ p ≫ s₁)
  haveI : CompactSpace T₁.idealSheaf.subscheme :=
    T₁.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI : CompactSpace T₂.idealSheaf.subscheme :=
    T₂.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI : CompactSpace R.idealSheaf.subscheme :=
    R.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI : IsNormal R.idealSheaf.subscheme :=
    haveI := hRs
    isNormal_of_smooth_over_field (R.idealSheaf.subschemeι ≫ p ≫ s₁)
  have hjT₁ : Set.range T₁.idealSheaf.subschemeι.base = (T₁.support : Set Y₁) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hjT₂ : Set.range T₂.idealSheaf.subschemeι.base = (T₂.support : Set Y₂) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hjR : Set.range R.idealSheaf.subschemeι.base = (R.support : Set W) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hD₁T : (Mori.RationalMap.transformDivisor ψ D₂).coeff T₁ = 0 :=
    coeff_eq_zero_of_isRestriction_aux hG₁
  have hD₂T : D₂.coeff T₂ = 0 := coeff_eq_zero_of_isRestriction_aux hG₂
  have hpR : pD₁.coeff R = 0 := by
    rw [MMP.Flips.IsRCartierPullback.coeff_of_transformPrimeDivisor_inverse_eq_some hY₁ hWn
      hpq.isBirationalMorphism_fst hpD₁ hR₁]
    exact hD₁T
  have hqR : qD₂.coeff R = 0 := by
    rw [MMP.Flips.IsRCartierPullback.coeff_of_transformPrimeDivisor_inverse_eq_some hY₂ hWn'
      hpq.isBirationalMorphism_snd hqD₂ hR₂]
    exact hD₂T
  have hpDc : MMP.Flips.IsCartierCombination pD₁ := by
    obtain ⟨m, r, L, L', hL, -, hpb, rfl⟩ := hpD₁
    exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hL j), rfl⟩
  have hqDc : MMP.Flips.IsCartierCombination qD₂ := by
    obtain ⟨m, r, L, L', hL, -, hpb, rfl⟩ := hqD₂
    exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hL j), rfl⟩
  have hG₂c : MMP.Flips.IsCartierCombination G₂ := by
    obtain ⟨m, r, L, L', hL, -, -, hpb, rfl⟩ := hG₂
    exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hL j), rfl⟩
  obtain ⟨Θp, hΘp, -⟩ := RDivisor.existsUnique_isRestriction R.idealSheaf.subschemeι R hjR pD₁
    hpDc hpR
  obtain ⟨Θq, hΘq, -⟩ := RDivisor.existsUnique_isRestriction R.idealSheaf.subschemeι R hjR qD₂
    hqDc hqR
  have hfp : MMP.Flips.IsRCartierPullback f G₁ Θp :=
    MMP.Flips.IsRCartierPullback.isRCartierPullback_of_isRestriction hY₁ hWn
      hpq.isBirationalMorphism_fst hR₁ hjT₁ hjR hf.symm hpD₁ hG₁ hΘp
  have hgq : MMP.Flips.IsRCartierPullback g G₂ Θq :=
    MMP.Flips.IsRCartierPullback.isRCartierPullback_of_isRestriction hY₂ hWn'
      hpq.isBirationalMorphism_snd hR₂ hjT₂ hjR hg.symm hqD₂ hG₂ hΘq
  have hηR : R.idealSheaf.subschemeι (genericPoint R.idealSheaf.subscheme) = R.genericPoint :=
    PrimeDivisor.map_eq_genericPoint_of_range_eq hjR (genericPoint_spec _)
  have hηT₁ : T₁.idealSheaf.subschemeι (genericPoint T₁.idealSheaf.subscheme) =
      T₁.genericPoint := PrimeDivisor.map_eq_genericPoint_of_range_eq hjT₁ (genericPoint_spec _)
  obtain ⟨heq, -⟩ :=
    MMP.Flips.map_genericPoint_eq_and_isIso_stalkMap_of_birationalInverseTransform_single_eq_single
      hY₁ p hWn hpq.isBirationalMorphism_fst
      (DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some hR₁ 1)
  haveI : IsDominant f := by
    refine isDominant_of_map_genericPoint_eq f ?_
    apply T₁.idealSheaf.subschemeι.isClosedEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hf, Scheme.Hom.comp_apply, hηR, heq, hηT₁]
  haveI : IsProper (f ≫ T₁.idealSheaf.subschemeι) := by rw [hf]; infer_instance
  haveI : IsProper f := IsProper.of_comp f T₁.idealSheaf.subschemeι
  have hsurj : Function.Surjective f.base := by
    have hc : IsClosed (Set.range f.base) := f.isClosedMap.isClosed_range
    have hd : Dense (Set.range f.base) := f.denseRange
    have h1 : Set.range f.base = Set.univ := by rw [← hc.closure_eq, hd.closure_eq]
    intro t
    have : t ∈ Set.range f.base := by rw [h1]; trivial
    exact this
  haveI : IsDominant e.hom := inferInstance
  have hT₂n : IsNormalVariety k (T₂.idealSheaf.subschemeι ≫ s₂) :=
    ⟨(isVariety_iff k (T₂.idealSheaf.subschemeι ≫ s₂)).mpr
      ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, inferInstance⟩
  have hiso := isRCartierPullback_hom_transformDivisor_inv hT₂n e hG₂c
  rw [hG] at hiso
  have hfe : MMP.Flips.IsRCartierPullback (f ≫ e.hom) G₂ Θp :=
    (MMP.Flips.IsRCartierPullback.comp_iff hiso).2 hfp
  haveI : T₂.idealSheaf.subscheme.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from T₂.idealSheaf.subschemeι]; infer_instance⟩
  have hgf : g = f ≫ e.hom := by
    have h1 := congrArg Scheme.RationalMap.fromFunctionField hfg
    rw [Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom',
      Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom'] at h1
    haveI := Helpers_lem_voc_sections_non_positive.isDominant_fromSpecStalk_genericPoint'
      R.idealSheaf.subscheme
    exact (ext_of_isDominant (R.idealSheaf.subscheme.fromSpecStalk
      (genericPoint R.idealSheaf.subscheme)) h1).symm
  rw [hgf] at hgq
  have hΘ : Θp = Θq := MMP.Flips.IsRCartierPullback.eq (f ≫ e.hom) hfe hgq
  have hER : (pD₁ - qD₂).coeff R = 0 := by
    rw [DivisorWithCoeffs.coeff_sub, hpR, hqR]; simp
  have hEres : (pD₁ - qD₂).IsRestriction R.idealSheaf.subschemeι R 0 := by
    have := RDivisor.IsRestriction.smul_add_smul hΘp hΘq 1 (-1)
    have e1 : (1 : ℝ) • pD₁ + (-1 : ℝ) • qD₂ = pD₁ - qD₂ := by module
    have e2 : (1 : ℝ) • Θp + (-1 : ℝ) • Θq = 0 := by rw [hΘ]; module
    rwa [e1, e2] at this
  have hsmW : IsSmoothScheme (p ≫ s₁) := (isSmoothScheme_iff _).mpr hW
  have hcartW : ∀ Q ∈ (pD₁ - qD₂).support, ∃ m : ℕ, 0 < m ∧
      Divisor.IsCartier ((m : ℤ) • (Finsupp.single Q 1 : Divisor W)) := fun Q _ =>
    ⟨1, one_pos, by simpa using MMP.Fourfold.isCartier_of_isSmoothScheme hsmW (Finsupp.single Q 1)⟩
  obtain ⟨-, hres⟩ := RDivisor.isCartierCombination_and_isRestriction_nonneg
    R.idealSheaf.subschemeι R hjR (pD₁ - qD₂) hE hER hcartW
  have hnm := (hres 0 hEres).2
  have hdisj : ∀ w ∈ ((pD₁ - qD₂).supp : Set W), w ∉ (R.support : Set W) := by
    intro w hw hwR
    obtain ⟨Q, hQ, hwQ⟩ := DivisorWithCoeffs.mem_supp_iff.mp hw
    have hpos : 0 < (pD₁ - qD₂).coeff Q :=
      lt_of_le_of_ne (by simpa [DivisorWithCoeffs.coeff_apply] using Finsupp.le_def.mp hE Q)
        (Ne.symm hQ)
    exact hnm ⟨Q, hpos, ⟨w, hwQ, hwR⟩⟩ rfl
  rw [Set.disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ hx
  rw [← hjT₁] at hx
  obtain ⟨t, ht⟩ := hx
  obtain ⟨y, rfl⟩ := hsurj t
  have hy : p (R.idealSheaf.subschemeι y) = p w := by
    rw [← Scheme.Hom.comp_apply, ← hf, Scheme.Hom.comp_apply]
    exact ht
  rcases hfib (p w) with hsub | hdis
  · have hmem : R.idealSheaf.subschemeι y ∈ ((pD₁ - qD₂).supp : Set W) := hsub hy
    exact hdisj _ hmem (by rw [← hjR]; exact ⟨y, rfl⟩)
  · exact Set.disjoint_left.1 hdis (show w ∈ p.base ⁻¹' {p w} from rfl) hw

end MMP.BCHM.RationalMap.IsSmallBirationalMapOver
