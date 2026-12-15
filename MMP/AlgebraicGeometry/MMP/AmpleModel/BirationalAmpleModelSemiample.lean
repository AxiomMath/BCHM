module
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.AmpleModel
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.MinimalModel.SemiampleModel
public import MMP.AlgebraicGeometry.MMP.Contraction.NonPositiveContraction
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.MMP.AmpleModel.AmpleModelFixedPartExceptional
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution
public import MMP.AlgebraicGeometry.Singularities.LogResolution.AntiAmpleCommonResolution
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Morphisms.Birational.ExceptionalDivisorCurves
public import MMP.AlgebraicGeometry.Morphisms.Birational.MorphismInCodimOne
public import MMP.AlgebraicGeometry.Divisor.Birational.StrictTransform
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Divisor.Birational.ExceptionalNumericallyTrivial
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Singularities.ExceptionalPullback
public import MMP.AlgebraicGeometry.Intersection.PullbackCurveDegree
public import MMP.AlgebraicGeometry.MMP.Compactification.KltCompactificationExistsAux
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.AlgebraicGeometry.MMP.Fourfold.TerminalChain.ComparisonLemmas
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.Basic
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleContractedCurve
import MMP.AlgebraicGeometry.MMP.MinimalModel.LcModelNoExtractedDivisor

/-!
# A birational ample model is a semiample model

Let `π : X ⟶ U` be a morphism of projective varieties over `ℂ`, with `X` normal, and let `D` be an
`ℝ`-Cartier divisor on `X`. If `f : X ⤏ Y` is a birational map over `U` and `(f, H)` is an ample
model of `D` over `U`, then `f` is a semiample model of `D` over `U`: it is a `D`-non-positive
birational contraction over `U` and `f_* D` is semiample over `U`. Indeed, on a common resolution
`(W, p, q)` the fixed part `E` of `p^* D ∼_{ℝ,U} q^* H + E` is exceptional over `Y`; a divisor of
`Y` whose strict transform is exceptional over `X` would be covered by curves contracted by `p`
but not by `q`, on which `E` would be negative, so `f⁻¹` contracts no divisor; and
`f_* D ∼_{ℝ,U} H` with `p^* D - q^* f_* D = E`.

## Main results

* `RationalMap.IsAmpleModel.isSemiampleModel`: a birational ample model of `D` over `U` is a
  semiample model of `D` over `U`.

## Implementation notes

All schemes are varieties over `ℂ` through their structure morphisms `s_X`, `s_Y`, `s_U` to
`Spec ℂ`, and `π`, `π_Y` are morphisms over `ℂ`: `π ≫ s_U = s_X` and `π_Y ≫ s_U = s_Y`. The
normality of `Y`, the projectivity of `π_Y`, that `f` is a map over `U` and that `H` is
`ℝ`-Cartier (and ample over `U`) are part of `RationalMap.IsAmpleModel`, as is the `ℝ`-Cartier
condition on `D`. The projectivity of `π` follows from that of `X` and is not a hypothesis;
neither is the normality of `U`, which the argument does not use.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Lemma 3.6.6(4)][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section StrictTransform

universe u

variable {X W : Scheme.{u}}

/-- If a representative `g'` of `φ` sends the generic point of `P` to that of `E`, the strict
transform of `P` is `E`. -/
private theorem transformPrimeDivisor_eq_some_of_genericPoint_eq' {X Y : Scheme.{u}}
    [IsReduced X] [IsSeparated (Y ↘ ⊤_ Scheme)] {φ : X.RationalMap Y}
    {P : MMP.Mori.PrimeDivisor X} {E : MMP.Mori.PrimeDivisor Y} (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = φ) (hP : P.genericPoint ∈ g'.domain)
    (hE : E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩) :
    MMP.Mori.RationalMap.transformPrimeDivisor φ P = some E := by
  refine MMP.Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mpr
    ⟨MMP.Mori.RationalMap.definedAt_iff.mpr ⟨g', hP, hg'⟩, ?_⟩
  have h1 : MMP.Mori.RationalMap.transform φ P.idealSheaf.support = E.idealSheaf.support := by
    apply SetLike.coe_injective
    rw [MMP.Flips.coe_transform_eq_closure_singleton g' hg' P hP, ← hE]
    exact (AlgebraicGeometry.PrimeDivisor.support_eq_closure E).symm
  have := E.integral
  rw [MMP.Mori.RationalMap.transformIdeal, h1, MMP.Positivity.vanishingIdeal_support_of_isReduced]

variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral W]

/-- A dominant morphism inducing an isomorphism of function fields induces an isomorphism of
local rings at every point lying over the generic point of a prime divisor. -/
private theorem isIso_stalkMap_of_map_eq_genericPoint (p : W ⟶ X) [IsDominant p]
    (hp : Function.Bijective (functionFieldMap p)) {w : W} {P : MMP.Mori.PrimeDivisor X}
    (hw : p w = P.genericPoint) : IsIso (p.stalkMap w) := by
  haveI : ValuationRing (X.presheaf.stalk P.genericPoint) := by
    haveI := P.isDiscreteValuationRing_localRing
    exact inferInstanceAs (ValuationRing P.localRing)
  haveI : ValuationRing (X.presheaf.stalk (p w)) := by rw [hw]; infer_instance
  exact MMP.Positivity.isIso_stalkMap_of_valuationRing p hp w

/-- For a separated dominant morphism inducing an isomorphism of function fields, at most one
point lies over the generic point of a prime divisor. -/
private theorem eq_of_map_eq_genericPoint' (p : W ⟶ X) [IsSeparated p] [IsDominant p]
    (hp : Function.Bijective (functionFieldMap p)) {w w' : W} {P : MMP.Mori.PrimeDivisor X}
    (hw : p w = P.genericPoint) (hw' : p w' = P.genericPoint) : w = w' := by
  haveI := isIso_stalkMap_of_map_eq_genericPoint p hp hw
  haveI := isIso_stalkMap_of_map_eq_genericPoint p hp hw'
  haveI : ValuationRing (X.presheaf.stalk P.genericPoint) := by
    haveI := P.isDiscreteValuationRing_localRing
    exact inferInstanceAs (ValuationRing P.localRing)
  haveI : ValuationRing (X.presheaf.stalk (p w)) := by rw [hw]; infer_instance
  exact MMP.Positivity.eq_of_isIso_stalkMap p hp (hw'.trans hw.symm)

variable [IsSeparated (X ↘ ⊤_ Scheme)]

/-- Every representative `g` of an inverse of a birational morphism `p` satisfies
`g ≫ p = ι`. -/
private theorem hom_comp_eq_of_isInverse' [IsReduced W] {p : W ⟶ X} {h : X.RationalMap W}
    (hinv : RationalMap.IsInverse p.toRationalMap h) (g : X.PartialMap W)
    (hg : g.toRationalMap = h) : g.hom ≫ p = g.domain.ι := by
  have h1 : (g.compHom p).toRationalMap = (Scheme.Hom.toPartialMap (𝟙 X)).toRationalMap := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg]
    exact hinv.compHom_eq_id
  have h2 := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
    (Scheme.PartialMap.toRationalMap_eq_iff.mp h1)
  exact h2.trans (Category.comp_id _)

/-- **The strict transform under the inverse of a resolution.** If `p : W ⟶ X` is a proper
birational morphism with inverse `h`, and the prime divisor `P_W` of `W` lies over the prime
divisor `P` of `X`, then `h` sends `P` to `P_W`. -/
private theorem transformPrimeDivisor_eq_some_of_isInverse' [IsNormal W] [IsLocallyNoetherian W]
    [IsSeparated (W ↘ ⊤_ Scheme)]
    {p : W ⟶ X} [IsProper p] [IsDominant p] (hp : Function.Bijective (functionFieldMap p))
    {h : X.RationalMap W} (hinv : RationalMap.IsInverse p.toRationalMap h)
    {P : MMP.Mori.PrimeDivisor X} {PW : MMP.Mori.PrimeDivisor W}
    (hPW : p PW.genericPoint = P.genericPoint) :
    RationalMap.transformPrimeDivisor h P = some PW := by
  have := IsSeparated.of_comp p (X ↘ ⊤_ Scheme)
  have hdom : P.genericPoint ∈ h.domain :=
    MMP.Flips.RationalMap.mem_domain_of_coheight_le_one (𝟙 X) p h
      hinv.compHom_eq_id P.coheight_genericPoint.le
  obtain ⟨g, hgP, hg⟩ := RationalMap.definedAt_iff.mp hdom
  have hgp := hom_comp_eq_of_isInverse' hinv g hg
  have hw : p (g.hom ⟨P.genericPoint, hgP⟩) = P.genericPoint := by
    change (g.hom ≫ p) ⟨P.genericPoint, hgP⟩ = _
    rw [hgp]; rfl
  exact transformPrimeDivisor_eq_some_of_genericPoint_eq' g hg hgP
    (eq_of_map_eq_genericPoint' p hp hPW hw)

/-- If `h : X ⤏ W` sends the prime divisor `P` to `P'`, then `q ∘ h` sends `P` where the
morphism `q` sends `P'`. -/
private theorem transformPrimeDivisor_compHom' {Y : Scheme.{u}} [IsReduced W]
    [IsSeparated (W ↘ ⊤_ Scheme)] [IsSeparated (Y ↘ ⊤_ Scheme)] {h : X.RationalMap W}
    {P : MMP.Mori.PrimeDivisor X} {P' : MMP.Mori.PrimeDivisor W}
    (hP : RationalMap.transformPrimeDivisor h P = some P') (q : W ⟶ Y) :
    RationalMap.transformPrimeDivisor (h.compHom q) P =
      RationalMap.transformPrimeDivisor (X := W) q.toRationalMap P' := by
  obtain ⟨hdef, -⟩ := RationalMap.transformPrimeDivisor_eq_some_iff.mp hP
  obtain ⟨g', hg'P, hg'⟩ := RationalMap.definedAt_iff.mp hdef
  have hη := MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some hP g' hg' hg'P
  have hrep : (g'.compHom q).toRationalMap = h.compHom q := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg']
  refine Option.ext fun F => ?_
  rw [MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff]
  constructor
  · intro h1
    have h2 := MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some h1 (g'.compHom q) hrep
      hg'P
    rw [h2, hη]
    rfl
  · intro h1
    refine transformPrimeDivisor_eq_some_of_genericPoint_eq' (g'.compHom q) hrep hg'P ?_
    rw [← h1, hη]
    rfl

end StrictTransform

section Curves

universe u

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

/-- The generic point of a prime divisor `E` lies outside the support of every divisor in which
`E` has coefficient zero. -/
private theorem genericPoint_notMem_supp_of_coeff_eq_zero' {R : Type*} [Zero R]
    {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] {D : DivisorWithCoeffs R Y}
    {E : MMP.Mori.PrimeDivisor Y} (hDE : D.coeff E = 0) : E.genericPoint ∉ D.supp := by
  intro h
  obtain ⟨E', hE', hmem⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  rw [MMP.Threefold.Mori.primeDivisor_eq_of_genericPoint_mem_support E' E hmem] at hE'
  exact hE' hDE

/-- The image of a prime divisor under a proper morphism is the closure of the image of its
generic point. -/
private theorem image_support_eq_closure {W Z : Scheme.{u}} [IsLocallyNoetherian W] [IsNormal W]
    (f : W ⟶ Z) [IsProper f] (G : MMP.Mori.PrimeDivisor W) :
    f '' G.support = closure {f G.genericPoint} := by
  have hZ : G.support = closure {G.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure G
  have hgen : G.genericPoint ∈ G.support := by rw [hZ]; exact subset_closure rfl
  refine subset_antisymm ?_ (closure_minimal (Set.singleton_subset_iff.2 ⟨_, hgen, rfl⟩)
    (f.isClosedMap _ (hZ ▸ isClosed_closure)))
  rw [hZ]
  calc f '' closure {G.genericPoint} ⊆ closure (f '' {G.genericPoint}) :=
        image_closure_subset_closure_image f.continuous
    _ = closure {f G.genericPoint} := by rw [Set.image_singleton]

/-- **A curve contracted by `p` and not by `q`.** Let `p : W ⟶ X` and `q : W ⟶ Y` be proper
birational morphisms of normal varieties, `G` a prime divisor of `W` exceptional over `X` whose
image under `q` is a prime divisor `Q`, and `B` a divisor in which `G` has coefficient zero. Then
there is a proper curve `C ⊆ W` contracted by `p`, not by `q`, whose generic point is outside
`Supp B`. -/
private theorem exists_properCurve_isContractedBy_not_isContractedBy
    {k : Type u} [Field k] {X Y W : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    {sY : Y ⟶ Spec (.of k)} [IsLocallyNoetherian W] [IsNormal W]
    (hX : IsNormalVariety k sX) [IsProper sX] (hY : IsNormalVariety k sY)
    {p : W ⟶ X} {q : W ⟶ Y} [IsProper p] [IsProper q]
    (hW : IsNormalVariety k (p ≫ sX)) (hpb : IsBirationalMorphism p)
    (hqb : IsBirationalMorphism q) (hqY : q ≫ sY = p ≫ sX)
    {G : MMP.Mori.PrimeDivisor W} {Q : MMP.Mori.PrimeDivisor Y}
    (hpG : IsExceptionalPrimeDivisor sX p G) (hqG : q G.genericPoint = Q.genericPoint)
    {B : RDivisor W} (hB : B.coeff G = 0) :
    ∃ C : ProperCurve (p ≫ sX), C.IsContractedBy p ∧ ¬ C.IsContractedBy q ∧
      C.point ∉ B.supp := by
  classical
  haveI hWv : AlgebraicGeometry.IsVariety k (p ≫ sX) := hW.1
  haveI hXv : AlgebraicGeometry.IsVariety k sX := hX.1
  haveI hYv : AlgebraicGeometry.IsVariety k sY := hY.1
  haveI : IsIntegral W := hWv.toIsIntegral
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType (p ≫ sX) := hWv.toLocallyOfFiniteType
  haveI : QuasiCompact (p ≫ sX) := hWv.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace (p ≫ sX)
  haveI : IsProper (p ≫ sX) := inferInstance
  obtain ⟨n, hn⟩ := MMP.ExceptionalTransform.exists_nat_topologicalKrullDim
    (p ≫ sX)
  have hnX : topologicalKrullDim X = n :=
    (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX) hpb).trans hn
  haveI : Mori.IsVariety k (q ≫ sY) := by rwa [hqY]
  have hnY : topologicalKrullDim Y = n :=
    (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sY (q ≫ sY) hqb).trans hn
  have hZ : G.support = closure {G.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure G
  have hgen : G.genericPoint ∈ G.support := by rw [hZ]; exact subset_closure rfl
  have hexc' : topologicalKrullDim (closure ({p G.genericPoint} : Set X)) + 2 ≤ n := by
    rw [← hnX]
    obtain ⟨hY', hfb, hp, hexc⟩ := hpG
    unfold ProperDivisorOver.IsExceptional at hexc
    rw [ProperDivisorOver.center_eq_toDivisorOver_center,
      DivisorOver.center_eq_closure_genericPoint] at hexc
    exact hexc
  have himgp := image_support_eq_closure p G
  have himgq := image_support_eq_closure q G
  have hQsupp : Q.support = closure {Q.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure Q
  obtain ⟨U, hUd, hUc⟩ := MMP.Mori.PrimeDivisor.exists_dense_open_forall_exists_curve
    (sW := p ≫ sX) (sX := sX) (sY := sY) hWv hXv hYv p q rfl hqY n hn hnY G
    (himgp ▸ hexc') ⟨Q, by rw [himgq, hQsupp, hqG]⟩
  have hηB : G.genericPoint ∉ B.supp := genericPoint_notMem_supp_of_coeff_eq_zero' hB
  have hηU : G.genericPoint ∈ (U : Set W) := by
    obtain ⟨z, hzU, hzE⟩ : ((U : Set W) ∩ G.support).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have := hUd hgen
      rw [hne, closure_empty] at this
      exact this
    rw [hZ] at hzE
    exact (specializes_iff_mem_closure.mpr hzE).mem_open U.isOpen hzU
  obtain ⟨w, ⟨⟨hwU, hwE⟩, hwB⟩, hwc⟩ : ((U : Set W) ∩ closure {G.genericPoint} ∩
      (B.supp : Set W)ᶜ ∩ closedPoints W).Nonempty :=
    nonempty_inter_closedPoints ⟨G.genericPoint, ⟨hηU, subset_closure rfl⟩, hηB⟩
      ((U.isOpen.isLocallyClosed.inter isClosed_closure.isLocallyClosed).inter
        B.supp.isClosed.isOpen_compl.isLocallyClosed)
  have hwcl : IsClosed ({w} : Set W) := mem_closedPoints_iff.mp hwc
  obtain ⟨c, -, hwcl', hcdim, hcp, hcq⟩ := hUc w ⟨hwU, by rw [hZ]; exact hwE⟩ hwcl
  refine ⟨⟨c, isProperCurve_of_isProper (p ≫ sX) hcdim⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact hcp ⟨x, hx, rfl⟩ ⟨c, subset_closure rfl, rfl⟩
  · intro hC
    exact hcq (fun a ⟨x, hx, hxa⟩ b ⟨y, hy, hyb⟩ => by
      rw [← hxa, ← hyb, hC x hx, hC y hy])
  · intro hcB
    exact hwB (closure_minimal (Set.singleton_subset_iff.2 hcB) B.supp.isClosed hwcl')

/-- A presentation of an `ℝ`-Cartier divisor by Cartier divisors has an intersection number with
every proper curve. -/
private theorem isRIntersectionNumber_of_presentation' {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    (D : RDivisor X) {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor X)
    (hL : ∀ j, (L j).IsCartier) (hD : D = ∑ j, r j • Divisor.toRDivisor (L j))
    (C : ProperCurve sX) :
    IsRIntersectionNumber k sX D r L C
      (∑ j, r j * (((L j).degreeOn k sX C.ι C.dim_le (hL j) : ℤ) : ℝ)) :=
  ⟨hL, fun j => (L j).degreeOn k sX C.ι C.dim_le (hL j), hD,
    fun j => (isCartierIntersectionNumber_iff_eq_degreeOn C (L j) (hL j) _).2 rfl, rfl⟩

/-- An `f`-ample Cartier divisor has positive degree on every proper curve contracted by `f`. -/
private theorem degreeOn_pos_of_isRelativelyAmpleCartier' {k : Type u} [Field k]
    {X Z : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X]
    (f : X ⟶ Z) {D : Divisor X} (hD : IsRelativelyAmpleCartier f D) (hDc : D.IsCartier)
    (C : ProperCurve sX) (hC : C.IsContractedBy f) :
    0 < D.degreeOn k sX C.ι C.dim_le hDc := by
  obtain ⟨hD', hamp⟩ := hD
  haveI := hD'.isInvertibleModule_divisorialSheaf
  have hrel : MMP.Mori.IsRelativelyAmple f D.divisorialSheaf := fun y => by
    obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ y)
    exact ⟨V, hV, hyV, hamp V hV⟩
  exact MMP.Threefold.Resolution.degreeOn_pos_of_isRelativelyAmple_of_isContractedBy f _ hrel C hC

/-- **Negativity of the fixed part on a curve.** Let `p : W ⟶ X` and `q : W ⟶ Y` be proper
morphisms of normal varieties with `p ≫ π = q ≫ π_Y`, and let `p^* D ∼_{ℝ,U} q^* H + E` with `H`
ample over `U` and `E ≥ 0`. There is no proper curve `C ⊆ W` contracted by `p`, not contracted by
`q`, and not contained in `Supp E`: it would have `E · C = - q^* H · C < 0`. -/
private theorem false_of_isContractedBy_not_isContractedBy
    {k : Type u} [Field k] {X Y W U : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    {sY : Y ⟶ Spec (.of k)} [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsLocallyNoetherian X] [IsNormal X]
    {π : X ⟶ U} {πY : Y ⟶ U}
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    {p : W ⟶ X} {q : W ⟶ Y} [IsProper q]
    (hW : IsNormalVariety k (p ≫ sX)) (hqY : q ≫ sY = p ≫ sX) (hbase : p ≫ π = q ≫ πY)
    {D : RDivisor X} {H : RDivisor Y} {pD qH E : RDivisor W}
    (hpD : IsRCartierPullback p D pD) (hqH : IsRCartierPullback q H qH)
    (hHamp : Flips.IsRelativelyAmple πY H) (hE0 : 0 ≤ E)
    (hEeq : RDivisor.RLinearlyEquivalentOver (p ≫ π) pD (qH + E))
    (C : ProperCurve (p ≫ sX)) (hCp : C.IsContractedBy p) (hCq : ¬ C.IsContractedBy q)
    (hCE : C.point ∉ E.supp) : False := by
  classical
  haveI hWv : AlgebraicGeometry.IsVariety k (p ≫ sX) := hW.1
  haveI hXv : AlgebraicGeometry.IsVariety k sX := hX.1
  haveI hYv : AlgebraicGeometry.IsVariety k sY := hY.1
  haveI : IsIntegral W := hWv.toIsIntegral
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : QuasiCompact (p ≫ sX) := hWv.toQuasiCompact
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : QuasiCompact sX := hXv.toQuasiCompact
  haveI : IsSeparated sY := hYv.toIsSeparated
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : IsSeparated sX := hXv.toIsSeparated
  haveI : LocallyOfFiniteType sX := hXv.toLocallyOfFiniteType
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have hN : IsWeilNumericallyEquivalentOver k (p ≫ sX) (p ≫ π) pD (qH + E) :=
    RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver hEeq
  have hCπ : C.IsContractedBy (p ≫ π) := fun x hx => by
    simp only [Scheme.Hom.comp_apply, hCp x hx]
  obtain ⟨m₀, r₀, L₀, hL₀, hNeq⟩ := hN.1
  have hNeq' : pD - (qH + E) = ∑ j, r₀ j • Divisor.toRDivisor (L₀ j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hNeq
  have hxN := isRIntersectionNumber_of_presentation' (sX := p ≫ sX) (pD - (qH + E)) r₀ L₀ hL₀
    hNeq' C
  have hzero : IsRIntersectionNumber k (p ≫ sX) (0 : RDivisor W) (Fin.elim0 : Fin 0 → ℝ)
      (Fin.elim0 : Fin 0 → Divisor W) C 0 :=
    ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
  have hxN0 := hN.2.2 C hCπ _ _ _ _ _ _ _ _ hxN hzero
  obtain ⟨m, r, L, L', hL, hD, hpb, hG⟩ := hpD
  choose hB hLp using hpb
  have hL'c : ∀ j, (L' j).IsCartier := fun j => (hLp j).isCartier (hL j)
  have hxp : IsRIntersectionNumber k (p ≫ sX) pD r L' C 0 := by
    have := isRIntersectionNumber_of_presentation' (sX := p ≫ sX) pD r L' hL'c hG C
    have h0 : (∑ j, r j * (((L' j).degreeOn k (p ≫ sX) C.ι C.dim_le (hL'c j) : ℤ) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [MMP.Fourfold.TerminalChainComparison.degreeOn_isPullback_eq_zero p rfl (hL j) (hLp j) C hCp]
      simp
    rwa [h0] at this
  obtain ⟨m', s, M, M', hM, hH, hqb, hqG⟩ := hqH
  choose hBq hMq using hqb
  have hM'c : ∀ j, (M' j).IsCartier := fun j => (hMq j).isCartier (hM j)
  have hΓ : IsProperCurve sY (q C.point) :=
    MMP.Fourfold.TerminalChainComparison.isProperCurve_map q hqY C hCq
  obtain ⟨Γ, hΓpt⟩ : ∃ Γ : ProperCurve sY, Γ.point = q C.point := ⟨⟨_, hΓ⟩, rfl⟩
  have hres : 0 < residueFieldDegree q C.point :=
    MMP.ProgramBaseChange.residueFieldDegree_pos_of_not_isContractedBy q hqY C hCq
  have hdq : ∀ j, ((M' j).degreeOn k (p ≫ sX) C.ι C.dim_le (hM'c j) : ℤ) =
      (residueFieldDegree q C.point : ℤ) * (M j).degreeOn k sY Γ.ι Γ.dim_le (hM j) := fun j =>
    MMP.Fourfold.TerminalChainComparison.degreeOn_isPullback_eq_mul q hqY (hM j) (hMq j) C Γ hΓpt
  have hxH : IsRIntersectionNumber k sY H s M Γ
      (∑ j, s j * (((M j).degreeOn k sY Γ.ι Γ.dim_le (hM j) : ℤ) : ℝ)) :=
    isRIntersectionNumber_of_presentation' (sX := sY) H s M hM hH Γ
  have hxq : IsRIntersectionNumber k (p ≫ sX) qH s M' C
      ((residueFieldDegree q C.point : ℝ) *
        ∑ j, s j * (((M j).degreeOn k sY Γ.ι Γ.dim_le (hM j) : ℤ) : ℝ)) := by
    have := isRIntersectionNumber_of_presentation' (sX := p ≫ sX) qH s M' hM'c hqG C
    convert this using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdq j]
    push_cast
    ring
  have hΓc : Γ.IsContractedBy πY := hCp.of_comp_eq_comp hbase hΓpt
  obtain ⟨ma, ra, La, hma, hra, hLa, hHa⟩ := hHamp
  have hLac : ∀ j, (La j).IsCartier := fun j => (hLa j).1
  have hxa := isRIntersectionNumber_of_presentation' (sX := sY) H ra La hLac hHa Γ
  have hxeq := (IsRIntersectionNumber.eq_and_linear k sY Γ).1 H s M ra La _ _ hxH hxa
  have hpos : 0 < ∑ j, ra j * (((La j).degreeOn k sY Γ.ι Γ.dim_le (hLac j) : ℤ) : ℝ) :=
    Finset.sum_pos (fun j _ => mul_pos (hra j)
      (by exact_mod_cast degreeOn_pos_of_isRelativelyAmpleCartier' πY (hLa j) (hLac j) Γ hΓc))
      ⟨⟨0, hma⟩, Finset.mem_univ _⟩
  rw [← hxeq] at hpos
  have h1 := (IsRIntersectionNumber.eq_and_linear k (p ≫ sX) C).2 qH (pD - (qH + E)) s M' r₀ L₀
    _ _ 1 1 hxq hxN
  have h2 := (IsRIntersectionNumber.eq_and_linear k (p ≫ sX) C).2 pD _ r L' _ _ _ _ 1 (-1)
    hxp h1
  have e : (1 : ℝ) • pD + (-1 : ℝ) • ((1 : ℝ) • qH + (1 : ℝ) • (pD - (qH + E))) = E := by
    module
  rw [e] at h2
  obtain ⟨hLE, -, hEeq', -, -⟩ := id h2
  have hEcc : IsCartierCombination E :=
    ⟨m + (m' + m₀), Fin.append ((1 : ℝ) • r) ((-1 : ℝ) • Fin.append ((1 : ℝ) • s) ((1 : ℝ) • r₀)),
      Fin.append L' (Fin.append M' L₀), hLE, by rw [hEeq']; simp only [toRDivisor_eq_mapCoeffs]⟩
  have hnn := IsRIntersectionNumber.nonneg_of_isEffective k (p ≫ sX) hW E hEcc
    (DivisorWithCoeffs.isEffective_iff_nonneg.mpr hE0) C hCE _ _ h2
  rw [hxN0] at hnn
  have hresR : (0 : ℝ) < residueFieldDegree q C.point := by exact_mod_cast hres
  nlinarith [mul_pos hresR hpos]

end Curves

section NoInverseExceptional

universe u

/-- **No prime divisor of `Y` is `f⁻¹`-exceptional.** Let `(W, p, q)` be a common resolution of
`f : X ⤏ Y` with `p^* D ∼_{ℝ,U} q^* H + E`, `H` ample over `U`, `E ≥ 0`, and every component of
`E` exceptional over `Y`. Then every prime divisor of `Y` is the transform of a prime divisor
of `X`. -/
private theorem exists_transformPrimeDivisor_eq_some
    {k : Type u} [Field k] {X Y W U : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    {sY : Y ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]
    {π : X ⟶ U} {πY : Y ⟶ U} {f : X.RationalMap Y} {p : W ⟶ X} {q : W ⟶ Y}
    (hX : IsNormalVariety k sX) [IsProper sX] (hY : IsNormalVariety k sY)
    (hpq : IsCommonResolution sX sY f p q) (hbase : p ≫ π = q ≫ πY)
    {D : RDivisor X} {H : RDivisor Y} {pD qH E : RDivisor W}
    (hpD : IsRCartierPullback p D pD) (hqH : IsRCartierPullback q H qH)
    (hHamp : Flips.IsRelativelyAmple πY H) (hE0 : 0 ≤ E)
    (hEeq : RDivisor.RLinearlyEquivalentOver (p ≫ π) pD (qH + E))
    (hEexc : ∀ P ∈ E.support, IsExceptionalPrimeDivisor sY q P)
    (F : MMP.Mori.PrimeDivisor Y) :
    ∃ P : MMP.Mori.PrimeDivisor X, RationalMap.transformPrimeDivisor f P = some F := by
  classical
  have hW : IsNormalVariety k (p ≫ sX) := hpq.isNormalVariety
  have hqY : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety k (q ≫ sY) := by rwa [hqY]
  have hpb := hpq.isBirationalMorphism_fst
  have hqb := hpq.isBirationalMorphism_snd
  haveI hXv : AlgebraicGeometry.IsVariety k sX := hX.1
  haveI hYv : AlgebraicGeometry.IsVariety k sY := hY.1
  haveI hWv : AlgebraicGeometry.IsVariety k (p ≫ sX) := hW.1
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : IsIntegral W := hWv.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpb.isDominant
  haveI : IsDominant q := hqb.isDominant
  have hsep : ∀ {Z : Scheme.{u}} {s : Z ⟶ Spec (.of k)}, IsNormalVariety k s →
      IsSeparated (Z ↘ ⊤_ Scheme) := fun {Z s} hZ => by
    have := hZ.1
    rw [show (Z ↘ ⊤_ Scheme) = s ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := hsep hX
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) := hsep hY
  haveI : IsSeparated (W ↘ ⊤_ Scheme) := hsep hW
  obtain ⟨G, hG, -⟩ := MMP.BCHM.existsUnique_transformPrimeDivisor_eq_some hY hWq.1 hqb F
  have hqG : q G.genericPoint = F.genericPoint :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff q G F).1 hG
  by_cases hex : IsExceptionalPrimeDivisor sX p G
  · exfalso
    by_cases hEG : E.coeff G = 0
    · obtain ⟨C, hCp, hCq, hCE⟩ := exists_properCurve_isContractedBy_not_isContractedBy hX hY
        hW hpb hqb hqY hex hqG hEG
      exact false_of_isContractedBy_not_isContractedBy hX hY hW hqY hbase hpD hqH hHamp hE0 hEeq
        C hCp hCq hCE
    · exact (hEexc G (Finsupp.mem_support_iff.2 hEG)).map_genericPoint_ne F hqG
  · obtain ⟨P, hPG, -, -⟩ :=
      MMP.ExceptionalTransform.exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor
        hX p hW hpb G hex
    obtain ⟨h₀, hinv, hh₀⟩ := hpq.exists_isInverse_compHom
    have hhP := transformPrimeDivisor_eq_some_of_isInverse' hpb.functionFieldMap_bijective hinv hPG
    refine ⟨P, ?_⟩
    rw [← hh₀, transformPrimeDivisor_compHom' hhP q, hG]

end NoInverseExceptional

section LinearAux

universe u

/-- A divisor numerically trivial over `Y ⟶ Z` is numerically trivial over `Y`. -/
private theorem isNumericallyTrivialOver_of_comp_aux {k : Type u} [Field k] {X Y Z : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    (f : X ⟶ Y) (g : Y ⟶ Z) {N : RDivisor X} (h : IsNumericallyTrivialOver k sX (f ≫ g) N) :
    IsNumericallyTrivialOver k sX f N := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, fun C hC => h3 C (fun x hx => by simp [hC x hx])⟩

/-- A difference of two divisors `ℝ`-linearly equivalent to zero is `ℝ`-linearly equivalent to
zero. -/
private theorem rLinearlyEquivalentOver_sub_zero_aux {X U : Scheme.{u}} [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {π : X ⟶ U} {D₁ D₂ : RDivisor X}
    (h₁ : RDivisor.RLinearlyEquivalentOver π D₁ 0) (h₂ : RDivisor.RLinearlyEquivalentOver π D₂ 0) :
    RDivisor.RLinearlyEquivalentOver π (D₁ - D₂) 0 := by
  obtain ⟨k₁, l₁, r₁, φ₁, s₁, L₁, hL₁, e₁⟩ := h₁
  obtain ⟨k₂, l₂, r₂, φ₂, s₂, L₂, hL₂, e₂⟩ := h₂
  refine ⟨k₁ + k₂, l₁ + l₂, Fin.append r₁ (-r₂), Fin.append φ₁ φ₂, Fin.append s₁ (-s₂),
    Fin.append L₁ L₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (motive := fun j => (Fin.append L₁ L₂ j).IsCartier ∧
      ∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
        Nonempty ((Fin.append L₁ L₂ j).divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩))
      (fun i => by simpa using hL₁ i) (fun i => by simpa using hL₂ i) j
  · rw [sub_zero] at e₁ e₂ ⊢
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
    rw [e₁, e₂]
    abel

/-- The pull-back along a dominant morphism of a divisor which is a difference of `ℝ`-linearly
equivalent divisors exists. -/
private theorem exists_isRCartierPullback_aux {X T U : Scheme.{u}} [IsIntegral X] [CompactSpace X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral T] [CompactSpace T] [IsLocallyNoetherian T]
    [IsNormal T] {π : X ⟶ U} (f : T ⟶ X) [IsDominant f] {D D' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D D') :
    ∃ G : RDivisor T, IsRCartierPullback f (D - D') G := by
  obtain ⟨k₀, l, r, φ, s, L, hL, e⟩ := h
  have hgen : ∀ j, ∀ Z : irreducibleComponents T,
      f (componentGenericPoint T Z) ∉ (L j).supp := fun j =>
    MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant f _
  have hpb : IsRCartierPullback f (∑ j, s j • Divisor.toRDivisor (L j))
      (∑ j, s j • Divisor.toRDivisor ((L j).pullback (hL j).1 (hgen j))) :=
    MMP.Fourfold.isRCartierPullback_sum _ _ _ fun j _ =>
      MMP.Fourfold.isRCartierPullback_smul _ (MMP.Fourfold.isRCartierPullback_toRDivisor
        (hL j).1 (hgen j) (Divisor.isPullback_pullback (hL j).1 (hgen j)))
  rw [e, add_comm]
  exact ⟨_, MMP.Fourfold.isRCartierPullback_add_sum_principal f hpb r φ⟩

end LinearAux

section ExceptionalPart

universe u

open Filter

section RealAmple

variable {Y Z : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {g : Y ⟶ Z}

private theorem isRelativelyAmple_smul_toRDivisor_aux {r : ℝ} (hr : 0 < r) {L : Divisor Y}
    (hL : IsRelativelyAmpleCartier g L) :
    IsRelativelyAmple g (r • Divisor.toRDivisor L) :=
  ⟨1, fun _ => r, fun _ => L, le_rfl, fun _ => hr, fun _ => hL, by simp⟩

private theorem isRelativelyAmple_add_sum_aux {ι : Type*} (s : Finset ι) {A : RDivisor Y}
    {X : ι → RDivisor Y} (hA : IsRelativelyAmple g A)
    (hX : ∀ i ∈ s, IsRelativelyAmple g (X i)) :
    IsRelativelyAmple g (A + ∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hA
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, add_left_comm]
    exact (hX j (Finset.mem_insert_self j s)).add
      (ih fun i hi => hX i (Finset.mem_insert_of_mem hi))

private theorem isRelativelyAmple_smul_add_smul_aux {H F : Divisor Y} {m : ℕ}
    (hp : IsRelativelyAmpleCartier g (m • H + F)) (hn : IsRelativelyAmpleCartier g (m • H + -F))
    {K u : ℝ} (hu : |u| < 2 * K) :
    IsRelativelyAmple g ((2 * K * m) • Divisor.toRDivisor H + u • Divisor.toRDivisor F) := by
  have h : (2 * K * m) • Divisor.toRDivisor H + u • Divisor.toRDivisor F =
      (K + u / 2) • Divisor.toRDivisor (m • H + F) +
        (K - u / 2) • Divisor.toRDivisor (m • H + -F) := by
    simp only [map_add, map_neg, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    module
  rw [h]
  exact (isRelativelyAmple_smul_toRDivisor_aux (by linarith [neg_abs_le u]) hp).add
    (isRelativelyAmple_smul_toRDivisor_aux (by linarith [le_abs_self u]) hn)

/-- Relative ampleness of `ℝ`-Cartier divisors is open in every finite set of `ℝ`-Cartier
directions (over any quasi-compact base). -/
private theorem exists_pos_isRelativelyAmple_add_sum_smul_aux [CompactSpace Z] [QuasiCompact g]
    {A : RDivisor Y} (hA : IsRelativelyAmple g A)
    {ι : Type*} [Fintype ι] (B : ι → RDivisor Y) (hB : ∀ i, IsCartierCombination (B i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ι → ℝ, (∀ i, |t i| < δ) →
      IsRelativelyAmple g (A + ∑ i, t i • B i) := by
  obtain ⟨M, a, H, hM, ha, hH, rfl⟩ := hA
  choose n b F hFc hBeq using hB
  let i₀ : Fin M := ⟨0, hM⟩
  let Λ := Σ i, Fin (n i)
  have hev : ∀ᶠ m : ℕ in Filter.atTop, 0 < m ∧ ∀ l : Λ,
      IsRelativelyAmpleCartier g (m • H i₀ + F l.1 l.2) ∧
        IsRelativelyAmpleCartier g (m • H i₀ + -F l.1 l.2) :=
    (Filter.eventually_gt_atTop 0).and <| Filter.eventually_all.2 fun l =>
      (MMP.Flips.Internal.RelativeRealAmplePerturbation.eventually_isRelativelyAmpleCartier_nsmul_add
        g (hH i₀) (hFc l.1 l.2)).and
        (MMP.Flips.Internal.RelativeRealAmplePerturbation.eventually_isRelativelyAmpleCartier_nsmul_add
          g (hH i₀) (hFc l.1 l.2).neg)
  obtain ⟨m, hm0, hmF⟩ := hev.exists
  set C : ℝ := ∑ l : Λ, (|b l.1 l.2| + 1) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun l _ => by positivity
  have hm : (0 : ℝ) < m := by exact_mod_cast hm0
  set δ : ℝ := a i₀ / (m * (C + 1)) with hδ
  have hδ0 : 0 < δ := div_pos (ha i₀) (by positivity)
  refine ⟨δ, hδ0, fun t ht => ?_⟩
  set u : Λ → ℝ := fun l => t l.1 * b l.1 l.2
  set K : Λ → ℝ := fun l => δ * (|b l.1 l.2| + 1) / 2
  have hu : ∀ l, |u l| < 2 * K l := fun l => by
    simp only [u, K, abs_mul]
    nlinarith [ht l.1, abs_nonneg (b l.1 l.2), abs_nonneg (t l.1)]
  set c : ℝ := ∑ l, 2 * K l * m
  have hcδ : c = δ * m * C := by
    simp only [c, K, hC, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have hca : c < a i₀ := by
    have h1 : δ * m * (C + 1) = a i₀ := by
      rw [hδ]; field_simp
    rw [hcδ]; nlinarith [mul_pos hδ0 hm]
  set a' : Fin M → ℝ := fun j => a j - if j = i₀ then c else 0
  have ha' : ∀ j, 0 < a' j := fun j => by
    simp only [a']; split_ifs with h
    · subst h; linarith
    · simpa using ha j
  let F' : Λ → RDivisor Y := fun l => Divisor.toRDivisor (F l.1 l.2)
  let H' : RDivisor Y := Divisor.toRDivisor (H i₀)
  have hBsum : ∑ i, t i • B i = ∑ l : Λ, u l • F' l := by
    simp only [hBeq, Finset.smul_sum, smul_smul, u, F', Λ]
    rw [Fintype.sum_sigma]
    rfl
  have hA' : ∑ j, a' j • Divisor.toRDivisor (H j) =
      ∑ j, a j • Divisor.toRDivisor (H j) - c • H' := by
    simp only [a', sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, H']
  have heq : ∑ j, a j • Divisor.toRDivisor (H j) + ∑ i, t i • B i =
      ∑ j, a' j • Divisor.toRDivisor (H j) + ∑ l : Λ, ((2 * K l * m) • H' + u l • F' l) := by
    rw [hA', hBsum, Finset.sum_add_distrib, ← Finset.sum_smul]
    abel
  rw [heq]
  exact isRelativelyAmple_add_sum_aux _ ⟨M, a', H, hM, ha', hH, rfl⟩ fun l _ =>
    isRelativelyAmple_smul_add_smul_aux (hmF l).1 (hmF l).2 (hu l)

end RealAmple

/-- If `A` is ample over `S` and `-F` is ample over `Y`, then for some `t > 0` the pull-back `G`
of `A` along `f` satisfies that `G - t • F` is ample over `S`. -/
private theorem exists_isRelativelyAmple_sub_smul_aux
    {Z Y S : Scheme.{u}} [IsNoetherian S]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {f : Z ⟶ Y} [IsDominant f] [QuasiCompact f] {g : Y ⟶ S} [QuasiCompact g]
    {A : RDivisor Y} (hA : IsRelativelyAmple g A) {G : RDivisor Z}
    (hG : IsRCartierPullback f A G) {F : RDivisor Z} (hF : IsRelativelyAmple f (-F)) :
    ∃ t : ℝ, 0 < t ∧ IsRelativelyAmple (f ≫ g) (G - t • F) := by
  obtain ⟨m, r, L, hm, hr, hLamp, rfl⟩ := hA
  obtain ⟨J, s, B, hJ, hs, hBamp, hFeq⟩ := hF
  have hLc : ∀ j, (L j).IsCartier := fun j => (hLamp j).1
  let M : Fin m → Divisor Z := fun j => (L j).pullback (hLc j)
    (map_componentGenericPoint_notMem_supp_of_isDominant f (L j))
  have hG' : IsRCartierPullback f (∑ j, r j • Divisor.toRDivisor (L j))
      (∑ j, r j • Divisor.toRDivisor (M j)) :=
    ⟨m, r, L, M, hLc, rfl, fun j => ⟨_, Divisor.isPullback_pullback (hLc j) _⟩, rfl⟩
  have hGM := IsRCartierPullback.eq f hG hG'
  have hMiso : ∀ j, (M j).IsCartier ∧ Nonempty ((M j).divisorialSheaf ≅
      (Scheme.Modules.pullback f).obj (L j).divisorialSheaf) := fun j =>
    Divisor.IsCartier.isCartier_pullback_and_nonempty_divisorialSheaf_pullback_iso f (hLc j)
  have hev : ∀ᶠ n : ℕ in atTop, ∀ i j, IsRelativelyAmpleCartier (f ≫ g) (B i + n • M j) :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (hBamp i).eventually_add_nsmul_of_iso_pullback (hLamp j) (hMiso j).1 (hMiso j).2.some
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hc0 : 0 < max N 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcR : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) := by exact_mod_cast hc0
  have hR : 0 < ∑ j, r j := Finset.sum_pos (fun j _ => hr j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hS : 0 < ∑ i, s i := Finset.sum_pos (fun i _ => hs i) ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ, c = max N 1 := ⟨_, rfl⟩
  have hcN : N ≤ c := hcdef ▸ le_max_left _ _
  have hcR : (0 : ℝ) < (c : ℝ) := by rw [hcdef]; exact_mod_cast hc0
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ∑ j, r j := ⟨_, rfl⟩
  obtain ⟨S', hSdef⟩ : ∃ S' : ℝ, S' = ∑ i, s i := ⟨_, rfl⟩
  rw [← hRdef] at hR
  rw [← hSdef] at hS
  refine ⟨R / ((c : ℝ) * S'), by positivity, ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / ((c : ℝ) * S') := ⟨_, rfl⟩
  have hwpos : 0 < w := by rw [hw]; positivity
  have e1 : ∀ j i, Divisor.toRDivisor (B i + c • M j) =
      Divisor.toRDivisor (B i) + (c : ℝ) • Divisor.toRDivisor (M j) := by
    intro j i
    rw [map_add, map_nsmul, Nat.cast_smul_eq_nsmul ℝ]
  have h1 : ∑ j, ∑ i, (w * r j * s i) • Divisor.toRDivisor (B i) =
      (R / ((c : ℝ) * S')) • (-F) := by
    calc ∑ j, ∑ i, (w * r j * s i) • Divisor.toRDivisor (B i)
        = ∑ j, (w * r j) • ∑ i, s i • Divisor.toRDivisor (B i) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
      _ = (∑ j, w * r j) • ∑ i, s i • Divisor.toRDivisor (B i) := (Finset.sum_smul ..).symm
      _ = (R / ((c : ℝ) * S')) • (-F) := by
          rw [← hFeq, ← Finset.mul_sum, ← hRdef, hw]
          congr 1
          field_simp
  have h2 : ∑ j, ∑ i, (w * r j * s i) • ((c : ℝ) • Divisor.toRDivisor (M j)) = G := by
    rw [hGM]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ i, (w * r j * s i) • ((c : ℝ) • Divisor.toRDivisor (M j))
        = (∑ i, w * r j * s i * c) • Divisor.toRDivisor (M j) := by
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
      _ = r j • Divisor.toRDivisor (M j) := by
          congr 1
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← hSdef, hw]
          field_simp
  have key : G - (R / ((c : ℝ) * S')) • F =
      ∑ j, ∑ i, (w * r j * s i) • Divisor.toRDivisor (B i + c • M j) := by
    simp_rw [e1, smul_add, Finset.sum_add_distrib]
    rw [h1, h2, sub_eq_add_neg, ← smul_neg, add_comm]
  rw [key]
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  haveI : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  refine Flips.IsRelativelyAmple.sum Finset.univ_nonempty fun j _ =>
    Flips.IsRelativelyAmple.sum Finset.univ_nonempty fun i _ => ?_
  exact (hN c hcN i j).isRelativelyAmple_toRDivisor.smul (mul_pos (mul_pos hwpos (hr j)) (hs i))

section LinearEquivalence

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rLE_refl_aux (π : X ⟶ U) (A : RDivisor X) :
    RDivisor.RLinearlyEquivalentOver π A A :=
  ⟨0, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun j => j.elim0, by simp⟩

private theorem rLE_symm_aux {π : X ⟶ U} {A B : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) : RDivisor.RLinearlyEquivalentOver π B A := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  refine ⟨k, l, fun i => -r i, φ, fun j => -s j, L, hL, ?_⟩
  rw [← neg_sub, h]
  simp only [neg_smul, Finset.sum_neg_distrib, neg_add_rev]
  abel

private theorem rLE_congr_aux {π : X ⟶ U} {A B A' B' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (e : A' - B' = A - B) :
    RDivisor.RLinearlyEquivalentOver π A' B' := by
  obtain ⟨k, l, r, φ, s, L, hL, hAB⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by rwa [e]⟩

private theorem rLE_trans_aux {π : X ⟶ U} {A B C : RDivisor X}
    (h1 : RDivisor.RLinearlyEquivalentOver π A B) (h2 : RDivisor.RLinearlyEquivalentOver π B C) :
    RDivisor.RLinearlyEquivalentOver π A C := by
  obtain ⟨k, l, r, φ, s, L, hL, h1⟩ := h1
  obtain ⟨k', l', r', φ', s', L', hL', h2⟩ := h2
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s', Fin.append L L',
    fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← sub_add_sub_cancel A B C, h1, h2]
    abel

private theorem rLE_add_aux {π : X ⟶ U} {A B A' B' : RDivisor X}
    (h1 : RDivisor.RLinearlyEquivalentOver π A B) (h2 : RDivisor.RLinearlyEquivalentOver π A' B') :
    RDivisor.RLinearlyEquivalentOver π (A + A') (B + B') := by
  obtain ⟨k, l, r, φ, s, L, hL, h1⟩ := h1
  obtain ⟨k', l', r', φ', s', L', hL', h2⟩ := h2
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s', Fin.append L L',
    fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [add_sub_add_comm, h1, h2]
    abel

private theorem isCartierCombination_of_rLE_aux {π : X ⟶ U} {A B : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (hB : IsCartierCombination B) :
    IsCartierCombination A := by
  obtain ⟨k, l, r, φ, s, L, hL, hAB⟩ := h
  obtain ⟨m, r', L', hL', hB⟩ := hB
  refine ⟨m + (k + l), Fin.append r' (Fin.append r s),
    Fin.append L' (Fin.append (fun i => principalDivisor (φ i)) L), fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL' j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa using Divisor.isCartier_principalDivisor (φ i)
      · simpa using (hL i).1
  · have : A = B + (A - B) := by abel
    rw [this, hAB, hB, Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, toRDivisor_eq_mapCoeffs]

end LinearEquivalence

/-- The target of an `ℝ`-Cartier pull-back is a combination of Cartier divisors. -/
private theorem isCartierCombination_of_isRCartierPullback_target_aux
    {Z Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    (f : Z ⟶ Y) [IsDominant f] {A : RDivisor Y} {G : RDivisor Z}
    (h : IsRCartierPullback f A G) : IsCartierCombination G := by
  obtain ⟨m, r, L, L', hL, rfl, hL', rfl⟩ := h
  refine ⟨m, r, L', fun j => ?_, by simp only [toRDivisor_eq_mapCoeffs]⟩
  obtain ⟨hB, hp⟩ := hL' j
  rw [← Divisor.IsPullback.pullback_eq (hL j) hp]
  exact (Divisor.IsCartier.isCartier_pullback_and_nonempty_divisorialSheaf_pullback_iso f
    (hL j)).1

/-- **The fixed part of a birational ample model is exceptional**, without normality of the
base `U`: only that `U` is a projective variety is used. -/
private theorem isExceptionalPrimeDivisor_of_mem_support_aux
    {k : Type u} [Field k] {X Y U W : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    (hX : Mori.IsProjectiveVariety k sX) (hU : Mori.IsProjectiveVariety k sU)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπ : π ≫ sU = sX)
    {f : X.RationalMap Y} {D : RDivisor X} {H : RDivisor Y}
    (hf : IsAmpleModel sX sY π πY f D H)
    {p : W ⟶ X} {q : W ⟶ Y} (hW : IsCommonResolution sX sY f p q)
    {F : RDivisor W} (hF : 0 ≤ F) (hFexc : ∀ P ∈ F.support, IsExceptionalPrimeDivisor sY q P)
    (hFamp : Flips.IsRelativelyAmple q (-F))
    {pD qH : RDivisor W} (hpD : IsRCartierPullback p D pD) (hqH : IsRCartierPullback q H qH)
    {E : RDivisor W} (hE : 0 ≤ E) (hEeq : RDivisor.RLinearlyEquivalentOver (p ≫ π) pD (qH + E))
    (hEle : ∀ C ∈ RDivisor.realLinearSystemOver (p ≫ π) pD, E ≤ C) :
    ∀ P ∈ E.support, IsExceptionalPrimeDivisor sY q P := by
  classical
  have hWn : IsNormalVariety k (p ≫ sX) := hW.isNormalVariety
  haveI hWv : Mori.IsVariety k (p ≫ sX) := hWn.1
  haveI : IsIntegral W := hWv.toIsIntegral
  haveI hYv : Mori.IsVariety k sY := hf.isNormalVariety.1
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI hXv : Mori.IsVariety k sX := hX.toIsVariety
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI hUv : Mori.IsVariety k sU := hU.toIsVariety
  haveI : IsIntegral U := hUv.toIsIntegral
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : QuasiCompact sU := hUv.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : IsNoetherian U := by
    have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
    exact ⟨⟩
  have hcomp : p ≫ π = q ≫ πY := hW.comp_eq_comp_of_isOver hf.isOver
  haveI : IsProper sX := isProper_of_isProjectiveMorphism _ hX.isProjective
  haveI hπp : IsProper π := by
    have : IsProper (π ≫ sU) := by rw [hπ]; infer_instance
    exact IsProper.of_comp π sU
  haveI hpp : IsProper p := hW.isGrothendieckProjective_fst.isProper
  haveI hqp : IsProper q := hW.isGrothendieckProjective_snd.isProper
  haveI : IsProper πY := hf.isGrothendieckProjective.isProper
  haveI : IsDominant p := hW.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hW.isBirationalMorphism_snd.isDominant
  haveI : IsProper (p ≫ π) := inferInstance
  obtain ⟨t, ht, hamp⟩ := exists_isRelativelyAmple_sub_smul_aux (f := q) (g := πY)
    hf.isRelativelyAmple hqH hFamp
  rw [← hcomp] at hamp
  have hpDc := isCartierCombination_of_isRCartierPullback_target_aux p hpD
  have hqHc := isCartierCombination_of_isRCartierPullback_target_aux q hqH
  have hEcart : IsCartierCombination E :=
    isCartierCombination_of_rLE_aux (rLE_congr_aux (rLE_symm_aux hEeq) (by abel))
      (isCartierCombination_sub hpDc hqHc)
  obtain ⟨δ0, hδ0, hδ⟩ := exists_pos_isRelativelyAmple_add_sum_smul_aux (g := p ≫ π) hamp
    (ι := Unit) (fun _ => E) (fun _ => hEcart)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (δ0 / 2) (1 / 2) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδdef]; exact lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 := by
    have : δ ≤ 1 / 2 := hδdef ▸ min_le_right _ _
    linarith
  have hδ2 : δ < δ0 := by
    have : δ ≤ δ0 / 2 := hδdef ▸ min_le_left _ _
    linarith
  have hA : IsRelativelyAmple (p ≫ π) (qH - t • F + δ • E) := by
    have := hδ (fun _ => δ) (fun _ => by rw [abs_of_pos hδpos]; exact hδ2)
    simpa using this
  have hgs : (p ≫ π) ≫ sU = p ≫ sX := by rw [Category.assoc, hπ]
  have hUq : Mori.IsQuasiProjectiveVariety k sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k sU
  have hne : ∀ P : E.support, ((P : Mori.PrimeDivisor W).support : Set W).Nonempty := by
    intro P
    refine ⟨(P : Mori.PrimeDivisor W).genericPoint, ?_⟩
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure (Set.mem_singleton _)
  obtain ⟨CA, hCA, havoid⟩ :=
    IsRelativelyAmple.exists_mem_realLinearSystemOver_forall_not_subset_supp
      (π := p ≫ π) hWn hUq hgs hA (ι := E.support)
      (fun P => ((P : Mori.PrimeDivisor W).support : Set W)) hne
  have hC0 : 0 ≤ CA + t • F + (1 - δ) • E := by
    intro P
    have h1 : 0 ≤ CA P := hCA.1 P
    have h2 : 0 ≤ F P := hF P
    have h3 : 0 ≤ E P := hE P
    have h4 : 0 ≤ 1 - δ := by linarith
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.coe_zero, Pi.zero_apply]
    positivity
  have hCeq : RDivisor.RLinearlyEquivalentOver (p ≫ π) (CA + t • F + (1 - δ) • E) pD := by
    have h1 := rLE_add_aux hCA.2 (rLE_refl_aux (p ≫ π) (t • F + (1 - δ) • E))
    have h2 : RDivisor.RLinearlyEquivalentOver (p ≫ π) (CA + t • F + (1 - δ) • E) (qH + E) :=
      rLE_congr_aux h1 (by module)
    exact rLE_trans_aux h2 (rLE_symm_aux hEeq)
  have hle := hEle _ ⟨hC0, hCeq⟩
  intro P hP
  have hEP : 0 < E P := lt_of_le_of_ne (hE P) (Ne.symm (Finsupp.mem_support_iff.1 hP))
  have hCAP : CA P = 0 := by
    by_contra hne0
    exact havoid ⟨P, hP⟩ (DivisorWithCoeffs.support_subset_supp (D := CA) (E := P) hne0)
  have hleP := hle P
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hCAP] at hleP
  have hFP : F P ≠ 0 := by
    intro h0
    rw [h0] at hleP
    nlinarith
  exact hFexc P (Finsupp.mem_support_iff.2 hFP)

end ExceptionalPart

/-- **A birational ample model is a semiample model.** Let `π : X ⟶ U` be a morphism of
projective varieties over `ℂ`, with `X` normal, `f : X ⤏ Y` a birational map and `π_Y : Y ⟶ U`
a morphism over `ℂ` such that `(f, H)` is an ample model of the `ℝ`-divisor `D` over `U`. Then `f`
is a semiample model of `D` over `U`. -/
@[mmp "lem_bcv_ample_iv_b"]
public theorem IsAmpleModel.isSemiampleModel {X Y U : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    (hXn : IsNormalVariety ℂ sX) (hXp : Mori.IsProjectiveVariety ℂ sX)
    (hU : Mori.IsProjectiveVariety ℂ sU)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπ : π ≫ sU = sX) (hπY : πY ≫ sU = sY)
    {f : X.RationalMap Y} (hf : Mori.RationalMap.IsBirational f)
    {D : RDivisor X} {H : RDivisor Y} (h : IsAmpleModel sX sY π πY f D H) :
    IsSemiampleModel sX sY π πY f D := by
  classical
  have hYn : IsNormalVariety ℂ sY := h.isNormalVariety
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := hXn.1
  haveI hUv : AlgebraicGeometry.IsVariety ℂ sU := hU.1
  haveI hYv : AlgebraicGeometry.IsVariety ℂ sY := hYn.1
  haveI : IsIntegral U := hUv.toIsIntegral
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  haveI : IsProper sX := isProper_of_isProjectiveMorphism _ hXp.isProjective
  haveI : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  have hπp : IsGrothendieckProjective π := by
    refine IsProjective.of_comp π sU ?_
    rw [hπ]
    exact (isProjective_iff_isProjectiveMorphism_of_isAffine sX).2 hXp.isProjective
  obtain ⟨W, p, q, hpq, -, hLN, hN, hC, F, hFeff, hFc, hFexc, hFamp⟩ :=
    MMP.Mori.RationalMap.IsBirational.exists_isCommonResolution_isRelativelyAmpleCartier_neg sU
      hXn hYn hπp h.isGrothendieckProjective hπ hπY hf h.isOver
  haveI := hLN
  haveI := hN
  haveI := hC
  have hW : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hqY : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rwa [hqY]
  have hpb := hpq.isBirationalMorphism_fst
  have hqb := hpq.isBirationalMorphism_snd
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpb.isDominant
  haveI : IsDominant q := hqb.isDominant
  have hbase : p ≫ π = q ≫ πY := hpq.comp_eq_comp_of_isOver h.isOver
  have hFneg : Divisor.toRDivisor (-F) = -Divisor.toRDivisor F := by
    simp only [toRDivisor_eq_mapCoeffs, map_neg]
  have hFamp' : Flips.IsRelativelyAmple q (-Divisor.toRDivisor F) := by
    rw [← hFneg]
    exact hFamp.isRelativelyAmple_toRDivisor
  have hF0 : 0 ≤ Divisor.toRDivisor F := fun P => by
    have := DivisorWithCoeffs.isEffective_iff_nonneg.mp hFeff P
    change (0 : ℝ) ≤ ((F P : ℤ) : ℝ)
    exact_mod_cast this
  have hFexc' : ∀ P ∈ (Divisor.toRDivisor F).support, IsExceptionalPrimeDivisor sY q P := by
    intro P hP
    refine hFexc P ?_
    intro h0
    refine (Finsupp.mem_support_iff.1 hP) ?_
    simp [toRDivisor_eq_mapCoeffs, DivisorWithCoeffs.coeff_apply, ← DivisorWithCoeffs.coeff_apply,
      h0]
  obtain ⟨pD, hpD, -⟩ := existsUnique_isRCartierPullback p h.isCartierCombination
  have hHc : IsCartierCombination H := by
    obtain ⟨m, r, L, hm, hr, hL, hH⟩ := h.isRelativelyAmple
    exact ⟨m, r, L, fun j => (hL j).1, by rw [hH]; simp only [toRDivisor_eq_mapCoeffs]⟩
  obtain ⟨qH, hqH, -⟩ := existsUnique_isRCartierPullback q hHc
  obtain ⟨-, hres⟩ := h.forall_resolution W p q hW hpq.isGrothendieckProjective_fst hpb
    hpq.exists_isInverse_compHom
  obtain ⟨E, hE0, hEeq, hEle⟩ := hres pD qH hpD hqH
  have hEexc : ∀ P ∈ E.support, IsExceptionalPrimeDivisor sY q P :=
    isExceptionalPrimeDivisor_of_mem_support_aux hXp hU hπ h hpq hF0 hFexc' hFamp' hpD hqH hE0
      hEeq hEle
  have hnoinv := exists_transformPrimeDivisor_eq_some hXn hYn hpq hbase hpD hqH
    h.isRelativelyAmple hE0 hEeq hEexc
  have hφ : IsBirationalContractionOver π πY f :=
    ⟨hπp, h.isGrothendieckProjective, hf, h.isOver,
      isMorphismInCodimOne_of_isOver_of_isGrothendieckProjective hXn h.isGrothendieckProjective
        h.isOver, fun F hF => by
        obtain ⟨P, hP⟩ := hnoinv F
        exact hF P hP⟩
  have hpush := IsBirationalContractionOver.transformDivisor_of_isRCartierPullback hXn hYn hφ hpq
    hpD
  have hqE : Mori.RationalMap.transformDivisor (X := W) q.toRationalMap E = 0 := by
    conv_lhs => rw [← Finsupp.sum_single E]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun P hP => ?_
    have hnone := MMP.ExceptionalTransform.transformPrimeDivisor_eq_none_of_isExceptionalPrimeDivisor'
      sY hYn q (hEexc P hP)
    exact Mori.RationalMap.transformDivisor_single_of_eq_none hnone (E P)
  have hqH' := transformDivisor_of_isRCartierPullback hYn hWq hqb hqH
  have hlin : RDivisor.RLinearlyEquivalentOver (q ≫ πY) pD (qH + E) := by
    rwa [← hbase]
  have key := RDivisor.RLinearlyEquivalentOver.transformDivisor hYn hWq hqb hlin
  rw [map_add, hqH', hqE, add_zero, hpush] at key
  have hM0 : RDivisor.RLinearlyEquivalentOver πY
      (Mori.RationalMap.transformDivisor f D - H) 0 := by
    obtain ⟨k₀, l, r, φ', s, L, hL, e⟩ := key
    exact ⟨k₀, l, r, φ', s, L, hL, by rwa [sub_zero]⟩
  obtain ⟨qM, hqM⟩ := exists_isRCartierPullback_aux (π := πY) q key
  have hqD' : IsRCartierPullback q (Mori.RationalMap.transformDivisor f D) (qH + qM) := by
    have := IsRCartierPullback.smul_add_smul hqH hqM 1 1
    have e : (1 : ℝ) • H + (1 : ℝ) • (Mori.RationalMap.transformDivisor f D - H) =
        Mori.RationalMap.transformDivisor f D := by module
    rw [e] at this
    simpa only [one_smul] using this
  have hqM0 : RDivisor.RLinearlyEquivalentOver (q ≫ πY) qM 0 :=
    RDivisor.RLinearlyEquivalentOver.pullback hM0 hqM (MMP.Fourfold.isRCartierPullback_zero q)
  have hEeq0 : RDivisor.RLinearlyEquivalentOver (q ≫ πY) (pD - (qH + E)) 0 := by
    obtain ⟨k₀, l, r, φ', s, L, hL, e⟩ := hlin
    exact ⟨k₀, l, r, φ', s, L, hL, by rwa [sub_zero]⟩
  have hnt := (rLinearlyEquivalentOver_sub_zero_aux hEeq0 hqM0).isWeilNumericallyEquivalentOver
    (k := ℂ) (sX := p ≫ sX)
  simp only [IsWeilNumericallyEquivalentOver, sub_zero] at hnt
  have hnt' := isNumericallyTrivialOver_of_comp_aux q πY hnt
  have hqM' := transformDivisor_of_isRCartierPullback hYn hWq hqb hqM
  have hpush0 : Mori.RationalMap.transformDivisor q.toRationalMap (pD - (qH + E) - qM) = 0 := by
    rw [map_sub, map_sub, map_add, hpush, hqH', hqE, hqM']
    abel
  have hz : pD - (qH + E) - qM = 0 :=
    IsNumericallyTrivialOver.eq_zero_of_transformDivisor_eq_zero hYn hW hqY hqb hnt' hpush0
  have hE' : pD - (qH + qM) = E := by
    rw [← sub_eq_zero, ← hz]; abel
  have hnp : IsNonPositive sX sY π πY f D :=
    ⟨hφ, W, p, q, hpq, hLN, hN, pD, qH + qM, hpD, hqD', by rw [hE']; exact hE0, fun G hG => by
      rw [hE', DivisorWithCoeffs.coeff_apply] at hG
      exact hEexc G (Finsupp.mem_support_iff.2 hG)⟩
  have hamp := h.isRelativelyAmple
  obtain ⟨ma, ra, La, hma, hra, hLa, hHa⟩ := hamp
  have hid : IsRCartierPullback (𝟙 Y) H H :=
    MMP.KltCompactificationExistence.isRCartierPullback_id' (fun j => (hLa j).1) hHa
  have hsemi : RDivisor.IsSemiampleOver πY (Mori.RationalMap.transformDivisor f D) :=
    ⟨Y, inferInstance, inferInstance, inferInstance, πY, 𝟙 Y, H, H,
      h.isGrothendieckProjective.isProper, inferInstance, Category.id_comp _,
      h.isRelativelyAmple, hid, key⟩
  exact ⟨hYn, hnp, hsemi⟩

end MMP.BCHM.RationalMap
