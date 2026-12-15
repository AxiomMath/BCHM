module
public import MMP.AlgebraicGeometry.MMP.AmpleModel.AmpleModelFixedPartExceptional
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Singularities.LogResolution.AntiAmpleCommonResolution
public import MMP.AlgebraicGeometry.Morphisms.Birational.ExceptionalDivisorCurves
public import MMP.AlgebraicGeometry.Morphisms.Birational.MorphismInCodimOne
public import MMP.AlgebraicGeometry.Divisor.Birational.StrictTransform
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Singularities.ExceptionalPullback
public import MMP.AlgebraicGeometry.MMP.Fourfold.TerminalChain.ComparisonLemmas
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.Basic

/-!
# The push-forward under a birational ample model

Let `π : X ⟶ U` be a morphism of normal projective complex varieties, `D` an `ℝ`-Cartier divisor
on `X`, and `f : X ⤏ Y` a birational map over `U` to a normal variety `Y` projective over `U`
via `π_Y : Y ⟶ U`. If `f`, together with an `ℝ`-divisor `H` on `Y`, is an ample model of `D` over
`U`, then the push-forward `f_* D` is `ℝ`-linearly equivalent to `H` over `U`.

On a common resolution `p : W ⟶ X`, `q : W ⟶ Y` of `f` carrying an effective `q`-anti-ample
divisor exceptional over `Y`, one has `p^* D ∼_{ℝ,U} q^* H + E` with `E ≥ 0` an `ℝ`-divisor
every component of which is exceptional over `Y`. Pushing forward along `q` gives
`f_* D = q_* p^* D ∼_{ℝ,U} q_* (q^* H + E) = H`.

## Main results

* `BCHM.RationalMap.IsAmpleModel.rLinearlyEquivalentOver_transformDivisor`: for a birational
  ample model `(f, H)` of `D` over `U`, `f_* D ∼_{ℝ,U} H`.

## Implementation notes

All schemes are varieties over `ℂ` through their structure morphisms `s_X`, `s_Y`, `s_U` to
`Spec ℂ`, and `π`, `π_Y` are morphisms over `ℂ`: `π ≫ s_U = s_X` and `π_Y ≫ s_U = s_Y`. The
push-forward `f_*` is the birational transform `Mori.RationalMap.transformDivisor`. That `f` is
a map over `U`, that `Y` is a normal variety, that `π_Y` is projective, that `D` is `ℝ`-Cartier
and that `H` is `ℝ`-Cartier (indeed ample over `U`) are all part of
`BCHM.RationalMap.IsAmpleModel`. The ground field is `ℂ` because the proof uses resolution of
singularities.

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
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h2 := MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some h1 (g'.compHom q) hrep
      hg'P
    rw [h2, hη]
    rfl
  · refine transformPrimeDivisor_eq_some_of_genericPoint_eq' (g'.compHom q) hrep hg'P ?_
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
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure G,
    ← f.isClosedMap.closure_image_eq_of_continuous f.continuous, Set.image_singleton]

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
  haveI : Mori.IsVariety k (q ≫ sY) := by rw [hqY]; exact hWv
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

/-- **The push-forward under a birational ample model.** Let `π : X ⟶ U` be a morphism of normal
projective complex varieties and `f : X ⤏ Y` a birational map over `U`, with `π_Y : Y ⟶ U`. If
`f`, together with `H`, is an ample model of the `ℝ`-divisor `D` over `U`, then
`f_* D ∼_{ℝ,U} H`. -/
@[mmp "lem_bcv_ample_iv_b_pushforward"]
public theorem IsAmpleModel.rLinearlyEquivalentOver_transformDivisor {X Y U : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    (hXn : IsNormalVariety ℂ sX) (hXp : Mori.IsProjectiveVariety ℂ sX)
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπ : π ≫ sU = sX) (hπY : πY ≫ sU = sY)
    {f : X.RationalMap Y} (hf : Mori.RationalMap.IsBirational f)
    {D : RDivisor X} {H : RDivisor Y} (h : IsAmpleModel sX sY π πY f D H) :
    RDivisor.RLinearlyEquivalentOver πY (Mori.RationalMap.transformDivisor f D) H := by
  classical
  have hYn : IsNormalVariety ℂ sY := h.isNormalVariety
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := hXn.1
  haveI hUv : AlgebraicGeometry.IsVariety ℂ sU := hUn.1
  haveI hYv : AlgebraicGeometry.IsVariety ℂ sY := hYn.1
  haveI : IsNormal U := hUn.2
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
    h.isExceptionalPrimeDivisor_of_mem_support hXp hUp hπ hpq hF0 hFexc' hFamp' hpD hqH hE0 hEeq
      hEle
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
  exact key

end MMP.BCHM.RationalMap
