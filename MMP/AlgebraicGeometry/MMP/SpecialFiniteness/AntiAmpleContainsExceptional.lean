module
public import MMP.AlgebraicGeometry.Divisor.ExceptionalNullDivisor
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleContractedCurve
public import MMP.AlgebraicGeometry.FiberSpace.VerticalFibreDivisor
public import MMP.AlgebraicGeometry.Morphisms.Birational.ExceptionalDivisorCurves
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# An anti-ample divisor contains every exceptional divisor

Let `f : X' ⟶ X` be a proper birational morphism from a normal variety `X'` to a variety `X`
over a field `k`, and let `F ≥ 0` be an `ℝ`-divisor on `X'` such that `-F` is `f`-ample. Every
prime divisor `E` of `X'` which is exceptional over `X` is a component of `F`. Every closed point
of `E` lies on a curve contracted by `f`, and every curve contracted by `f` lies in `Supp F`,
because `F` has negative degree on it while an effective divisor has nonnegative degree on every
curve not contained in its support.

## Main results

* `Flips.IsRelativelyAntiAmple.coeff_ne_zero_of_isExceptionalPrimeDivisor`: every `f`-exceptional
  prime divisor of `X'` has nonzero coefficient in `F`.

## Implementation notes

Projectivity of `f`, normality of `X`, `ℝ`-Cartierness of `F` and `f`-exceptionality of every
component of `F` are assumed in [BCHM] but are not hypotheses of
`Flips.IsRelativelyAntiAmple.coeff_ne_zero_of_isExceptionalPrimeDivisor`. `ℝ`-Cartierness of `F` is
part of `f`-ampleness of `-F` (`Flips.IsRelativelyAmple` is a positive combination of `f`-ample
Cartier divisors), and normality of `X'`, birationality and properness of `f` are clauses of
`Flips.IsExceptionalPrimeDivisor`. When every component of `F` is `f`-exceptional, `Supp F` is
exactly the union of the `f`-exceptional prime divisors.

## References

* [C. Birkar, P. Cascini, C. Hacon and J. McKernan, *Existence of minimal models for varieties
  of log general type*][BCHM]
-/

universe u

open CategoryTheory AlgebraicGeometry

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

namespace MMP.Flips

open MMP.Mori

section Helpers

/-- The fibre of a proper morphism `f` of `k`-schemes over a closed point is proper over `k`. -/
private theorem isProper_fiberι_comp_aux {k : Type u} [Field k] {X Z : Scheme.{u}}
    (sZ : Z ⟶ Spec (.of k)) [LocallyOfFiniteType sZ] (f : X ⟶ Z) [IsProper f] (z : Z)
    (hz : IsClosed ({z} : Set Z)) : IsProper (f.fiberι z ≫ f ≫ sZ) := by
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace sZ
  have : LocallyOfFiniteType (Z.fromSpecResidueField z) :=
    isClosed_singleton_iff_locallyOfFiniteType.mp hz
  have : IsFinite (Z.fromSpecResidueField z ≫ sZ) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have : IsProper (f.fiberToSpecResidueField z) :=
    inferInstanceAs (IsProper (Limits.pullback.snd f (Z.fromSpecResidueField z)))
  rw [Scheme.Hom.fiber_fac_assoc]
  infer_instance

/-- An injective morphism `ι : W ⟶ Y` to a separated `k`-scheme of finite type maps a proper curve
of `W` onto a proper curve of `Y`. -/
private theorem isProperCurve_of_injective_aux {k : Type u} [Field k] {W Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsSeparated sY] [LocallyOfFiniteType sY] (ι : W ⟶ Y)
    (hι : Function.Injective ι) (C : ProperCurve (ι ≫ sY)) : IsProperCurve sY (ι C.point) := by
  have hφsY : (C.ι ≫ ι) ≫ sY = C.ι ≫ ι ≫ sY := Category.assoc _ _ _
  have : AlgebraicGeometry.IsCurve k ((C.ι ≫ ι) ≫ sY) := hφsY ▸ C.isCurve
  have : IsProper ((C.ι ≫ ι) ≫ sY) := by rw [hφsY]; infer_instance
  have hnc : ¬ ∃ z, Set.range (C.ι ≫ ι) = {z} := by
    rintro ⟨z, hz⟩
    have : Subsingleton C.scheme := ⟨fun a b => C.ι.isEmbedding.injective (hι (by
      have ha : (C.ι ≫ ι) a ∈ ({z} : Set Y) := hz ▸ ⟨a, rfl⟩
      have hb : (C.ι ≫ ι) b ∈ ({z} : Set Y) := hz ▸ ⟨b, rfl⟩
      simpa using ha.trans hb.symm))⟩
    have h0 := topologicalKrullDim_zero_of_discreteTopology C.scheme
    rw [C.dim_eq] at h0
    exact absurd h0 (by decide)
  have hker := C.ker_comp ι
  constructor
  · have h1 := (MMP.Mori.isCurve_imageι_comp sY (C.ι ≫ ι) hnc).topologicalKrullDim_eq_one
    change topologicalKrullDim (C.ι ≫ ι).ker.subscheme = 1 at h1
    rwa [hker] at h1
  · have h1 : IsProper ((C.ι ≫ ι).imageι ≫ sY) := isProper_imageι_comp _ sY
    change IsProper ((C.ι ≫ ι).ker.subschemeι ≫ sY) at h1
    rwa [hker] at h1

/-- **A proper curve contracted by `f` through a point with a generization in its fibre.** Let
`f : Y ⟶ X` be a proper morphism of `k`-schemes, with `X` of finite type and `Y` separated of
finite type, `w` a closed point of `Y` and `c ≠ w` a generization of `w` with `f c = f w`. Then
there is a proper curve `C` of `Y` contracted by `f` whose generic point specializes to `w`. -/
private theorem exists_properCurve_isContractedBy_of_specializes {k : Type u} [Field k]
    {X Y : Scheme.{u}} (f : Y ⟶ X) (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX]
    [IsSeparated (f ≫ sX)] [LocallyOfFiniteType (f ≫ sX)]
    [IsProper f] {c w : Y} (hcw : c ⤳ w) (hne : c ≠ w) (hw : IsClosed ({w} : Set Y))
    (hfc : f c = f w) :
    ∃ C : ProperCurve (f ≫ sX), C.IsContractedBy f ∧ C.point ⤳ w := by
  have hxc : IsClosed ({f w} : Set X) := by simpa using f.isClosedMap _ hw
  let ι := f.fiberι (f w)
  have hsF : IsProper (ι ≫ f ≫ sX) := isProper_fiberι_comp_aux sX f (f w) hxc
  haveI : IsLocallyNoetherian (f.fiber (f w)) :=
    LocallyOfFiniteType.isLocallyNoetherian (ι ≫ f ≫ sX)
  have hrι : Set.range ι = f ⁻¹' {f w} := f.range_fiberι (f w)
  obtain ⟨η', hη'⟩ : c ∈ Set.range ι := hrι ▸ (show f c ∈ ({f w} : Set X) from hfc)
  obtain ⟨p', hp'⟩ : w ∈ Set.range ι := hrι ▸ (show f w ∈ ({f w} : Set X) from rfl)
  have hemb : Topology.IsEmbedding ι := ι.isEmbedding
  have hη'p' : η' ⤳ p' := by
    rwa [← hemb.isInducing.specializes_iff, hη', hp']
  have hp'c : IsClosed ({p'} : Set (f.fiber (f w))) := by
    have : ({p'} : Set (f.fiber (f w))) = ι ⁻¹' {w} := by
      ext z
      simp [← hp', hemb.injective.eq_iff]
    rw [this]
    exact hw.preimage ι.continuous
  obtain ⟨y, -, hyp', -, hyC⟩ := MMP.Fourfold.exists_isProperCurve_of_specializes
    (ι ≫ f ≫ sX) hη'p' hp'c hp'c (Set.mem_singleton p')
    (fun h => hne (hη'.symm.trans ((congrArg ι (Set.mem_singleton_iff.mp h)).trans hp')))
  let C' : ProperCurve (ι ≫ f ≫ sX) := ⟨y, hyC⟩
  let C : ProperCurve (f ≫ sX) :=
    ⟨ι y, isProperCurve_of_injective_aux (f ≫ sX) ι hemb.injective C'⟩
  have hrange : Set.range (C'.ι ≫ ι) = closure {ι y} := C'.range_comp ι rfl
  have hclF : closure {ι y} ⊆ f ⁻¹' {f w} := by
    rw [← hrange, ← hrι]
    rintro _ ⟨z, rfl⟩
    exact ⟨C'.ι z, by simp⟩
  have h2 : f (ι y) = f w := hclF (subset_closure rfl)
  refine ⟨C, fun x hx => (hclF hx).trans h2.symm, ?_⟩
  have := hyp'.map ι.continuous
  rwa [hp'] at this

/-- An `f`-ample Cartier divisor has positive degree on every proper curve contracted by `f`. -/
private theorem degreeOn_pos_of_isRelativelyAmpleCartier_aux {k : Type u} [Field k]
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

/-- The generic point of a prime divisor `E` lies outside the support of every divisor in which
`E` has coefficient zero. -/
private theorem genericPoint_notMem_supp_of_coeff_eq_zero_aux {R : Type*} [Zero R]
    {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] {D : DivisorWithCoeffs R Y}
    {E : MMP.Mori.PrimeDivisor Y} (hDE : D.coeff E = 0) : E.genericPoint ∉ D.supp := by
  intro h
  obtain ⟨E', hE', hmem⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  rw [MMP.Threefold.Mori.primeDivisor_eq_of_genericPoint_mem_support E' E hmem] at hE'
  exact hE' hDE

end Helpers

/-- A closed point is not a generization `c` whose closure `curveSubschemeAt c` is a curve. -/
theorem ne_of_topologicalKrullDim_curveSubschemeAt_eq_one {Y : Scheme.{u}} {c w : Y}
    (hw : IsClosed ({w} : Set Y)) (hdim : topologicalKrullDim (curveSubschemeAt c) = 1) :
    c ≠ w := by
  intro h
  have hc : IsClosed ({c} : Set Y) := h ▸ hw
  have : Subsingleton (curveSubschemeAt c) :=
    ⟨fun a b => (curveSubschemeAtι c).isClosedEmbedding.injective (by
      have ha : curveSubschemeAtι c a ∈ closure ({c} : Set Y) :=
        (range_curveSubschemeAtι c) ▸ ⟨a, rfl⟩
      have hb : curveSubschemeAtι c b ∈ closure ({c} : Set Y) :=
        (range_curveSubschemeAtι c) ▸ ⟨b, rfl⟩
      rw [hc.closure_eq] at ha hb
      exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)⟩
  have h0 := topologicalKrullDim_zero_of_discreteTopology (curveSubschemeAt c)
  rw [hdim] at h0
  exact absurd h0 (by decide)

/-- In a Jacobson space, an open set `U` with `η ∈ closure (U ∩ closure {η})` contains a closed
point of `closure {η}` outside any closed set `S` not containing `η`. -/
theorem exists_isClosed_singleton_mem_inter_closure_of_notMem {Y : Type*} [TopologicalSpace Y]
    [JacobsonSpace Y] {U S : Set Y} {η : Y} (hU : IsOpen U) (hS : IsClosed S)
    (hη : η ∈ closure (U ∩ closure {η})) (hηS : η ∉ S) :
    ∃ w, w ∈ U ∧ w ∈ closure {η} ∧ w ∉ S ∧ IsClosed ({w} : Set Y) := by
  obtain ⟨z, hzU, hzE⟩ : (U ∩ closure {η}).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, closure_empty] at hη
    exact hη
  have hηU : η ∈ U := (specializes_iff_mem_closure.mpr hzE).mem_open hU hzU
  obtain ⟨w, ⟨⟨hwU, hwE⟩, hwS⟩, hwc⟩ : (U ∩ closure {η} ∩ Sᶜ ∩ closedPoints Y).Nonempty :=
    nonempty_inter_closedPoints ⟨η, ⟨hηU, subset_closure rfl⟩, hηS⟩
      ((hU.isLocallyClosed.inter isClosed_closure.isLocallyClosed).inter
        hS.isOpen_compl.isLocallyClosed)
  exact ⟨w, hwU, hwE, hwS, mem_closedPoints_iff.mp hwc⟩

/-- An effective `ℝ`-divisor `F` with `-F` `f`-ample has no proper curve contracted by `f` which
is not contained in its support. -/
theorem IsRelativelyAntiAmple.false_of_isContractedBy_of_notMem_supp {k : Type u} [Field k]
    {X X' : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {f : X' ⟶ X} [IsLocallyNoetherian X']
    [IsNormal X'] [CompactSpace X'] [QuasiCompact (f ≫ sX)] (hY : IsNormalVariety k (f ≫ sX))
    {F : RDivisor X'} (hF0 : 0 ≤ F) (hF : IsRelativelyAntiAmple f F) (C : ProperCurve (f ≫ sX))
    (hCc : C.IsContractedBy f) (hCnot : C.point ∉ F.supp) : False := by
  obtain ⟨m, r, L, hm, hr, hL, hLs⟩ := hF
  have hLc : ∀ j, (L j).IsCartier := fun j => (hL j).1
  have hFeq : F = ∑ j, (-r j) • Divisor.toRDivisor (L j) := by
    rw [← neg_neg F, hLs]
    simp [neg_smul, Finset.sum_neg_distrib]
  have hFcc : IsCartierCombination F := ⟨m, fun j => -r j, L, hLc, hFeq⟩
  have hFeff : F.IsEffective := DivisorWithCoeffs.isEffective_iff_nonneg.mpr hF0
  choose d hd using fun j => exists_isCartierIntersectionNumber C (L j) (hLc j)
  have hdpos : ∀ j, 0 < d j := fun j => by
    rw [(hd j).eq_degreeOn]
    exact degreeOn_pos_of_isRelativelyAmpleCartier_aux f (hL j) (hLc j) C hCc
  have h0 := IsRIntersectionNumber.nonneg_of_isEffective k (f ≫ sX) hY F hFcc hFeff C hCnot
    (fun j => -r j) L ⟨hLc, d, hFeq, hd, rfl⟩
  have hpos : 0 < ∑ j, r j * (d j : ℝ) :=
    Finset.sum_pos (fun j _ => mul_pos (hr j) (by exact_mod_cast hdpos j))
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  simp only [neg_mul, Finset.sum_neg_distrib] at h0
  linarith

/-- **An anti-ample effective divisor contains every exceptional divisor.** Let `f : X' ⟶ X` be a
morphism to a variety `X` over `k` and `F ≥ 0` an `ℝ`-divisor on `X'` with `-F` `f`-ample. Then
every prime divisor `E` of `X'` exceptional over `X` (so `X'` is a normal variety and `f` is
proper birational) is a component of `F`. -/
@[mmp "lem_bsl_antiample_support"]
public theorem IsRelativelyAntiAmple.coeff_ne_zero_of_isExceptionalPrimeDivisor
    {k : Type u} [Field k] {X X' : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    (hX : AlgebraicGeometry.IsVariety k sX) {f : X' ⟶ X}
    [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] {F : RDivisor X'}
    (hF0 : 0 ≤ F) (hF : IsRelativelyAntiAmple f F) {E : Mori.PrimeDivisor X'}
    (hE : IsExceptionalPrimeDivisor sX f E) :
    F.coeff E ≠ 0 := by
  intro hcoeff
  obtain ⟨hY, hfb, hp, hexc⟩ := hE
  haveI := hp
  have hYv : AlgebraicGeometry.IsVariety k (f ≫ sX) := hY.1
  haveI : IsIntegral X' := hYv.toIsIntegral
  haveI : IsSeparated (f ≫ sX) := hYv.toIsSeparated
  haveI : LocallyOfFiniteType (f ≫ sX) := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact (f ≫ sX) := hYv.toQuasiCompact
  haveI : IsIntegral X := hX.toIsIntegral
  haveI : LocallyOfFiniteType sX := hX.toLocallyOfFiniteType
  haveI : JacobsonSpace X' := LocallyOfFiniteType.jacobsonSpace (f ≫ sX)
  haveI : MMP.Mori.IsVariety k sX := hX
  haveI : MMP.Mori.IsVariety k (f ≫ sX) := hYv
  obtain ⟨n, hn⟩ :=
    Helpers_lem_bqp_exceptional_contracted.exists_nat_topologicalKrullDim (f ≫ sX)
  have hnX : topologicalKrullDim X = n :=
    (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (f ≫ sX) hfb).trans hn
  have hexc' : topologicalKrullDim (closure ({f E.genericPoint} : Set X)) + 2 ≤ n := by
    rw [← hnX]
    unfold ProperDivisorOver.IsExceptional at hexc
    rw [ProperDivisorOver.center_eq_toDivisorOver_center,
      DivisorOver.center_eq_closure_genericPoint] at hexc
    exact hexc
  have hZ : E.support = closure {E.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure E
  have hgen : E.genericPoint ∈ E.support := by rw [hZ]; exact subset_closure rfl
  have himg : f '' E.support = closure {f E.genericPoint} := by
    rw [hZ, ← f.isClosedMap.closure_image_eq_of_continuous f.continuous, Set.image_singleton]
  obtain ⟨U, hUd, hUc⟩ := MMP.Mori.PrimeDivisor.exists_dense_open_forall_exists_curve
    (sW := f ≫ sX) (sX := sX) (sY := f ≫ sX) hYv hX hYv f (𝟙 X') rfl (Category.id_comp _) n hn hn
    E (himg ▸ hexc') ⟨E, by ext x; simp⟩
  have hη : E.genericPoint ∈ closure ((U : Set X') ∩ closure {E.genericPoint}) := by
    have := hUd hgen
    rwa [hZ] at this
  obtain ⟨w, hwU, hwE, hwF, hwcl⟩ := exists_isClosed_singleton_mem_inter_closure_of_notMem
    U.isOpen F.supp.isClosed hη (genericPoint_notMem_supp_of_coeff_eq_zero_aux hcoeff)
  obtain ⟨c, -, hwcl', hcdim, hcsub, -⟩ := hUc w ⟨hwU, by rw [hZ]; exact hwE⟩ hwcl
  have hcw : c ⤳ w := specializes_iff_mem_closure.mpr hwcl'
  have hfc : f c = f w := hcsub ⟨c, subset_closure rfl, rfl⟩ ⟨w, hwcl', rfl⟩
  obtain ⟨C, hCc, hCw⟩ := exists_properCurve_isContractedBy_of_specializes f sX hcw
    (ne_of_topologicalKrullDim_curveSubschemeAt_eq_one hwcl hcdim) hwcl hfc
  exact IsRelativelyAntiAmple.false_of_isContractedBy_of_notMem_supp hY hF0 hF C hCc
    fun h => hwF (hCw.mem_closed F.supp.isClosed h)

end MMP.Flips
