module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfPlFlips
public import MMP.AlgebraicGeometry.MMP.Induction.SpecialFiniteness
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.NeutralModel
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedBaseLocus
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.LogResolutionTriple
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamily
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.MMP.Termination.SpecialScalingTerminates
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamilyExists
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.AddGeneralAmpleDlt
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleRoundDown
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.AddGeneralAmpleNonKltCentres
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Positivity.BigPushforwardContraction
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardRelativeLinearEquivalence
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionComp
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardComp
public import MMP.AlgebraicGeometry.Positivity.BoundaryLinearity
public import MMP.AlgebraicGeometry.Singularities.Snc.OpenImmersion
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyExistence
public import MMP.AlgebraicGeometry.Resolution.SncPreservingLogResolution
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.Positivity.RelativeNefSum
public import MMP.AlgebraicGeometry.Singularities.Snc.SupportSubset
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreLift
public import MMP.AlgebraicGeometry.Divisor.Birational.CanonicalPushforward
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreDominatedPoint
public import MMP.AlgebraicGeometry.GenericFibre.Cartier
public import MMP.AlgebraicGeometry.Morphisms.Birational.StrictTransformPrime
public import MMP.AlgebraicGeometry.Singularities.Dlt.GenericLogSmoothCriterionAux

/-!
# Neutral models of log smooth pairs

Suppose that the existence of pl flips (`BCHM.ExistenceOfPlFlips`) and special finiteness
(`BCHM.SpecialFiniteness`) hold in dimension `n ≥ 1`. Let `U` be a normal projective variety,
`π : X ⟶ U` a projective morphism from a variety `X` of dimension `n`, `(X, Δ = A + B)` a dlt pair
with `A ≥ 0` big over `U` and `B ≥ 0`, and `D ≥ 0` an `ℝ`-divisor on `X` such that

1. `K_X + Δ ∼_{ℝ,U} D`;
2. `(X, G)` is log smooth, where `G` is the reduced divisor with support `Supp (Δ + D)`;
3. `𝐁₊(A/U)` contains no non-klt centre of `(X, G)`;
4. no component of `A` is a component of `⌊Δ⌋` or of `D`.

Then `(X, Δ)` has a neutral model over `U` with respect to `A` and `D`.

The proof is by induction on the number of components of `D` which are not components of `⌊Δ⌋`.
When there are none, one adds a general ample divisor `H` making `K_X + Δ + H` ample over `U` and
runs the special minimal model program with scaling of `H`. Otherwise one raises the coefficients
of `Δ` along the remaining components of `D` until one of them reaches `1`, takes a neutral model
of the new pair by induction, and runs a special minimal model program with scaling on it.

## Main results

* `BCHM.ExistenceOfPlFlips.exists_isNeutralModel_of_isLogSmooth`: under the hypotheses above,
  `(X, Δ)` has a neutral model over `U` with respect to `A` and `D`.

## Implementation notes

The varieties are over `ℂ`, in `Scheme.{0}`, as in `BCHM.ExistenceOfPlFlips` and
`BCHM.SpecialFiniteness`; `U` is a normal projective variety, `π` is projective and lies over `ℂ`,
and so does `π_Y : Y ⟶ U`. The dimension of `X` is recorded by a canonical divisor `K` of dimension
`n` (`Mori.Divisor.IsCanonicalDivisor` contains `dim X = n`), which is also the canonical divisor
in `BCHM.RationalMap.IsNeutralModel`.

The boundary is written `A + B`, and `G` is `Intersection.reducedDivisor (A + B + D)`, viewed as
an `ℝ`-divisor. A component of an `ℝ`-divisor is a prime divisor in its support, so condition (4)
is the disjointness of the support of `A` from those of `⌊A + B⌋`
(`Mori.DivisorWithCoeffs.roundDown`) and of `D`. "`𝐁₊(A/U)` contains no non-klt centre of `(X, G)`"
says that no `Z` with `BCHM.IsNonKltCentre sX G Z` is contained in `𝐁₊(A/U)`.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), §5
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- The birational transform of a divisor commutes with regarding it as an `ℝ`-divisor. -/
private theorem transformDivisor_toRDivisor_apply' {Y₀ Y : Scheme.{0}} (φ : Y₀.RationalMap Y)
    (D : Divisor Y₀) (P : Mori.PrimeDivisor Y) :
    (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D)) P =
      ((Mori.RationalMap.transformDivisor φ D P : ℤ) : ℝ) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp only [map_add, Finsupp.add_apply, h, h', Int.cast_add]
  | single Q r =>
    have e : Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := by
      simp [Divisor.toRDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom,
        DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single]
    rw [e]
    cases hQ : Mori.RationalMap.transformPrimeDivisor φ Q with
    | none =>
      rw [Mori.RationalMap.transformDivisor_single_of_eq_none hQ,
        Mori.RationalMap.transformDivisor_single_of_eq_none hQ]
      simp
    | some E =>
      rw [Mori.RationalMap.transformDivisor_single_of_eq_some hQ,
        Mori.RationalMap.transformDivisor_single_of_eq_some hQ]
      by_cases h : E = P
      · subst h; simp
      · simp [Finsupp.single_apply, h]

section LogResolutionAux

open MMP.Intersection MMP.Resolution

/-- A partial isomorphism representing the rational map of `f` agrees with `f` on its source. -/
private theorem source_ι_comp_eq_of_toRationalMap_eq' {X Y : Scheme.{0}} [IsReduced Y]
    [IsSeparated (X ↘ ⊤_ Scheme)] (f : Y ⟶ X) (e : Y.PartialIso X)
    (he : e.toRationalMap = f.toRationalMap) : e.source.ι ≫ f = e.iso.hom ≫ e.target.ι :=
  ((Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
    (Scheme.PartialMap.toRationalMap_eq_iff.mp he)).symm

/-- A representative `g` of the inverse of a birational morphism `f` is a section of `f` on its
domain. -/
private theorem apply_hom_eq_of_isInverse' {X Y : Scheme.{0}} [IsReduced Y] [IsReduced X]
    [IsSeparated (X ↘ ⊤_ Scheme)] (f : Y ⟶ X) (e : Y.PartialIso X)
    (he : e.toRationalMap = f.toRationalMap) (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = e.symm.toRationalMap) {x : X} (hx : x ∈ g'.domain) :
    f (g'.hom ⟨x, hx⟩) = x := by
  have h1 : (g'.compHom f).toRationalMap = (Scheme.PartialMap.id X).toRationalMap := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg', ← Scheme.RationalMap.compHom_toRationalMap,
      Scheme.PartialMap.toRationalMap_eq_iff,
      Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)]
    change e.iso.inv ≫ e.source.ι ≫ f = e.target.ι ≫ 𝟙 X
    rw [source_ι_comp_eq_of_toRationalMap_eq' f e he, Iso.inv_hom_id_assoc, Category.comp_id]
  have h2 := MMP.Positivity.PartialMap.hom_apply_eq_of_toRationalMap_eq
    (g := g'.compHom f) (g' := Scheme.PartialMap.id X) h1 hx trivial
  change (g'.hom ≫ f) ⟨x, hx⟩ = (X.topIso.hom ≫ 𝟙 X) ⟨x, trivial⟩ at h2
  refine (Scheme.Hom.comp_apply _ _ _).symm.trans (h2.trans ?_)
  rw [Category.comp_id, Scheme.topIso_hom]
  rfl

/-- A prime divisor with a nonzero coefficient in the linear extension of a partial map `φ` is the
image of a prime divisor in the support. -/
private theorem exists_mem_support_of_mapPrimeDivisors_ne_zero' {X Y : Scheme.{0}} {R : Type*}
    [AddCommMonoid R] {φ : MMP.Mori.PrimeDivisor X → Option (MMP.Mori.PrimeDivisor Y)}
    {D : DivisorWithCoeffs R X} {P : MMP.Mori.PrimeDivisor Y}
    (h : DivisorWithCoeffs.mapPrimeDivisors φ D P ≠ 0) : ∃ Γ ∈ D.support, φ Γ = some P := by
  classical
  by_contra hne
  push Not at hne
  refine h ?_
  conv_lhs => rw [← Finsupp.sum_single D]
  rw [Finsupp.sum, map_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun Γ hΓ => ?_
  rw [DivisorWithCoeffs.mapPrimeDivisors_single]
  rcases hφ : φ Γ with _ | P'
  · rfl
  · have hP' : P' ≠ P := fun he => hne Γ hΓ (by rw [hφ, he])
    exact Finsupp.single_eq_of_ne' hP'

/-- The strict transform of a component `Γ` of `D` under a birational morphism `f` lies over
`Γ`: a prime divisor in the support of `f⁻¹_* D` lies in `f⁻¹(Supp D)`. -/
private theorem support_subset_preimage_of_birationalInverseTransform_ne_zero' {X Y : Scheme.{0}}
    [IsReduced Y] [IsReduced X] [IsSeparated (X ↘ ⊤_ Scheme)] [IsSeparated (Y ↘ ⊤_ Scheme)]
    {R : Type*} [AddCommMonoid R] (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    {D : DivisorWithCoeffs R X} {P : MMP.Mori.PrimeDivisor Y}
    (h : (MMP.Flips.birationalInverseTransform f hf D).coeff P ≠ 0) :
    ∃ Γ ∈ D.support, (P.support : Set Y) ⊆ f ⁻¹' (Γ.support : Set X) := by
  obtain ⟨Γ, hΓ, hΓP⟩ := exists_mem_support_of_mapPrimeDivisors_ne_zero' h
  refine ⟨Γ, hΓ, ?_⟩
  obtain ⟨e, he, he'⟩ := hf.isInverse_inverse
  have hle : RationalMap.transform (RationalMap.IsBirational.inverse hf) Γ.idealSheaf.support ≤
      ⟨f ⁻¹' (Γ.idealSheaf.support : Set X),
        Γ.idealSheaf.support.isClosed.preimage f.continuous⟩ := by
    refine RationalMap.transform_le_iff.mpr fun g hg => ?_
    rintro _ ⟨q, hq, rfl⟩
    change f (g.hom ⟨q.1, q.2⟩) ∈ (Γ.idealSheaf.support : Set X)
    rw [apply_hom_eq_of_isInverse' f e he g (hg.trans he'.symm) q.2]
    exact hq
  rwa [RationalMap.support_transformPrimeDivisor hΓP]

/-- A scheme separated over a separated scheme is separated. -/
private lemma isSeparated_terminal_from_of_isSeparated' {X S : Scheme.{0}} (s : X ⟶ S)
    [IsSeparated s] [IsSeparated (S ↘ ⊤_ Scheme)] : IsSeparated (X ↘ ⊤_ Scheme) := by
  rw [show (X ↘ ⊤_ Scheme) = s ≫ (S ↘ ⊤_ Scheme) from Limits.terminal.hom_ext _ _]
  infer_instance

/-- A resolution which is snc along `Ex(f) ∪ f⁻¹(⋃_{Γ ∈ S} Γ)` is a log resolution of every
boundary `D` supported on the components `S`. -/
private theorem isLogResolution_of_isSNCClosedSubset_rdivisor' [PerfectField ℂ]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X]
    [LocallyOfFiniteType sX] {n : ℕ} (hn : topologicalKrullDim X = n) {D : RDivisor X}
    (S : Finset (MMP.Mori.PrimeDivisor X)) (hDS : D.support ⊆ S)
    (hlv : MMP.Flips.IsLogVariety ℂ sX D) {Y : Scheme.{0}} {f : Y ⟶ X}
    (hres : IsResolutionOfVariety sX f)
    (hsnc : IsSNCClosedSubset (f ≫ sX) ((Mori.exceptionalSet f : Set Y) ∪
      f ⁻¹' (S.sup fun E => (E.idealSheaf.support : Set X)))) :
    MMP.Flips.IsLogResolution sX D f := by
  classical
  have hf : IsBirationalMorphism f := hres.isBirationalMorphism
  have : IsSeparated sX := hres.isVariety.toIsSeparated
  have := isSeparated_terminal_from_of_isSeparated' sX
  have := hres.isVariety_source
  have : IsIntegral Y := AlgebraicGeometry.IsVariety.toIsIntegral (k := ℂ) (f := f ≫ sX)
  have := isSeparated_terminal_from_of_isSeparated' (f ≫ sX)
  set T := MMP.Flips.birationalInverseTransform f hf D
  have hsub : ∀ P, T.coeff P ≠ 0 ∨ MMP.Flips.IsExceptionalPrimeDivisor sX f P →
      (P.support : Set Y) ⊆ (Mori.exceptionalSet f : Set Y) ∪
        f ⁻¹' (S.sup fun E => (E.idealSheaf.support : Set X)) := by
    rintro P (hP | ⟨hY, hf', hp, hEx⟩)
    · obtain ⟨Γ, hΓ, hPΓ⟩ :=
        support_subset_preimage_of_birationalInverseTransform_ne_zero' f hf hP
      exact hPΓ.trans fun y hy => Or.inr <|
        (Finset.le_sup (f := fun E : MMP.Mori.PrimeDivisor X => (E.idealSheaf.support : Set X))
          (hDS hΓ)) hy
    · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      refine closure_minimal (Set.singleton_subset_iff.mpr (Or.inl ?_)) hsnc.1
      rw [SetLike.mem_coe, mem_exceptionalSet]
      exact fun hV => not_isExceptional_of_mem_biregularLocus hn
        (MMP.Flips.ProperDivisorOver.mk ⟨Y, f, hY, hf', P⟩ hp) hV hEx
  have hSfin : {P | T.coeff P ≠ 0 ∨ MMP.Flips.IsExceptionalPrimeDivisor sX f P}.Finite :=
    (finite_setOf_support_subset hsnc).subset hsub
  have : Smooth (f ≫ sX) := MMP.Threefold.Resolution.smooth_of_isSmoothScheme hres.isSmoothScheme
  have hGsnc := isSNC_reducedDivisorOf_of_mem_componentsOf
    (exists_isRegularSystemOfParameters_of_smooth (f ≫ sX)) hsnc hSfin.toFinset
    fun P hP => support_mem_componentsOf hsnc P (hsub P (hSfin.mem_toFinset.mp hP))
  refine ⟨hlv, hres.isVariety_source, hres.isSmoothScheme, hres.isProjective.isProper, hf,
    reducedDivisorOf hSfin.toFinset, fun P => ?_, fun P => ?_, fun P => ?_, hGsnc.1,
    fun p _ => hGsnc.2 p⟩
  · rw [MMP.Intersection.coeff_reducedDivisorOf]
    split_ifs <;> simp
  · rw [MMP.Intersection.coeff_reducedDivisorOf]
    split_ifs with h
    · exact iff_of_true rfl (hSfin.mem_toFinset.mp h)
    · exact iff_of_false (by decide) (h ∘ hSfin.mem_toFinset.mpr)
  · rw [MMP.Intersection.coeff_reducedDivisorOf]
    split_ifs <;> simp

/-- If the reduced divisor on the components of the restriction `Δ|_U` is snc, the preimage of
`Supp Δ` in `U` is an snc closed subset of `U`. -/
private theorem isSNCClosedSubset_preimage_of_isSNC_reducedDivisorOf'' {k : Type} [Field k]
    {X : Scheme.{0}} (sX : X ⟶ Spec (.of k)) (U : X.Opens) (Δ : RDivisor X)
    (h : (reducedDivisorOf (Δ.restrictOpen U).support).IsSNC (U.ι ≫ sX)) :
    IsSNCClosedSubset (U.ι ≫ sX)
      (U.ι ⁻¹' (Δ.support.sup fun E => (E.idealSheaf.support : Set X))) := by
  classical
  have hS := MMP.Fourfold.SNCWeight.PrimeDivisorUnion.isSNCClosedSubset_of_isSNC _ h
  rw [MMP.Intersection.support_reducedDivisorOf] at hS
  convert hS using 1
  ext x
  simp only [Set.mem_preimage, Finset.sup_set_eq_biUnion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨E, hE, hxE⟩
    obtain ⟨F, rfl⟩ :=
      MMP.Threefold.Mori.OpenRestriction.exists_primeDivisorMap_eq_of_mem_support U.ι E x hxE
    refine ⟨F, ?_,
      (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι F x).mp hxE⟩
    rwa [Finsupp.mem_support_iff] at hE ⊢
  · rintro ⟨F, hF, hxF⟩
    refine ⟨OpenWeilRestriction.primeDivisorMap U.ι F, ?_,
      (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι F x).mpr hxF⟩
    rwa [Finsupp.mem_support_iff] at hF ⊢

end LogResolutionAux

/-- **Triples with an isomorphism over the log smooth locus.** For a reduced divisor `G` on a
normal variety `X` over `ℂ` there is a triple `(f, Σ, G)` such that `f` is an isomorphism over
every open set on which `(V, G|_V)` is log smooth. -/
private theorem exists_triple' {n : ℕ} (hn : topologicalKrullDim X = n)
    (hX : IsNormalVariety ℂ sX) {G : Divisor X} (hG : MMP.Intersection.IsReducedEffective G) :
    ∃ t : LogResolutionTriple sX, t.G = G ∧ ∀ V : X.Opens,
      IsLogSmooth (V.ι ≫ sX) (DivisorWithCoeffs.restrictOpen V (Divisor.toRDivisor t.G)) →
        IsIso (t.f ∣_ V) := by
  classical
  have hbd : IsBoundary (Divisor.toRDivisor G) := fun P => by
    rcases hG P with h | h <;> simp [Divisor.coeff_toRDivisor, h]
  obtain ⟨Y, f, hres, -, hsnc, hiso⟩ :=
    MMP.Resolution.exists_isLogResolution_isIso_restrict_of_isSNCClosedSubset sX hX
      (Divisor.toRDivisor G).support
  have hres' := isLogResolution_of_isSNCClosedSubset_rdivisor' hn
    (D := Divisor.toRDivisor G) (Divisor.toRDivisor G).support subset_rfl ⟨hX, hbd⟩ hres hsnc
  obtain ⟨-, -, -, -, hf, G', h01, hiff, hsnc'⟩ := id hres'
  let t : LogResolutionTriple sX :=
    { Y := Y, f := f, sigma := G', G := G, isReducedEffective_G := hG,
      isLogResolution := hres', isSNCDivisor_sigma := hsnc',
      coeff_sigma_eq_one_of_isExceptional := fun P hP => by
        rcases h01 P with h | h
        · exact absurd ((hiff P).2 (Or.inr hP)) (by rw [h]; norm_num)
        · exact h
      coeff_sigma_eq_one_of_birationalInverseTransform := fun hf' P hP => by
        have hP' : (birationalInverseTransform f hf' (Divisor.toRDivisor G)).coeff P ≠ 0 := by
          change (Mori.RationalMap.transformDivisor _ (Divisor.toRDivisor G)) P ≠ 0
          rw [transformDivisor_toRDivisor_apply']
          exact_mod_cast hP
        rcases h01 P with h | h
        · exact absurd ((hiff P).2 (Or.inl hP')) (by rw [h]; norm_num)
        · exact h }
  refine ⟨t, rfl, fun V hV => ?_⟩
  have hsmU := hV.isSmoothScheme
  have hvarU : AlgebraicGeometry.IsVariety ℂ (V.ι ≫ sX) := hV.isLogPair.isNormalVariety.1
  haveI : CompactSpace V := hvarU.toQuasiCompact.compactSpace_of_compactSpace
  have hsncU := MMP.Flips.IsSNCDivisor.isSNC hvarU hsmU hV.isSNCDivisor
  exact hiso V hsmU
    (isSNCClosedSubset_preimage_of_isSNC_reducedDivisorOf'' sX V _ hsncU)

/-- A log smooth pair has a `ℚ`-factorial underlying variety. -/
private theorem isQFactorial_of_isLogSmooth {Δ : RDivisor X} (h : IsLogSmooth sX Δ) :
    Fourfold.IsQFactorial sX :=
  ⟨h.isLogPair.isNormalVariety, fun D =>
    ⟨1, one_pos, by simpa using Fourfold.isCartier_of_isSmoothScheme h.isSmoothScheme D⟩⟩

/-- An exceptional prime divisor has no transform. -/
private theorem transformPrimeDivisor_eq_none_of_isExceptional' {X' Y' : Scheme.{0}}
    {φ : X'.RationalMap Y'} {P : Mori.PrimeDivisor X'}
    (h : Mori.RationalMap.IsExceptional φ P) :
    Mori.RationalMap.transformPrimeDivisor φ P = none := by
  by_contra hne
  obtain ⟨E, hE⟩ := Option.ne_none_iff_exists'.mp hne
  have hdef := (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hE).1
  rcases h with h | ⟨-, h2⟩
  · exact h hdef
  · rw [MMP.Flips.le_closedsCodimension_iff_le_coheight] at h2
    have := h2 E.genericPoint (by
      rw [← Mori.RationalMap.support_transformPrimeDivisor hE]
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl)
    rw [E.coheight_genericPoint] at this
    exact absurd this (by norm_num)

/-- A log terminal model whose exceptional primes are components of `D` and on which `𝐁₊` contains
no non-klt centre is a neutral model. -/
private theorem isNeutralModel_of_isLogTerminalModel {Y U : Scheme.{0}}
    {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType sY] {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ} {K : Divisor X}
    {A B D : RDivisor X} {φ : X.RationalMap Y}
    (hXq : Fourfold.IsQFactorial sX) (hK : K.IsCanonicalDivisor sX n)
    (hdlt : IsDivisoriallyLogTerminal sX (A + B)) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hltm : RationalMap.IsLogTerminalModel sX sY π πY n K (A + B) φ)
    (hexc : ∀ P : Mori.PrimeDivisor X,
      Mori.RationalMap.transformDivisor φ (Finsupp.single P (1 : ℝ)) = 0 → P ∈ D.support)
    (hcentre : ∀ W : Set Y, IsNonKltCentre sY (Mori.RationalMap.transformDivisor φ (A + B)) W →
      ¬ W ⊆ (RDivisor.augmentedBaseLocusOver πY (Mori.RationalMap.transformDivisor φ A) :
        Set Y)) :
    RationalMap.IsNeutralModel sX sY π πY n K A B D φ :=
  { isCanonicalDivisor := hK
    isQFactorial := hXq
    isDivisoriallyLogTerminal := hdlt
    nonneg_left := hA
    nonneg_right := hB
    nonneg_divisor := hD
    isBirationalContractionOver := hltm.isNegative.isBirationalContractionOver
    coeff_ne_zero_of_isExceptional := fun P hP => by
      have h1 := transformPrimeDivisor_eq_none_of_isExceptional' hP
      have h2 : Mori.RationalMap.transformDivisor φ (Finsupp.single P (1 : ℝ)) = 0 :=
        Mori.RationalMap.transformDivisor_single_of_eq_none h1 _
      exact Finsupp.mem_support_iff.mp (hexc P h2)
    isQFactorial_target := hltm.isQFactorial_target
    not_subset_augmentedBaseLocusOver := hcentre
    isDivisoriallyLogTerminal_target := hltm.isDivisoriallyLogTerminal
    isRelativelyNef := hltm.isRelativelyNef }

end Aux

section Rle

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rle_of_sub_eq {π : X ⟶ U} {A B A' B' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (he : A - B = A' - B') :
    RDivisor.RLinearlyEquivalentOver π A' B' := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by rw [← he]; exact h⟩

private theorem rle_add_right {π : X ⟶ U} {D D' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D D') (E : RDivisor X) :
    RDivisor.RLinearlyEquivalentOver π (D + E) (D' + E) :=
  rle_of_sub_eq h (by rw [add_sub_add_right_eq_sub])

private theorem rle_of_qle {π : X ⟶ U} {D D' : RDivisor X}
    (h : RDivisor.QLinearlyEquivalentOver π D D') : RDivisor.RLinearlyEquivalentOver π D D' := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := h
  exact ⟨k, l, fun i => (r i : ℝ), φ, fun j => (s j : ℝ), L, hL, e⟩

end Rle

section Nef

variable {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [QuasiCompact sX] [IsLocallyNoetherian X]
  [IsNormal X]

private theorem exists_isRIntersectionNumber' {D : RDivisor X} (hD : IsCartierCombination D)
    (C : ProperCurve sX) : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (x : ℝ),
      IsRIntersectionNumber ℂ sX D r L C x := by
  obtain ⟨m, r, L, hL, hDeq⟩ := hD
  have h := MMP.Flips.isRIntersectionNumber_sum_degreeOn ℂ sX C r L hL
  refine ⟨m, r, L, ∑ j, r j * ((L j).degreeOn ℂ sX C.ι C.dim_le (hL j) : ℝ), ?_⟩
  rwa [hDeq, show (fun j => r j • DivisorWithCoeffs.mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero (L j))
    = fun j => r j • Divisor.toRDivisor (L j) from by
      funext j; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]]

private theorem isCartierCombination_add_smul'' {D N : RDivisor X} (hD : IsCartierCombination D)
    (hN : IsCartierCombination N) (c : ℝ) : IsCartierCombination (D + c • N) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  obtain ⟨m', r', L', hL', rfl⟩ := hN
  refine ⟨m + m', Fin.append r (c • r'), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Finset.smul_sum]
    simp [smul_smul]

private theorem eq_zero_of_isNumericallyTrivialOver'' {f : X ⟶ Y} {N : RDivisor X}
    (hN : IsNumericallyTrivialOver ℂ sX f N) {C : ProperCurve sX} (hC : C.IsContractedBy f)
    {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} {x : ℝ}
    (hx : IsRIntersectionNumber ℂ sX N r L C x) : x = 0 :=
  hN.2.2 C hC m r L x 0 Fin.elim0 Fin.elim0 0 hx
    ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩

private theorem isNumericallyEquivalentOver_add'' {f : X ⟶ Y} {D N : RDivisor X}
    (hD : IsCartierCombination D) (hN : IsNumericallyTrivialOver ℂ sX f N) :
    IsNumericallyEquivalentOver ℂ sX f (D + N) D := by
  have := isCartierCombination_add_smul'' hD hN.1 1
  rw [one_smul] at this
  refine ⟨this, hD, fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂ => ?_⟩
  obtain ⟨m₃, r₃, L₃, x₃, h₃⟩ := exists_isRIntersectionNumber' hN.1 C
  have h0 := eq_zero_of_isNumericallyTrivialOver'' hN hC h₃
  have hsum := (IsRIntersectionNumber.eq_and_linear ℂ sX C).2 D N r₂ L₂ r₃ L₃ x₂ x₃ 1 1 h₂ h₃
  rw [one_smul, one_smul] at hsum
  rw [(IsRIntersectionNumber.eq_and_linear ℂ sX C).1 _ r₁ L₁ _ _ x₁ _ h₁ hsum, h0]
  ring

private theorem isRelativelyNef_of_isNumericallyEquivalentOver'' {f : X ⟶ Y} {D D' : RDivisor X}
    (h : IsNumericallyEquivalentOver ℂ sX f D' D) (hD : IsRelativelyNef ℂ sX f D) :
    IsRelativelyNef ℂ sX f D' := by
  obtain ⟨m, r, L, hL, hDeq, hnef⟩ := hD
  obtain ⟨m', r', L', hL', hD'eq⟩ := h.1
  refine ⟨m', r', L', hL', by rw [hD'eq]; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs],
    fun C hC x hx => ?_⟩
  have hy := MMP.Flips.isRIntersectionNumber_sum_degreeOn ℂ sX C r L hL
  rw [← hDeq] at hy
  rw [h.2.2 C hC m' r' L' x m r L _ hx hy]
  exact hnef C hC _ hy

/-- Relative nefness is invariant under `ℝ`-linear equivalence over the base. -/
private theorem isRelativelyNef_of_rle'' {U : Scheme.{0}} [CompactSpace X] {π : X ⟶ U}
    {D D' : RDivisor X} (hD : IsRelativelyNef ℂ sX π D)
    (h : RDivisor.RLinearlyEquivalentOver π D' D) : IsRelativelyNef ℂ sX π D' := by
  have hnum := RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := ℂ)
    (sX := sX) h
  have hD' : D' = D + (D' - D) := by abel
  have hcart : IsCartierCombination D := by
    obtain ⟨m, r, L, hL, hDeq, -⟩ := hD
    exact ⟨m, r, L, hL, by rw [hDeq]; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
  have := isNumericallyEquivalentOver_add'' (f := π) hcart hnum
  rw [← hD'] at this
  exact isRelativelyNef_of_isNumericallyEquivalentOver'' this hD

end Nef

section Main

variable {n : ℕ} {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
  {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- `(X, A + B)` has a neutral model over `U` with respect to `A` and `D`, and every prime divisor
of `X` without a birational transform is a component of `D`. -/
private def HasNeutralModel (sU : U ⟶ Spec (.of ℂ)) (n : ℕ) (sX : X ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType sX] (π : X ⟶ U) (K : Divisor X) (A B D : RDivisor X) : Prop :=
  ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y)
    (πY : Y ⟶ U) (f : X.RationalMap Y),
    πY ≫ sU = sY ∧ RationalMap.IsNeutralModel sX sY π πY n K A B D f ∧
    ∀ P : Mori.PrimeDivisor X, Mori.RationalMap.transformPrimeDivisor f P = none →
      D.coeff P ≠ 0

/-- Reduced divisor of a sum of effective divisors. -/
private theorem reducedDivisor_isReducedEffective (Δ : RDivisor X) :
    MMP.Intersection.IsReducedEffective (MMP.Intersection.reducedDivisor Δ) := by
  classical
  intro P
  unfold MMP.Intersection.reducedDivisor
  rw [MMP.Intersection.coeff_reducedDivisorOf]
  by_cases h : P ∈ Δ.support <;> simp [h]

private theorem support_add_eq_of_roundDown {A B D : RDivisor X} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : 0 ≤ D)
    (hDS : D.support ⊆ (DivisorWithCoeffs.roundDown (A + B)).support) :
    (A + B + D).support = (A + B).support := by
  classical
  ext P
  simp only [Finsupp.mem_support_iff]
  have h1 : 0 ≤ (A + B) P := by
    have := add_nonneg hA hB
    exact this P
  have h2 : 0 ≤ D P := hD P
  have h3 : (A + B + D) P = (A + B) P + D P := rfl
  constructor
  · intro h h0
    have hD0 : D P ≠ 0 := by
      intro hDP; apply h; rw [h3, h0, hDP]; simp
    have := hDS (Finsupp.mem_support_iff.mpr hD0)
    rw [Finsupp.mem_support_iff] at this
    apply this
    have e := DivisorWithCoeffs.coeff_roundDown (A + B) P
    simp only [DivisorWithCoeffs.coeff_apply] at e
    rw [e]
    have : (A + B) P = 0 := h0
    rw [this]; simp
  · intro h
    rw [h3]
    have : 0 < (A + B) P := lt_of_le_of_ne h1 (Ne.symm h)
    exact ne_of_gt (by linarith)

/-- On a `ℚ`-factorial projective-over-`U` variety, for every `ℝ`-divisor `Θ` some positive
multiple of a `π`-ample Cartier divisor `L`, plus `Θ`, is `π`-ample. -/
private theorem exists_isRelativelyAmple_nsmul_add
    (hUp : Mori.IsProjectiveVariety ℂ sU) (hUn : Mori.IsNormalVariety ℂ sU)
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    (hXq : Fourfold.IsQFactorial sX) (Θ : RDivisor X) :
    ∃ (m : ℕ) (L : Divisor X), 0 < m ∧ IsRelativelyAmpleCartier π L ∧
      IsRelativelyAmple π ((m : ℝ) • Divisor.toRDivisor L + Θ) := by
  classical
  have hXn : Mori.IsNormalVariety ℂ sX := hXq.1
  haveI : IsNormal U := hUn.2
  haveI : QuasiCompact sX := hXn.1.toQuasiCompact
  haveI : IsIntegral U := hUp.toIsIntegral
  haveI : LocallyOfFiniteType sU := hUp.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : QuasiCompact sU := hUp.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : IsProper π := hπ.isProper
  obtain ⟨L, hL⟩ := (relativelyAmple_basics sX sU hXn hUn π hπU).1 hπ
  have hLr : IsRelativelyAmple π (Divisor.toRDivisor L) :=
    ⟨1, fun _ => 1, fun _ => L, le_rfl, fun _ => one_pos, fun _ => hL, by simp⟩
  obtain ⟨δ, hδ, hpert⟩ := exists_pos_isRelativelyAmple_add_sum_smul ℂ sX sU hXn hUn π hπU
    hLr (ι := Unit) (fun _ => Θ) (fun _ => hXq.isCartierCombination _)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hamp := hpert (fun _ => 1 / ((m : ℝ) + 1)) (fun _ => by
    rw [abs_of_pos (by positivity)]
    exact hm)
  refine ⟨m + 1, L, Nat.succ_pos m, hL, ?_⟩
  convert hamp.smul hmpos using 1
  simp only [Finset.univ_unique, Finset.sum_singleton, smul_add, smul_smul]
  push_cast
  rw [mul_one_div_cancel hmpos.ne']
  simp

/-- A general ample `ℚ`-divisor `H` with `Θ + H` nef over `U`. -/
private theorem exists_isGeneralAmpleFamily_nef
    (hUp : Mori.IsProjectiveVariety ℂ sU) (hUn : Mori.IsNormalVariety ℂ sU)
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    (hXq : Fourfold.IsQFactorial sX) (Θ : RDivisor X) (t : LogResolutionTriple sX) :
    ∃ H : QDivisor X, IsGeneralAmpleFamily sX π (fun _ : Unit => t) (fun _ : Unit => H) ∧
      0 ≤ QDivisor.toRDivisor H ∧ IsRelativelyNef ℂ sX π (Θ + QDivisor.toRDivisor H) := by
  classical
  have hXn : Mori.IsNormalVariety ℂ sX := hXq.1
  haveI : IsNormal U := hUn.2
  haveI : QuasiCompact sX := hXn.1.toQuasiCompact
  haveI : IsIntegral U := hUp.toIsIntegral
  haveI : LocallyOfFiniteType sU := hUp.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : QuasiCompact sU := hUp.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : IsProper π := hπ.isProper
  haveI : IsIntegral X := hXn.1.toIsIntegral
  have hXp : Mori.IsProjectiveVariety ℂ sX := Mori.IsProjectiveVariety.of_isProjective hUp hπ hπU
  obtain ⟨m, L, hm, hLamp, hamp⟩ := exists_isRelativelyAmple_nsmul_add hUp hUn hπ hπU hXq Θ
  have hLr : IsRelativelyAmple π (Divisor.toRDivisor L) :=
    ⟨1, fun _ => 1, fun _ => L, le_rfl, fun _ => one_pos, fun _ => hLamp, by simp⟩
  have hsmul : ∀ (q : ℚ) (D : QDivisor X), (q • D).toRDivisor = (q : ℝ) • D.toRDivisor := by
    intro q D
    ext P
    change (((q • D) P : ℚ) : ℝ) = (q : ℝ) * ((D P : ℚ) : ℝ)
    simp
  let A₀ : Unit → QDivisor X := fun _ => (m : ℚ) • Divisor.toQDivisor L
  have hA₀r : ∀ i, (A₀ i).toRDivisor = (m : ℝ) • Divisor.toRDivisor L := fun i => by
    simp only [A₀, hsmul, QDivisor.toRDivisor_toQDivisor]
    push_cast
    rfl
  have hA₀a : ∀ i, IsRelativelyAmple π (A₀ i).toRDivisor := fun i => by
    rw [hA₀r i]
    exact hLr.smul (by exact_mod_cast hm)
  obtain ⟨A, hA, hlin⟩ := exists_isGeneralAmpleFamily_qLinearlyEquivalentOver hXp hUp hπU
    (J := Unit) (fun _ => t) A₀ (fun i => Fourfold.isQCartier_of_isQFactorial sX hXq _) hA₀a
  refine ⟨A (), hA, ?_, ?_⟩
  · obtain ⟨nn, Hh, hn2, hHe, hHamp, hAH, -⟩ := hA
    refine Finsupp.le_def.mpr fun P => ?_
    have h1 : (QDivisor.toRDivisor (A ())) P = (((A ()).coeff P : ℚ) : ℝ) :=
      QDivisor.coeff_toRDivisor _ _
    change 0 ≤ (QDivisor.toRDivisor (A ())) P
    rw [h1, hAH (), DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor]
    have := hHe () P
    have h2 : (0 : ℚ) ≤ ((Hh ()).coeff P : ℚ) := by exact_mod_cast this
    have h3 : (0 : ℚ) ≤ ((nn () : ℚ))⁻¹ := by positivity
    exact_mod_cast mul_nonneg h3 h2
  · have hnef : IsRelativelyNef ℂ sX π ((m : ℝ) • Divisor.toRDivisor L + Θ) :=
      hamp.isRelativelyNef sX
    refine isRelativelyNef_of_rle'' hnef ?_
    have h := rle_of_qle (hlin ())
    rw [hA₀r ()] at h
    have := rle_add_right h Θ
    rw [add_comm (QDivisor.toRDivisor (A ())) Θ] at this
    exact this

/-- Non-klt centres of a smaller boundary are non-klt centres of a larger one, on a
`ℚ`-factorial variety. -/
private theorem isNonKltCentre_of_le'' (hQ : MMP.Fourfold.IsQFactorial sX) {Θ Θ' : RDivisor X}
    (hΘ' : IsLogPair sX Θ') (hle : Θ ≤ Θ') {Z : Set X} (hZ : IsNonKltCentre sX Θ Z) :
    IsNonKltCentre sX Θ' Z := by
  obtain ⟨hΘ, F, n', K', b, hF, hb, hb0⟩ := hZ
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨b', a', ha', rfl⟩ :=
    MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor hΘ'.isNormalVariety ha.1 (hQ.isCartierCombination _) F
  have := MMP.Flips.IsDiscrepancy.le_of_le ha' ha hle
  exact ⟨hΘ', F, n', K', 1 + a', hF, ⟨a', ha', rfl⟩, by linarith⟩

open Classical in
private theorem coeff_reducedDivisor (Δ : RDivisor X) (P : Mori.PrimeDivisor X) :
    (MMP.Intersection.reducedDivisor Δ).coeff P = if P ∈ Δ.support then (1 : ℤ) else 0 := by
  unfold MMP.Intersection.reducedDivisor
  rw [MMP.Intersection.coeff_reducedDivisorOf]

private theorem isSmoothScheme_restrictOpen_iff' (V : X.Opens) :
    IsSmoothScheme (V.ι ≫ sX) ↔ V ≤ Mori.smoothLocus sX := by
  haveI : LocallyOfFinitePresentation sX :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := sX)).mpr inferInstance
  unfold IsSmoothScheme
  rw [smoothLocus_eq_smoothLocus, ← Scheme.Hom.preimage_smoothLocus_eq,
    ← smoothLocus_eq_smoothLocus]
  constructor
  · intro h x hx
    have : (⟨x, hx⟩ : V) ∈ V.ι ⁻¹ᵁ Mori.smoothLocus sX := h ▸ trivial
    exact this
  · intro h
    exact eq_top_iff.2 fun x _ => h x.2

/-- The restriction of a log pair to a nonempty open subscheme is a log pair. -/
private theorem isLogPair_restrictOpen' {Δ : RDivisor X} (hΔ : IsLogPair sX Δ) (U : X.Opens)
    [Nonempty U] : IsLogPair (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Δ) := by
  have hX := hΔ.isNormalVariety
  haveI := MMP.DltLogCanonical.isDominant_ι_of_nonempty U
  obtain ⟨n, K, hK, m, r, L, hLc, hsum⟩ := hΔ.exists_isCanonicalDivisor
  refine ⟨hX.restrictOpen U, fun P => ?_, n, K.restrictOpen U, hK.restrictOpen hX U, m, r,
    fun j => (L j).restrictOpen U,
    fun j => MMP.DltLogCanonical.isCartier_restrictOpen (hLc j) U, ?_⟩
  · rw [DivisorWithCoeffs.coeff_restrictOpen]
    exact hΔ.isEffective _
  · ext P
    have key := congrArg (fun D : RDivisor X =>
      D.coeff (OpenWeilRestriction.primeDivisorMap U.ι P)) hsum
    have h1 : ∀ Q : MMP.Mori.PrimeDivisor X,
        (∑ j, r j • (L j).mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero).coeff Q =
          ∑ j, r j * ((L j).coeff Q : ℝ) := fun Q => coeff_sum_smul_toRDivisor r L Q
    have h2 : ∀ Q : MMP.Mori.PrimeDivisor U.toScheme,
        (∑ j, r j • ((L j).restrictOpen U).mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero).coeff Q =
          ∑ j, r j * (((L j).restrictOpen U).coeff Q : ℝ) := fun Q =>
      coeff_sum_smul_toRDivisor r (fun j => (L j).restrictOpen U) Q
    rw [h1] at key
    rw [h2]
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      DivisorWithCoeffs.coeff_restrictOpen] at key ⊢
    exact key

/-- A log smooth pair restricts to a log smooth pair on the open `⊤`. -/
private theorem isLogSmooth_restrictOpen_top {Δ : RDivisor X} (h : IsLogSmooth sX Δ) :
    IsLogSmooth ((⊤ : X.Opens).ι ≫ sX) (DivisorWithCoeffs.restrictOpen (⊤ : X.Opens) Δ) := by
  classical
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  refine ⟨isLogPair_restrictOpen' h.isLogPair _, ?_, ?_⟩
  · rw [isSmoothScheme_restrictOpen_iff']
    intro x _
    have := h.isSmoothScheme
    unfold IsSmoothScheme at this
    rw [this]; trivial
  · rw [MMP.DltGenericLogSmooth.reducedDivisor_restrictOpen]
    exact h.isSNCDivisor.comapDomain_primeDivisorMap _

/-- A log smooth pair with a boundary is divisorially log terminal. -/
private theorem isDivisoriallyLogTerminal_of_isLogSmooth {Δ : RDivisor X} (h : IsLogSmooth sX Δ)
    (hb : IsBoundary Δ) : IsDivisoriallyLogTerminal sX Δ := by
  refine ⟨h.isLogPair, hb, ⊥, ?_, ?_⟩
  · have : ((⊥ : TopologicalSpace.Closeds X).compl : X.Opens) = ⊤ := by
      ext x; simp
    rw [this]
    exact isLogSmooth_restrictOpen_top h
  · intro n K E hE b hb'
    exfalso
    obtain ⟨x, hx⟩ := E.center.isIrreducible.nonempty
    exact (hE hx)

/-- **The case with no components of `D` outside `⌊Δ⌋`.** -/
private theorem base_case
    (hA_n : ExistenceOfPlFlips n) (hB_n : SpecialFiniteness n) (hn : 1 ≤ n)
    (hUp : Mori.IsProjectiveVariety ℂ sU) (hUn : Mori.IsNormalVariety ℂ sU)
    {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    {A B D : RDivisor X} (hdlt : IsDivisoriallyLogTerminal sX (A + B))
    (hA : 0 ≤ A) (hAbig : A.IsBigOver π) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hlin : RDivisor.RLinearlyEquivalentOver π (Divisor.toRDivisor K + (A + B)) D)
    (hG : IsLogSmooth sX (Divisor.toRDivisor (MMP.Intersection.reducedDivisor (A + B + D))))
    (hcentre : ∀ Z : Set X,
      IsNonKltCentre sX (Divisor.toRDivisor (MMP.Intersection.reducedDivisor (A + B + D))) Z →
        ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X))
    (hAS : Disjoint A.support (DivisorWithCoeffs.roundDown (A + B)).support)
    (hDS : D.support ⊆ (DivisorWithCoeffs.roundDown (A + B)).support) :
    HasNeutralModel sU n sX π K A B D := by
  classical
  have hXq : Fourfold.IsQFactorial sX := isQFactorial_of_isLogSmooth hG
  have hXn : IsNormalVariety ℂ sX := hXq.1
  have hsupp := support_add_eq_of_roundDown hA hB hD hDS
  have hGeq : MMP.Intersection.reducedDivisor (A + B + D) =
      MMP.Intersection.reducedDivisor (A + B) := by
    unfold MMP.Intersection.reducedDivisor
    rw [hsupp]
  have hG0 : MMP.Intersection.IsReducedEffective (MMP.Intersection.reducedDivisor (A + B)) :=
    reducedDivisor_isReducedEffective _
  obtain ⟨t, htG, hiso⟩ := exists_triple' (n := n) hK.1 hXn hG0
  obtain ⟨H, hfam, hH0, hnef⟩ := exists_isGeneralAmpleFamily_nef hUp hUn hπ hπU hXq
    (Divisor.toRDivisor K + (A + B)) t
  have hlc : IsLogCanonical sX n K (A + B) := hdlt.isLogCanonical hK (hXq.isCartierCombination _)
  have hΘG : ∀ P, (A + B).coeff P ≠ 0 → t.G.coeff P ≠ 0 := by
    intro P hP
    rw [htG, coeff_reducedDivisor, if_pos (by rw [Finsupp.mem_support_iff]; exact hP)]
    exact one_ne_zero
  have hdlt' : IsDivisoriallyLogTerminal sX (A + B + QDivisor.toRDivisor H) := by
    have := hfam.isDivisoriallyLogTerminal_add_sum_smul (T := fun _ : Unit => t) hdlt ()
      htG hiso (s := fun _ : Unit => (1 : ℝ))
      (fun _ => zero_le_one) (fun _ => le_rfl)
    simpa using this
  have hle : A + B ≤ Divisor.toRDivisor (MMP.Intersection.reducedDivisor (A + B + D)) := by
    refine Finsupp.le_def.mpr fun P => ?_
    rw [hGeq]
    have hb := hdlt.isBoundary P
    change (A + B) P ≤ (Divisor.toRDivisor (MMP.Intersection.reducedDivisor (A + B))).coeff P
    rw [Divisor.coeff_toRDivisor, coeff_reducedDivisor]
    by_cases hP : P ∈ (A + B).support
    · rw [if_pos hP]
      have := hb.2
      simpa [DivisorWithCoeffs.coeff_apply] using this
    · rw [if_neg hP]
      have : (A + B) P = 0 := Finsupp.notMem_support_iff.mp hP
      rw [this]; simp
  have hcentre' : ∀ Z : Set X, IsNonKltCentre sX (A + B + QDivisor.toRDivisor H) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X) := by
    intro Z hZ
    have hZ' := (hfam.isNonKltCentre_add_sum_smul_iff (T := fun _ : Unit => t) hlc ()
      hΘG (s := fun _ : Unit => (1 : ℝ)) (fun _ => ⟨zero_le_one, le_rfl⟩) Z).1
      (by simpa using hZ)
    exact hcentre Z (isNonKltCentre_of_le'' hXq hG.isLogPair hle hZ')
  have hlin' : RDivisor.RLinearlyEquivalentOver π (Divisor.toRDivisor K + (A + B))
      (D + (0 : ℝ) • QDivisor.toRDivisor H) := by simpa using hlin
  obtain ⟨Y, sY, hY1, hY2, hY3, hY4, hY5, πY, φ, hπY, hltm, hexc, hcen⟩ :=
    ExistenceOfPlFlips.exists_isLogTerminalModel_of_rLinearlyEquivalentOver hA_n hB_n hn hUp hUn
      hXq hK hπ hπU hdlt' hA hAbig hAS hB hH0 hcentre' hnef hD hDS le_rfl hlin'
  unfold HasNeutralModel
  exact ⟨Y, sY, hY2, hY3, πY, φ, hπY,
    isNeutralModel_of_isLogTerminalModel hXq hK hdlt hA hB hD hltm hexc hcen,
    fun P hP => Finsupp.mem_support_iff.mp
      (hexc P (Mori.RationalMap.transformDivisor_single_of_eq_none hP _))⟩

private theorem mem_roundDown_support_iff (Δ : RDivisor X) (P : Mori.PrimeDivisor X) :
    P ∈ (DivisorWithCoeffs.roundDown Δ).support ↔ ⌊Δ.coeff P⌋ ≠ 0 := by
  rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_roundDown]

private theorem exists_scaling {Δ D₂ : RDivisor X}
    (hΔ : ∀ P, 0 ≤ Δ.coeff P ∧ Δ.coeff P ≤ 1) (hD₂ : 0 ≤ D₂)
    (hlt : ∀ P ∈ D₂.support, Δ.coeff P < 1) (hne : D₂.support.Nonempty) :
    ∃ (lam : ℝ) (P₀ : Mori.PrimeDivisor X), 0 < lam ∧ P₀ ∈ D₂.support ∧
      Δ.coeff P₀ + lam * D₂.coeff P₀ = 1 ∧ ∀ P, Δ.coeff P + lam * D₂.coeff P ≤ 1 := by
  obtain ⟨P₀, hP₀, hmin⟩ := Finset.exists_min_image D₂.support
    (fun P => (1 - Δ.coeff P) / D₂.coeff P) hne
  have hpos : ∀ P ∈ D₂.support, 0 < D₂.coeff P := fun P hP =>
    lt_of_le_of_ne (hD₂ P) (Ne.symm (Finsupp.mem_support_iff.mp hP))
  refine ⟨(1 - Δ.coeff P₀) / D₂.coeff P₀, P₀,
    div_pos (sub_pos.mpr (hlt P₀ hP₀)) (hpos P₀ hP₀), hP₀, ?_, ?_⟩
  · have := (hpos P₀ hP₀).ne'
    field_simp
    ring
  · intro P
    by_cases hP : P ∈ D₂.support
    · have h1 := hmin P hP
      have h2 := hpos P hP
      have : (1 - Δ.coeff P₀) / D₂.coeff P₀ * D₂.coeff P ≤ 1 - Δ.coeff P := by
        calc _ ≤ (1 - Δ.coeff P) / D₂.coeff P * D₂.coeff P :=
              mul_le_mul_of_nonneg_right h1 h2.le
          _ = _ := div_mul_cancel₀ _ h2.ne'
      linarith
    · have : D₂.coeff P = 0 := by
        have := Finsupp.notMem_support_iff.mp hP
        exact this
      rw [this]
      linarith [(hΔ P).2]

open Classical in
/-- The numerical data of the inductive step: `D₂` is the part of `D` outside `⌊Δ⌋`, and `λ` is the
largest number such that `Δ + λ D₂` is a boundary. -/
private theorem exists_step_data {A B D : RDivisor X}
    (hdlt : IsDivisoriallyLogTerminal sX (A + B)) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hex : ∃ P ∈ D.support, P ∉ (DivisorWithCoeffs.roundDown (A + B)).support) :
    ∃ (D₂ : RDivisor X) (lam : ℝ) (P₀ : Mori.PrimeDivisor X), 0 < lam ∧ 0 ≤ D₂ ∧
      (∀ P, D₂ P = if P ∈ (DivisorWithCoeffs.roundDown (A + B)).support then 0 else D P) ∧
      P₀ ∈ D.support ∧ P₀ ∉ (DivisorWithCoeffs.roundDown (A + B)).support ∧
      (A + B + lam • D₂).coeff P₀ = 1 ∧ ∀ P, (A + B + lam • D₂).coeff P ≤ 1 := by
  classical
  set S := (DivisorWithCoeffs.roundDown (A + B)).support with hS
  let D₂ : RDivisor X := Finsupp.filter (fun P => P ∉ S) D
  have hD₂P : ∀ P, D₂ P = if P ∈ S then 0 else D P := by
    intro P
    simp only [D₂, Finsupp.filter_apply]
    by_cases h : P ∈ S <;> simp [h]
  have hD₂0 : 0 ≤ D₂ := fun P => by
    change (0 : ℝ) ≤ D₂ P
    rw [hD₂P]
    split_ifs
    · exact le_rfl
    · exact hD P
  have hbd := hdlt.isBoundary
  have hΔnn : ∀ P, 0 ≤ (A + B).coeff P := fun P => by
    have := add_nonneg hA hB
    exact this P
  have hlt : ∀ P ∈ D₂.support, (A + B).coeff P < 1 := by
    intro P hP
    have hP' : D₂ P ≠ 0 := Finsupp.mem_support_iff.mp hP
    have hPS : P ∉ S := by
      intro h; apply hP'; rw [hD₂P, if_pos h]
    rw [hS, mem_roundDown_support_iff, not_not] at hPS
    have := Int.floor_eq_zero_iff.mp hPS
    exact this.2
  have hne : D₂.support.Nonempty := by
    obtain ⟨P, hP, hPS⟩ := hex
    refine ⟨P, ?_⟩
    rw [Finsupp.mem_support_iff, hD₂P, if_neg hPS]
    exact Finsupp.mem_support_iff.mp hP
  obtain ⟨lam, P₀, hlam, hP₀, hP₀eq, hle⟩ := exists_scaling (Δ := A + B) hbd hD₂0 hlt hne
  have hcoe : ∀ P, (A + B + lam • D₂).coeff P = (A + B).coeff P + lam * D₂.coeff P := fun P => by
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have hP₀' : D₂ P₀ ≠ 0 := Finsupp.mem_support_iff.mp hP₀
  have hP₀S : P₀ ∉ S := by
    intro h; apply hP₀'; rw [hD₂P, if_pos h]
  refine ⟨D₂, lam, P₀, hlam, hD₂0, hD₂P, ?_, hP₀S, ?_, fun P => ?_⟩
  · by_contra h
    apply hP₀'
    rw [hD₂P, if_neg hP₀S]
    exact not_not.mp (fun h' => h (Finsupp.mem_support_iff.mpr h'))
  · rw [hcoe]; exact hP₀eq
  · rw [hcoe]; exact hle P

private theorem support_add_smul_eq {D D₂ : RDivisor X} {lam : ℝ} (hlam : 0 < lam)
    (hD : 0 ≤ D) (hdd : ∀ P, D₂ P = 0 ∨ D₂ P = D P) :
    (D + lam • D₂).support = D.support := by
  ext P
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have h1 : 0 ≤ D P := hD P
  rcases hdd P with h | h
  · rw [h]; simp
  · rw [h]
    constructor
    · intro hne h0; apply hne; rw [h0]; simp
    · intro hne
      have : 0 < D P := lt_of_le_of_ne h1 (Ne.symm hne)
      exact ne_of_gt (by positivity)

private theorem support_add_add_smul_eq {A B D D₂ : RDivisor X} {lam : ℝ} (hlam : 0 < lam)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hdd : ∀ P, D₂ P = 0 ∨ D₂ P = D P) :
    (A + (B + lam • D₂) + (D + lam • D₂)).support = (A + B + D).support := by
  ext P
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have h1 : 0 ≤ D P := hD P
  have h2 : 0 ≤ A P := hA P
  have h3 : 0 ≤ B P := hB P
  rcases hdd P with h | h
  · rw [h]; simp only [mul_zero, add_zero]
  · rw [h]
    constructor
    · intro hne h0
      apply hne
      have hD0 : D P = 0 := by linarith
      have hA0 : A P = 0 := by linarith
      have hB0 : B P = 0 := by linarith
      rw [hD0, hA0, hB0]; simp
    · intro hne
      have : 0 < A P + B P + D P := lt_of_le_of_ne (by linarith) (Ne.symm hne)
      exact ne_of_gt (by nlinarith)

private theorem disjoint_roundDown_support {A B D D₂ : RDivisor X} {lam : ℝ}
    (hdd : ∀ P, D₂ P = 0 ∨ D₂ P = D P)
    (hAS : Disjoint A.support (DivisorWithCoeffs.roundDown (A + B)).support)
    (hAD : Disjoint A.support D.support) :
    Disjoint A.support (DivisorWithCoeffs.roundDown (A + (B + lam • D₂))).support := by
  refine Finset.disjoint_left.mpr fun P hPA hPR => ?_
  have hD0 : D P = 0 := by
    have := Finset.disjoint_left.mp hAD hPA
    exact Finsupp.notMem_support_iff.mp this
  have hD₂0 : D₂ P = 0 := by
    rcases hdd P with h | h
    · exact h
    · rw [h, hD0]
  have heq : (A + (B + lam • D₂)).coeff P = (A + B).coeff P := by
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      hD₂0, mul_zero, add_zero]
  rw [mem_roundDown_support_iff, heq] at hPR
  exact Finset.disjoint_left.mp hAS hPA ((mem_roundDown_support_iff _ _).mpr hPR)

open Classical in
private theorem card_lt_of_step {A B D D₂ : RDivisor X} {lam : ℝ} {P₀ : Mori.PrimeDivisor X}
    (hlam : 0 < lam) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hD₂0 : 0 ≤ D₂)
    (hdd : ∀ P, D₂ P = 0 ∨ D₂ P = D P)
    (hP₀ : P₀ ∈ D.support) (hP₀S : P₀ ∉ (DivisorWithCoeffs.roundDown (A + B)).support)
    (hP₀1 : (A + B + lam • D₂).coeff P₀ = 1) :
    ((D + lam • D₂).support.filter
        (fun P => P ∉ (DivisorWithCoeffs.roundDown (A + (B + lam • D₂))).support)).card <
      (D.support.filter (fun P => P ∉ (DivisorWithCoeffs.roundDown (A + B)).support)).card := by
  rw [support_add_smul_eq hlam hD hdd]
  have hΘ : ∀ P, (A + (B + lam • D₂)).coeff P = (A + B).coeff P + lam * D₂.coeff P := fun P => by
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨P₀, Finset.mem_filter.mpr ⟨hP₀, hP₀S⟩, fun h => ?_⟩
    have h2 := (Finset.mem_filter.mp h).2
    apply h2
    rw [mem_roundDown_support_iff, hΘ]
    have : (A + B).coeff P₀ + lam * D₂.coeff P₀ = 1 := by
      rw [← hP₀1]
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul]
    rw [this]
    simp
  · intro P hP
    obtain ⟨hPD, hPS'⟩ := Finset.mem_filter.mp hP
    refine Finset.mem_filter.mpr ⟨hPD, fun hPS => hPS' ?_⟩
    rw [mem_roundDown_support_iff] at hPS ⊢
    have hnn : 0 ≤ (A + B).coeff P := by
      have := add_nonneg hA hB
      exact this P
    have h1 : 1 ≤ (A + B).coeff P := by
      by_contra hlt
      push Not at hlt
      exact hPS (Int.floor_eq_zero_iff.mpr ⟨hnn, hlt⟩)
    rw [hΘ]
    have h2 : 0 ≤ D₂.coeff P := hD₂0 P
    have h3 : 1 ≤ (A + B).coeff P + lam * D₂.coeff P := by nlinarith
    have : (1 : ℤ) ≤ ⌊(A + B).coeff P + lam * D₂.coeff P⌋ := by
      rw [Int.le_floor]; simpa using h3
    omega

private theorem support_reducedDivisor (Δ : RDivisor X) :
    (MMP.Intersection.reducedDivisor Δ).support = Δ.support := by
  classical
  unfold MMP.Intersection.reducedDivisor
  exact MMP.Intersection.support_reducedDivisorOf _

/-- A boundary supported in the support of a log smooth reduced divisor is log smooth. -/
private theorem isLogSmooth_of_support_subset {Θ G : RDivisor X} {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) (hXq : Fourfold.IsQFactorial sX)
    (hG : IsLogSmooth sX (Divisor.toRDivisor (MMP.Intersection.reducedDivisor G)))
    (hΘ : 0 ≤ Θ) (hsupp : Θ.support ⊆ G.support) : IsLogSmooth sX Θ := by
  refine ⟨⟨hG.isLogPair.isNormalVariety, DivisorWithCoeffs.isEffective_iff_nonneg.2 hΘ, n, K, hK,
    hXq.isCartierCombination _⟩, hG.isSmoothScheme, ?_⟩
  have h1 := hG.isSNCDivisor
  rw [(reducedDivisor_isReducedEffective G).reducedDivisor_toRDivisor] at h1
  refine h1.of_support_subset (reducedDivisor_isReducedEffective Θ) ?_
  rw [support_reducedDivisor, support_reducedDivisor]
  exact hsupp

end Main

section Canonical

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_iv {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- `toRDivisor` is injective. -/
private theorem toRDivisor_injective_iv {X' : Scheme.{0}} {D D' : Divisor X'}
    (h : Divisor.toRDivisor D = Divisor.toRDivisor D') : D = D' := by
  refine Finsupp.ext fun P => ?_
  have h2 : ((D.coeff P : ℤ) : ℝ) = ((D'.coeff P : ℤ) : ℝ) := by
    have := congrArg (fun E : RDivisor X' => E.coeff P) h
    simpa only [Divisor.coeff_toRDivisor] using this
  exact Int.cast_injective h2

/-- **The push-forward of a canonical divisor.** For a common resolution `(W, p, q)` of a
birational contraction `φ : X ⤏ Y` of normal varieties, `φ_* K` is a canonical divisor of `Y` for
every canonical divisor `K` of `X`. -/
private theorem isCanonicalDivisor_transformDivisor_iv {X Y W U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (hX : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY) {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} (hφ : RationalMap.IsBirationalContractionOver π πY φ) {p : W ⟶ X}
    {q : W ⟶ Y}
    (hpq : IsCommonResolution sX sY φ p q) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) :
    Divisor.IsCanonicalDivisor sY n (Mori.RationalMap.transformDivisor φ K) := by
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hss]; exact hWp
  haveI : LocallyOfFiniteType (p ≫ sX) := hWp.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  have hdW : topologicalKrullDim W = n := by
    haveI := hX.1
    haveI := hWp.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
      hpq.isBirationalMorphism_fst).symm.trans hn
  have hnY : topologicalKrullDim Y = n := by
    haveI := hY.1
    haveI := hWq.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sY (q ≫ sY)
      hpq.isBirationalMorphism_snd).trans hdW
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (p ≫ sX) hWp hdW
  obtain ⟨KY₀, hKY₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sY hY hnY
  obtain ⟨KW, hKW, hpKW⟩ := MMP.Fourfold.TerminalChainComparison.Main.exists_isCanonicalDivisor_transformDivisor_eq
    hX hWp hpq.isBirationalMorphism_fst hK hK₀
  have hKWq : KW.IsCanonicalDivisor (q ≫ sY) n := by rw [hss]; exact hKW
  have hcan := MMP.Fourfold.TerminalChainComparison.Main.isCanonicalDivisor_transformDivisor hY hWq
    hpq.isBirationalMorphism_snd hKY₀ hKWq
  have heq : Mori.RationalMap.transformDivisor φ K =
      Mori.RationalMap.transformDivisor (X := W) q.toRationalMap KW := by
    apply toRDivisor_injective_iv
    have h1 := hpq.transformDivisor_snd_eq hX hY hφ (Divisor.toRDivisor KW)
    rw [transformDivisor_toRDivisor_iv, transformDivisor_toRDivisor_iv, hpKW] at h1
    rw [h1, transformDivisor_toRDivisor_iv]
  rw [heq]
  exact hcan

/-- The push-forward of a canonical divisor under a birational contraction over `U` is a canonical
divisor. -/
private theorem isCanonicalDivisor_pushforward {X Y U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hU : Mori.IsProjectiveVariety ℂ sU) (hXn : IsNormalVariety ℂ sX) (hYn : IsNormalVariety ℂ sY)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπs : π ≫ sU = sX) (hπYs : πY ≫ sU = sY)
    {φ : X.RationalMap Y} (hφ : RationalMap.IsBirationalContractionOver π πY φ)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) :
    Divisor.IsCanonicalDivisor sY n (Mori.RationalMap.transformDivisor φ K) := by
  haveI := hU
  haveI : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  obtain ⟨W, p, q, hpq, -, hWl, hWn, hWc, -⟩ :=
    MMP.Mori.RationalMap.IsBirational.exists_isCommonResolution_isRelativelyAmpleCartier_neg sU
      hXn hYn hφ.isGrothendieckProjective hφ.isGrothendieckProjective_target hπs hπYs
      hφ.isBirational hφ.isOver
  haveI := hWl
  haveI := hWn
  haveI := hWc
  haveI : IsIntegral W := hpq.isNormalVariety.1.toIsIntegral
  exact isCanonicalDivisor_transformDivisor_iv hXn hYn hφ hpq hK

end Canonical

section Step

variable {n : ℕ} {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
  {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

private theorem transformDivisor_smul {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y') (c : ℝ)
    (D : RDivisor X') :
    Mori.RationalMap.transformDivisor φ (c • D) = c • Mori.RationalMap.transformDivisor φ D :=
  (Mori.RationalMap.transformDivisorₗ ℝ φ).map_smul c D

/-- Every prime divisor of the target of a birational contraction is a transform. -/
private theorem exists_transformPrimeDivisor_eq_some {X' Y' U' : Scheme.{0}} {π' : X' ⟶ U'}
    {πY' : Y' ⟶ U'} {φ : X'.RationalMap Y'}
    (hφ : RationalMap.IsBirationalContractionOver π' πY' φ) (Q : Mori.PrimeDivisor Y') :
    ∃ P, Mori.RationalMap.transformPrimeDivisor φ P = some Q := by
  by_contra hne
  exact hφ.not_isInverseExceptional Q fun P hP => hne ⟨P, hP⟩

open Classical in
private theorem step_Y
    (hA_n : ExistenceOfPlFlips n) (hB_n : SpecialFiniteness n) (hn : 1 ≤ n)
    (hUp : Mori.IsProjectiveVariety ℂ sU) (hUn : Mori.IsNormalVariety ℂ sU)
    {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    {A B D D₂ : RDivisor X} {lam : ℝ}
    (hdlt : IsDivisoriallyLogTerminal sX (A + B))
    (hA : 0 ≤ A) (hAbig : A.IsBigOver π) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hlin : RDivisor.RLinearlyEquivalentOver π (Divisor.toRDivisor K + (A + B)) D)
    (hAS : Disjoint A.support (DivisorWithCoeffs.roundDown (A + B)).support)
    (hlam : 0 < lam) (hD₂0 : 0 ≤ D₂)
    (hD₂P : ∀ P, D₂ P = if P ∈ (DivisorWithCoeffs.roundDown (A + B)).support then 0 else D P)
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsLocallyNoetherian Y] [IsNormal Y]
    {πY : Y ⟶ U} {f : X.RationalMap Y} (hπY : πY ≫ sU = sY)
    (hf : RationalMap.IsNeutralModel sX sY π πY n K A (B + lam • D₂) (D + lam • D₂) f)
    (hnone : ∀ P : Mori.PrimeDivisor X, Mori.RationalMap.transformPrimeDivisor f P = none →
      (D + lam • D₂).coeff P ≠ 0) :
    HasNeutralModel sU n sX π K A B D := by
  have hXq := hf.isQFactorial
  have hXn : IsNormalVariety ℂ sX := hXq.1
  have hbc := hf.isBirationalContractionOver
  have hYq := hf.isQFactorial_target
  have hYn : IsNormalVariety ℂ sY := hYq.1
  haveI : IsIntegral Y := hYn.1.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYn.1.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYn.1.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : IsNormal U := hUn.2
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; haveI := hUp.toIsVariety.toIsSeparated; infer_instance⟩
  have hdd : ∀ P, D₂ P = 0 ∨ D₂ P = D P := fun P => by
    rw [hD₂P]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hKY := isCanonicalDivisor_pushforward hUp hXn hYn hπU hπY hbc hK
  have E1 : Mori.RationalMap.transformDivisor f (A + (B + lam • D₂)) =
      Mori.RationalMap.transformDivisor f A + Mori.RationalMap.transformDivisor f B +
        lam • Mori.RationalMap.transformDivisor f D₂ := by
    rw [map_add, map_add, transformDivisor_smul, add_assoc]
  have E2 : Mori.RationalMap.transformDivisor f (Divisor.toRDivisor K + (A + (B + lam • D₂))) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor f K) +
        (Mori.RationalMap.transformDivisor f A + Mori.RationalMap.transformDivisor f B) +
        lam • Mori.RationalMap.transformDivisor f D₂ := by
    rw [map_add, transformDivisor_toRDivisor_iv, E1]; abel
  have hdltY : IsDivisoriallyLogTerminal sY (Mori.RationalMap.transformDivisor f A +
      Mori.RationalMap.transformDivisor f B + lam • Mori.RationalMap.transformDivisor f D₂) := by
    have := hf.isDivisoriallyLogTerminal_target
    rwa [E1] at this
  have hnefY : IsRelativelyNef ℂ sY πY (Divisor.toRDivisor (Mori.RationalMap.transformDivisor f K) +
      (Mori.RationalMap.transformDivisor f A + Mori.RationalMap.transformDivisor f B) +
        lam • Mori.RationalMap.transformDivisor f D₂) := by
    have := hf.isRelativelyNef
    rwa [E2] at this
  have hcenY : ∀ W : Set Y, IsNonKltCentre sY (Mori.RationalMap.transformDivisor f A +
      Mori.RationalMap.transformDivisor f B + lam • Mori.RationalMap.transformDivisor f D₂) W →
      ¬ W ⊆ (RDivisor.augmentedBaseLocusOver πY (Mori.RationalMap.transformDivisor f A) :
        Set Y) := by
    have := hf.not_subset_augmentedBaseLocusOver
    rwa [E1] at this
  have hAY : 0 ≤ Mori.RationalMap.transformDivisor f A :=
    Mori.RationalMap.transformDivisor_nonneg f hA
  have hBY : 0 ≤ Mori.RationalMap.transformDivisor f B :=
    Mori.RationalMap.transformDivisor_nonneg f hB
  have hCY : 0 ≤ lam • Mori.RationalMap.transformDivisor f D₂ :=
    smul_nonneg hlam.le (Mori.RationalMap.transformDivisor_nonneg f hD₂0)
  have hAYbig : RDivisor.IsBigOver πY (Mori.RationalMap.transformDivisor f A) :=
    hbc.isBigOver_transformDivisor hXn hYn hAbig
  haveI : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  set S := (DivisorWithCoeffs.roundDown (A + B)).support with hS
  set D₁ : RDivisor X := D - D₂ with hD₁
  have hD₁P : ∀ P, D₁ P = if P ∈ S then D P else 0 := by
    intro P
    simp only [hD₁, Finsupp.sub_apply, hD₂P]
    split_ifs <;> simp
  have hD₁0 : 0 ≤ D₁ := fun P => by
    change (0 : ℝ) ≤ D₁ P
    rw [hD₁P]
    split_ifs
    · exact hD P
    · exact le_rfl
  have hDD : D = D₁ + D₂ := by simp [hD₁]
  have hDY : 0 ≤ Mori.RationalMap.transformDivisor f D₁ :=
    Mori.RationalMap.transformDivisor_nonneg f hD₁0
  have hASY : Disjoint (Mori.RationalMap.transformDivisor f A).support
      (DivisorWithCoeffs.roundDown (Mori.RationalMap.transformDivisor f A +
        Mori.RationalMap.transformDivisor f B)).support := by
    refine Finset.disjoint_left.mpr fun Q hQA hQR => ?_
    obtain ⟨P, hP⟩ := exists_transformPrimeDivisor_eq_some hbc Q
    have hcA := hbc.coeff_transformDivisor hXn.1 hYn hP A
    have hcB := hbc.coeff_transformDivisor hXn.1 hYn hP B
    have hPA : P ∈ A.support := by
      rw [Finsupp.mem_support_iff]
      intro h0
      have := Finsupp.mem_support_iff.mp hQA
      apply this
      have h1 : (Mori.RationalMap.transformDivisor f A).coeff Q = 0 := by rw [hcA]; exact h0
      exact h1
    rw [mem_roundDown_support_iff] at hQR
    have hsum : (Mori.RationalMap.transformDivisor f A +
        Mori.RationalMap.transformDivisor f B).coeff Q = (A + B).coeff P := by
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply] at hcA hcB ⊢
      rw [hcA, hcB]
    rw [hsum] at hQR
    exact Finset.disjoint_left.mp hAS hPA ((mem_roundDown_support_iff _ _).mpr hQR)
  have hDYS : (Mori.RationalMap.transformDivisor f D₁).support ⊆
      (DivisorWithCoeffs.roundDown (Mori.RationalMap.transformDivisor f A +
        Mori.RationalMap.transformDivisor f B)).support := by
    intro Q hQ
    obtain ⟨P, hP⟩ := exists_transformPrimeDivisor_eq_some hbc Q
    have hcD := hbc.coeff_transformDivisor hXn.1 hYn hP D₁
    have hcA := hbc.coeff_transformDivisor hXn.1 hYn hP A
    have hcB := hbc.coeff_transformDivisor hXn.1 hYn hP B
    have hPS : P ∈ S := by
      by_contra hPS
      have h0 : D₁ P = 0 := by rw [hD₁P, if_neg hPS]
      have := Finsupp.mem_support_iff.mp hQ
      apply this
      have h1 : (Mori.RationalMap.transformDivisor f D₁).coeff Q = 0 := by rw [hcD]; exact h0
      exact h1
    rw [hS, mem_roundDown_support_iff] at hPS
    rw [mem_roundDown_support_iff]
    have hsum : (Mori.RationalMap.transformDivisor f A +
        Mori.RationalMap.transformDivisor f B).coeff Q = (A + B).coeff P := by
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply] at hcA hcB ⊢
      rw [hcA, hcB]
    rw [hsum]
    exact hPS
  have E3 : Mori.RationalMap.transformDivisor f (Divisor.toRDivisor K + (A + B)) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor f K) +
        (Mori.RationalMap.transformDivisor f A + Mori.RationalMap.transformDivisor f B) := by
    rw [map_add, transformDivisor_toRDivisor_iv, map_add]
  have hlinY : RDivisor.RLinearlyEquivalentOver πY
      (Divisor.toRDivisor (Mori.RationalMap.transformDivisor f K) +
        (Mori.RationalMap.transformDivisor f A + Mori.RationalMap.transformDivisor f B))
      (Mori.RationalMap.transformDivisor f D₁ +
        (1 / lam) • (lam • Mori.RationalMap.transformDivisor f D₂)) := by
    have h := RDivisor.RLinearlyEquivalentOver.transformDivisor_of_isBirationalContractionOver
      sU hXn hYn hπU hπY hbc hlin
    rw [E3] at h
    have hE4 : Mori.RationalMap.transformDivisor f D =
        Mori.RationalMap.transformDivisor f D₁ + Mori.RationalMap.transformDivisor f D₂ := by
      conv_lhs => rw [hDD]
      rw [map_add]
    have h2 : (1 / lam) • (lam • Mori.RationalMap.transformDivisor f D₂) =
        Mori.RationalMap.transformDivisor f D₂ := by
      rw [smul_smul, one_div_mul_cancel hlam.ne', one_smul]
    rw [h2, ← hE4]
    exact h
  obtain ⟨Z, sZ, hZ1, hZ2, hZ3, hZ4, hZ5, πZ, g, hπZ, hltm, hexcg, hceng⟩ :=
    ExistenceOfPlFlips.exists_isLogTerminalModel_of_rLinearlyEquivalentOver hA_n hB_n hn hUp hUn
      hYq hKY hbc.isGrothendieckProjective_target hπY hdltY hAY hAYbig hASY hBY hCY hcenY hnefY
      hDY hDYS (by positivity) hlinY
  have hbcg := hltm.isNegative.isBirationalContractionOver
  have hZn : IsNormalVariety ℂ sZ := hltm.isQFactorial_target.1
  haveI : f.IsDominant := by
    obtain ⟨e, he⟩ := hbc.isBirational
    rw [← he]
    have := e.isDominant_toPartialMap_hom
    infer_instance
  have hbcψ := hbc.comp hbcg hXn
  have hcomp : ∀ B' : RDivisor X, Mori.RationalMap.transformDivisor (f.comp g) B' =
      Mori.RationalMap.transformDivisor g (Mori.RationalMap.transformDivisor f B') :=
    fun B' => hbc.transformDivisor_comp hXn hYn hZn hbcg B'
  have e1 : Mori.RationalMap.transformDivisor (f.comp g) (A + B) =
      Mori.RationalMap.transformDivisor g (Mori.RationalMap.transformDivisor f A +
        Mori.RationalMap.transformDivisor f B) := by rw [hcomp, map_add]
  have e3 : Mori.RationalMap.transformDivisor (f.comp g) (Divisor.toRDivisor K + (A + B)) =
      Mori.RationalMap.transformDivisor g
        (Divisor.toRDivisor (Mori.RationalMap.transformDivisor f K) +
          (Mori.RationalMap.transformDivisor f A + Mori.RationalMap.transformDivisor f B)) := by
    rw [hcomp, E3]
  have hnoneψ : ∀ P : Mori.PrimeDivisor X,
      Mori.RationalMap.transformPrimeDivisor (f.comp g) P = none → D.coeff P ≠ 0 := by
    intro P hP
    have h0 : Mori.RationalMap.transformDivisor (f.comp g) (Finsupp.single P (1 : ℝ)) = 0 :=
      Mori.RationalMap.transformDivisor_single_of_eq_none hP _
    rw [hcomp] at h0
    have hD'D : (D + lam • D₂).coeff P ≠ 0 → D.coeff P ≠ 0 := by
      intro h hD0
      apply h
      have hD0' : D P = 0 := hD0
      have : D₂ P = 0 := by rcases hdd P with h' | h' <;> simp [h', hD0']
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, hD0', this]
      simp
    rcases hfP : Mori.RationalMap.transformPrimeDivisor f P with _ | Q
    · exact hD'D (hnone P hfP)
    · rw [Mori.RationalMap.transformDivisor_single_of_eq_some hfP] at h0
      have hQ := hexcg Q h0
      have hcD := hbc.coeff_transformDivisor hXn.1 hYn hfP D₁
      have h1 : D₁ P ≠ 0 := by
        have := Finsupp.mem_support_iff.mp hQ
        intro h0'
        apply this
        have h2 : (Mori.RationalMap.transformDivisor f D₁).coeff Q = 0 := by rw [hcD]; exact h0'
        exact h2
      rw [hD₁P] at h1
      intro hD0
      apply h1
      split_ifs
      · exact hD0
      · rfl
  unfold HasNeutralModel
  refine ⟨Z, sZ, hZ2, hZ3, πZ, f.comp g, hπZ, ?_, hnoneψ⟩
  exact
    { isCanonicalDivisor := hK
      isQFactorial := hXq
      isDivisoriallyLogTerminal := hdlt
      nonneg_left := hA
      nonneg_right := hB
      nonneg_divisor := hD
      isBirationalContractionOver := hbcψ
      coeff_ne_zero_of_isExceptional := fun P hP =>
        hnoneψ P (transformPrimeDivisor_eq_none_of_isExceptional' hP)
      isQFactorial_target := hltm.isQFactorial_target
      not_subset_augmentedBaseLocusOver := fun W hW => by
        rw [e1] at hW
        rw [hcomp]
        exact hceng W hW
      isDivisoriallyLogTerminal_target := by
        rw [e1]
        exact hltm.isDivisoriallyLogTerminal
      isRelativelyNef := by
        rw [e3]
        exact hltm.isRelativelyNef }

open Classical in
/-- The induction on the number of components of `D` which are not components of `⌊Δ⌋`. -/
private theorem main_aux
    (hA_n : ExistenceOfPlFlips n) (hB_n : SpecialFiniteness n) (hn : 1 ≤ n)
    (hUp : Mori.IsProjectiveVariety ℂ sU) (hUn : Mori.IsNormalVariety ℂ sU)
    {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX) :
    ∀ (d : ℕ) {A B D : RDivisor X}, IsDivisoriallyLogTerminal sX (A + B) → 0 ≤ A →
      A.IsBigOver π → 0 ≤ B → 0 ≤ D →
      RDivisor.RLinearlyEquivalentOver π (Divisor.toRDivisor K + (A + B)) D →
      IsLogSmooth sX (Divisor.toRDivisor (MMP.Intersection.reducedDivisor (A + B + D))) →
      (∀ Z : Set X,
        IsNonKltCentre sX (Divisor.toRDivisor (MMP.Intersection.reducedDivisor (A + B + D))) Z →
          ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X)) →
      Disjoint A.support (DivisorWithCoeffs.roundDown (A + B)).support →
      Disjoint A.support D.support →
      (D.support.filter (fun P => P ∉ (DivisorWithCoeffs.roundDown (A + B)).support)).card = d →
      HasNeutralModel sU n sX π K A B D := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro A B D hdlt hA hAbig hB hD hlin hG hcentre hAS hAD hd
  by_cases hex : ∃ P ∈ D.support, P ∉ (DivisorWithCoeffs.roundDown (A + B)).support
  · obtain ⟨D₂, lam, P₀, hlam, hD₂0, hD₂P, hP₀D, hP₀S, hP₀1, hle⟩ :=
      exists_step_data hdlt hA hB hD hex
    have hdd : ∀ P, D₂ P = 0 ∨ D₂ P = D P := fun P => by
      rw [hD₂P]; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hXq : Fourfold.IsQFactorial sX := isQFactorial_of_isLogSmooth hG
    have hcard := card_lt_of_step hlam hA hB hD hD₂0 hdd hP₀D hP₀S hP₀1
    have hB' : 0 ≤ B + lam • D₂ := add_nonneg hB (smul_nonneg hlam.le hD₂0)
    have hD' : 0 ≤ D + lam • D₂ := add_nonneg hD (smul_nonneg hlam.le hD₂0)
    have hΘ0 : 0 ≤ A + (B + lam • D₂) := add_nonneg hA hB'
    have hsupp : (A + (B + lam • D₂)).support ⊆ (A + B + D).support := by
      intro P hP
      rw [← support_add_add_smul_eq hlam hA hB hD hdd]
      simp only [Finsupp.mem_support_iff] at hP ⊢
      simp only [Finsupp.add_apply] at hP ⊢
      have h1 : 0 ≤ (A + (B + lam • D₂)) P := hΘ0 P
      have h2 : 0 ≤ (D + lam • D₂) P := hD' P
      intro h0
      apply hP
      simp only [Finsupp.add_apply] at h1 h2 h0
      have := hΘ0 P
      simp only [Finsupp.add_apply] at this
      linarith
    have hbd : IsBoundary (A + (B + lam • D₂)) := fun P => by
      refine ⟨hΘ0 P, ?_⟩
      have := hle P
      rw [add_assoc] at this
      exact this
    have hlsΘ : IsLogSmooth sX (A + (B + lam • D₂)) :=
      isLogSmooth_of_support_subset hK hXq hG hΘ0 hsupp
    have hdlt' : IsDivisoriallyLogTerminal sX (A + (B + lam • D₂)) :=
      isDivisoriallyLogTerminal_of_isLogSmooth hlsΘ hbd
    have hlin' : RDivisor.RLinearlyEquivalentOver π
        (Divisor.toRDivisor K + (A + (B + lam • D₂))) (D + lam • D₂) := by
      have := rle_add_right hlin (lam • D₂)
      rwa [show Divisor.toRDivisor K + (A + (B + lam • D₂)) =
        Divisor.toRDivisor K + (A + B) + lam • D₂ by abel]
    have hGeq : MMP.Intersection.reducedDivisor (A + (B + lam • D₂) + (D + lam • D₂)) =
        MMP.Intersection.reducedDivisor (A + B + D) := by
      unfold MMP.Intersection.reducedDivisor
      rw [support_add_add_smul_eq hlam hA hB hD hdd]
    have hG' : IsLogSmooth sX (Divisor.toRDivisor
        (MMP.Intersection.reducedDivisor (A + (B + lam • D₂) + (D + lam • D₂)))) := by
      rw [hGeq]; exact hG
    have hcentre' : ∀ Z : Set X, IsNonKltCentre sX (Divisor.toRDivisor
        (MMP.Intersection.reducedDivisor (A + (B + lam • D₂) + (D + lam • D₂)))) Z →
        ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X) := by
      rw [hGeq]; exact hcentre
    have hAS' := disjoint_roundDown_support (lam := lam) hdd hAS hAD
    have hAD' : Disjoint A.support (D + lam • D₂).support := by
      rw [support_add_smul_eq hlam hD hdd]; exact hAD
    obtain ⟨Y, sY, hYl, hYn, πY, f, hπY, hf, hnone⟩ :=
      ih _ (hd ▸ hcard) hdlt' hA hAbig hB' hD' hlin' hG' hcentre' hAS' hAD' rfl
    exact step_Y hA_n hB_n hn hUp hUn hK hπ hπU hdlt hA hAbig hB hD hlin hAS hlam hD₂0 hD₂P
      hπY hf hnone
  · push Not at hex
    exact base_case hA_n hB_n hn hUp hUn hK hπ hπU hdlt hA hAbig hB hD hlin hG hcentre hAS hex

end Step

/-- **Neutral models of log smooth pairs** (BCHM, §5). Suppose Theorems A and B hold in dimension
`n ≥ 1`. Let `U` be a normal projective variety, `π : X ⟶ U` a projective morphism from a variety
`X` with canonical divisor `K` of dimension `n`, `(X, A + B)` a dlt pair with `A ≥ 0` big over `U`
and `B ≥ 0`, and `D ≥ 0` an `ℝ`-divisor with `K + A + B ∼_{ℝ,U} D`. Let `G` be the reduced divisor
with support `Supp (A + B + D)`, and suppose `(X, G)` is log smooth, no non-klt centre of `(X, G)`
is contained in `𝐁₊(A/U)`, and no component of `A` is a component of `⌊A + B⌋` or of `D`. Then
`(X, A + B)` has a neutral model `f : X ⤏ Y` over `U` with respect to `A` and `D`. -/
@[mmp "lem_bsl_smooth"]
public theorem ExistenceOfPlFlips.exists_isNeutralModel_of_isLogSmooth {n : ℕ}
    (hA_n : ExistenceOfPlFlips n) (hB_n : SpecialFiniteness n) (hn : 1 ≤ n)
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    (hUp : Mori.IsProjectiveVariety ℂ sU) (hUn : Mori.IsNormalVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    {A B D : RDivisor X} (hdlt : IsDivisoriallyLogTerminal sX (A + B))
    (hA : 0 ≤ A) (hAbig : A.IsBigOver π) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hlin : RDivisor.RLinearlyEquivalentOver π (Divisor.toRDivisor K + (A + B)) D)
    (hG : IsLogSmooth sX (Divisor.toRDivisor (MMP.Intersection.reducedDivisor (A + B + D))))
    (hcentre : ∀ Z : Set X,
      IsNonKltCentre sX (Divisor.toRDivisor (MMP.Intersection.reducedDivisor (A + B + D))) Z →
        ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X))
    (hAS : Disjoint A.support (DivisorWithCoeffs.roundDown (A + B)).support)
    (hAD : Disjoint A.support D.support) :
    ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y)
      (πY : Y ⟶ U) (f : X.RationalMap Y),
      πY ≫ sU = sY ∧ RationalMap.IsNeutralModel sX sY π πY n K A B D f := by
  obtain ⟨Y, sY, h1, h2, πY, f, h3, h4, -⟩ :=
    main_aux hA_n hB_n hn hUp hUn hK hπ hπU _ hdlt hA hAbig hB hD hlin hG hcentre hAS hAD rfl
  exact ⟨Y, sY, h1, h2, πY, f, h3, h4⟩

end MMP.BCHM
