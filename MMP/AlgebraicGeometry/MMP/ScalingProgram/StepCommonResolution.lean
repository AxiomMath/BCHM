module
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.Step
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepTargetProjective
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepTargetNormalProjective
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepBirationalContraction
public import MMP.AlgebraicGeometry.Singularities.LogResolution.AntiAmpleCommonResolution
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Morphisms.Birational.NoContractedCurveIso
public import MMP.AlgebraicGeometry.Divisor.Negativity.NegativityLemma
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NefWeakModelStep
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.MMP.Threefold.CurveNegativity
public import MMP.Combinatorics.WeightedGraph.ChainDeterminant
public import MMP.AlgebraicGeometry.Intersection.CurveProjectionFormula
public import MMP.AlgebraicGeometry.Intersection.OneCyclePushforward
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveFieldExtension
public import MMP.AlgebraicGeometry.Intersection.RIntersectionNumber

/-!
# The structure of a step of the minimal model program on a common resolution

Let `φ : X ⤏ Y` be a step of the minimal model program for `K_X + Δ` over `U`, with contraction
`f : X ⟶ Z` and `f_Y : Y ⟶ Z`, such that `K_Y + φ_* Δ` is `ℝ`-Cartier, where `K_Y = φ_* K_X`.
Then there are a common resolution `(W, p, q)` of `φ` with `W` smooth and a closed subset
`Z_E ⊆ Z` such that `f ∘ p = f_Y ∘ q`, the `ℝ`-divisor `E = p^*(K_X + Δ) - q^*(K_Y + φ_* Δ)` is
effective with support `(f ∘ p)⁻¹(Z_E)`, `f` and `f_Y` are isomorphisms over `Z ∖ Z_E`, and `φ`
is defined on `f⁻¹(Z ∖ Z_E)` and restricts to an isomorphism `f⁻¹(Z ∖ Z_E) ≅ f_Y⁻¹(Z ∖ Z_E)`.

The resolution is a smooth common resolution of `φ`; `-E` is nef over `Z`, negative on the curves
contracted over `Z` which are not contracted by `p` or by `q`, and `q_* E = 0`, so the negativity
lemma gives `E ≥ 0` and that `Supp E` is a union of fibres over `Z`. Over `Z ∖ Z_E` neither `f`
nor `f_Y` contracts a curve.

## Main results

* `BCHM.IsMMPStep.exists_isCommonResolution`: the common resolution `(W, p, q)` and the closed
  subset `Z_E ⊆ Z`.

## Implementation notes

The canonical divisor of `Y` is the push-forward `φ_* K` of the canonical divisor `K` of `X`;
the divisor `E` is only meaningful when `K_X` and `K_Y` are the divisors of one rational form,
which is what this choice achieves. The pull-backs `p^*(K_X + Δ)` and `q^*(K_Y + φ_* Δ)` are
`ℝ`-divisors on `W` related to their arguments by `Flips.IsRCartierPullback`. The support of `E`
is `Mori.DivisorWithCoeffs.supp`, and `Z ∖ Z_E` is the open `Z_E.compl`. That `f` is an
isomorphism over `Z ∖ Z_E` is `IsIso (f ∣_ Z_E.compl)`. That `φ` is defined on `O = f⁻¹(Z ∖ Z_E)`
and restricts to an isomorphism `ι : O ≅ O'` onto `O' = f_Y⁻¹(Z ∖ Z_E)` is the existence of a
representative of `φ` whose domain contains `O` and whose restriction to `O` is `ι` followed by
the inclusion of `O'`, as in `Mori.RationalMap.IsIsoNear`.

The base field is `ℂ`, as in [BCHM], and the schemes live in `Scheme.{0}`, as for the
existence of smooth common resolutions.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.IsMMPStep

open MMP.Mori MMP.Flips

/-- The birational transform commutes with change of coefficients. -/
private theorem transformDivisor_mapCoeffsAddMonoidHom_aux {X' Y' : Scheme.{0}} {R S : Type*}
    [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (φ : X'.RationalMap Y')
    (D : DivisorWithCoeffs R X') :
    Mori.RationalMap.transformDivisor φ (DivisorWithCoeffs.mapCoeffsAddMonoidHom f D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Finsupp.single Q r) =
          Finsupp.single Q (f r) := fun Z Q => by
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero (DivisorWithCoeffs.mapCoeffsAddMonoidHom f)).symm
    · exact (h1 Y' Q).symm

/-- The birational transform commutes with regarding a divisor as an `ℝ`-divisor. -/
private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) :=
  transformDivisor_mapCoeffsAddMonoidHom_aux _ φ D

/-- If a proper curve `C'` is contracted by `h` and `C` maps onto it under `g`, then `g ≫ h`
contracts `C`. -/
public theorem isContractedBy_comp_of_apply_point_eq {W T Z : Scheme.{0}}
    {sW : W ⟶ Spec (.of ℂ)} {sT : T ⟶ Spec (.of ℂ)} {g : W ⟶ T} {h : T ⟶ Z}
    {C : ProperCurve sW} {C' : ProperCurve sT} (hC : C'.IsContractedBy h)
    (hCp : g C.point = C'.point) : C.IsContractedBy (g ≫ h) := by
  intro w hw
  have hgw : g w ∈ closure ({C'.point} : Set T) := by
    rw [← hCp]
    exact specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hw).map g.continuous)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hC (g w) hgw, hCp]

/-- **The structure of a step on a common resolution.** Let `φ : X ⤏ Y` be a step of the minimal
model program for `K + Δ` over `U` with contraction `f : X ⟶ Z` and `f_Y : Y ⟶ Z`, such that
`K_Y + φ_* Δ` is `ℝ`-Cartier, where `K_Y = φ_* K`. Then there are a common resolution `(W, p, q)`
of `φ` with `W` smooth, pull-backs `p^*(K + Δ)` and `q^*(K_Y + φ_* Δ)` to `W`, and a closed subset
`Z_E ⊆ Z` such that `f ∘ p = f_Y ∘ q`, `E = p^*(K + Δ) - q^*(K_Y + φ_* Δ)` is effective with
support `(f ∘ p)⁻¹(Z_E)`, `f` and `f_Y` restrict to isomorphisms over `Z ∖ Z_E`, and `φ` is defined
on `f⁻¹(Z ∖ Z_E)` and restricts there to an isomorphism onto `f_Y⁻¹(Z ∖ Z_E)`. -/
@[mmp "lem_bcv_scaling_step_resolution"]
public theorem exists_isCommonResolution
    {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y}
    (hφ : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    (hKY : IsCartierCombination
      (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
        Mori.RationalMap.transformDivisor φ Δ)) :
    ∃ (W : Scheme.{0}) (p : W ⟶ X) (q : W ⟶ Y), IsCommonResolution sX sY φ p q ∧
      IsSmoothScheme (p ≫ sX) ∧ p ≫ f = q ≫ fY ∧
      ∃ (_ : IsLocallyNoetherian W) (_ : IsNormal W) (_ : CompactSpace W)
        (pD qD : RDivisor W) (ZE : TopologicalSpace.Closeds Z),
        IsRCartierPullback p (Divisor.toRDivisor K + Δ) pD ∧
        IsRCartierPullback q
          (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
            Mori.RationalMap.transformDivisor φ Δ) qD ∧
        (pD - qD).IsEffective ∧
        ((pD - qD).supp : Set W) = (p ≫ f) ⁻¹' (ZE : Set Z) ∧
        IsIso (f ∣_ ZE.compl) ∧ IsIso (fY ∣_ ZE.compl) ∧
        ∃ (ι : (f ⁻¹ᵁ ZE.compl).toScheme ≅ (fY ⁻¹ᵁ ZE.compl).toScheme) (g : X.PartialMap Y),
          g.toRationalMap = φ ∧ ∃ hO : f ⁻¹ᵁ ZE.compl ≤ g.domain,
            X.homOfLE hO ≫ g.hom = ι.hom ≫ (fY ⁻¹ᵁ ZE.compl).ι := by
  classical
  have hc := hφ.isContractionOfExtremalRay
  have hXn : IsNormalVariety ℂ sX := hc.isNormalVariety_source
  have hZn : IsNormalVariety ℂ sZ := hc.isNormalVariety_target
  have hYn : IsNormalVariety ℂ sY := hφ.isNormalVariety
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := hXn.1
  have hYv : AlgebraicGeometry.IsVariety ℂ sY := hYn.1
  have hZv : AlgebraicGeometry.IsVariety ℂ sZ := hZn.1
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : IsNormal Z := hZn.2
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
  haveI : QuasiCompact sX := hXv.toQuasiCompact
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : IsSeparated sX := hXv.toIsSeparated
  haveI : IsSeparated sY := hYv.toIsSeparated
  haveI : IsSeparated sZ := hZv.toIsSeparated
  haveI : IsProper f := hc.isContraction.isProper
  haveI : IsProper fY := hφ.isGrothendieckProjective.isProper
  have hfs : f ≫ sZ = sX := hc.isContraction.comp_eq
  have hfYs : fY ≫ sZ = sY := hφ.comp_eq
  have hanti : IsRelativelyAntiAmple f (Divisor.toRDivisor K + Δ) := by
    rcases hφ.divisorial_or_flip with ⟨hdv, -, -⟩ | hfl
    · exact hdv.isRelativelyAntiAmple
    · exact hfl.isFlippingContraction.isRelativelyAntiAmple
  have hfb : IsBirationalMorphism f := by
    rcases hφ.divisorial_or_flip with ⟨hdv, -, -⟩ | hfl
    · exact (IsBirationalContraction.surjective_and_isBirational (k := ℂ)
        hdv.isBirationalContraction).2
    · exact IsSmall.isBirationalMorphism sZ sX hfl.isFlippingContraction.isSmall
  have hDcc : IsCartierCombination (Divisor.toRDivisor K + Δ) := by
    obtain ⟨m, r, L, hL, hKΔ, -⟩ := hφ.isNegative
    exact ⟨m, r, L, hL, by simpa only [toRDivisor_eq_mapCoeffs] using hKΔ⟩
  haveI : Z.IsSeparated :=
    Stacks.HQuasiProjectiveDimensionOne.isSeparated_of_isSeparated_over_field sZ
  set DY : RDivisor Y := Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
    Mori.RationalMap.transformDivisor φ Δ with hDY
  have hDYeq : Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ) = DY := by
    rw [map_add, transformDivisor_toRDivisor_aux]
  have hYpos : ∀ Γ : ProperCurve sY, Γ.IsContractedBy fY →
      ∀ y, HasIntersectionNumber sY DY Γ y → 0 < y := by
    rcases hφ.divisorial_or_flip with ⟨-, hiso, -⟩ | hfl
    · intro Γ hΓ
      exact absurd hΓ (Γ.not_isContractedBy_of_isIso fY)
    · intro Γ hΓ y hy
      have hamp := hfl.isFlip.isRelativelyAmple_transform
      rw [hDYeq] at hamp
      exact hamp.pos_of_hasIntersectionNumber hYn hZn fY hfYs Γ hΓ hy
  have hXneg : ∀ Γ : ProperCurve sX, Γ.IsContractedBy f →
      ∀ y, HasIntersectionNumber sX (Divisor.toRDivisor K + Δ) Γ y → y < 0 :=
    fun Γ hΓ y hy => hanti.neg_of_hasIntersectionNumber hXn hZn f hfs Γ hΓ hy
  have hbc := hφ.isBirationalContractionOver
  haveI : AlgebraicGeometry.IsQuasiProjectiveVariety ℂ sU :=
    hφ.isProjectiveVariety_base.isQuasiProjectiveVariety
  have hπYs : (fY ≫ πZ) ≫ sU = sY := by
    rw [Category.assoc, hc.comp_eq_target, hfYs]
  obtain ⟨W, p, q, hpq, hsm, hWln, hWn, hWc, F, -, -, -, -⟩ :=
    MMP.Mori.RationalMap.IsBirational.exists_isCommonResolution_isRelativelyAmpleCartier_neg sU
      hXn hYn hbc.isGrothendieckProjective hbc.isGrothendieckProjective_target hc.comp_eq_source hπYs
      hbc.isBirational hbc.isOver
  haveI := hWln
  haveI := hWn
  haveI := hWc
  have hW : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : QuasiCompact (p ≫ sX) := hW.1.toQuasiCompact
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hqY : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hW' : IsNormalVariety ℂ (q ≫ sY) := by rwa [hqY]
  have hmod : MMP.Flips.RationalMap.IsOver f fY φ := by
    rcases hφ.divisorial_or_flip with ⟨-, -, hmod⟩ | hfl
    · exact hmod.2
    · exact hfl.isFlip.isModificationOf.2
  obtain ⟨h', hinv, hcomp⟩ := hpq.exists_isInverse_compHom
  have hh : p ≫ f = q ≫ fY := MMP.Fourfold.comp_eq_comp_of_isOver f fY hmod p q h' hinv hcomp
  obtain ⟨pD, hpD, -⟩ := existsUnique_isRCartierPullback p hDcc
  obtain ⟨qD, hqD, -⟩ := existsUnique_isRCartierPullback q hKY
  have hq0 : Mori.RationalMap.transformDivisor (X := W) q.toRationalMap (pD - qD) = 0 := by
    have h1 := hbc.transformDivisor_of_isRCartierPullback hXn hYn hpq hpD
    have h2 := MMP.Flips.transformDivisor_of_isRCartierPullback hYn hW'
      hpq.isBirationalMorphism_snd hqD
    rw [map_sub, h1, hDYeq, h2, sub_self]
  have hCCE : IsCartierCombination (pD - qD) :=
    hpD.isCartierCombination_pullback.sub hqD.isCartierCombination_pullback
  have hest := fun C hC => IsRCartierPullback.hasIntersectionNumber_sub_nonpos (sW := p ≫ sX) rfl
    hqY hh hpD hqD hXneg hYpos C hC
  have hnefh : IsRelativelyNef ℂ (p ≫ sX) (p ≫ f) (-(pD - qD)) := by
    rw [isRelativelyNef_iff_hasIntersectionNumber]
    refine ⟨hCCE.neg, fun C hC x hx => ?_⟩
    obtain ⟨e, he⟩ := hCCE.exists_hasIntersectionNumber C
    have hxe : x = -e := hx.unique he.neg
    have := (hest C hC).1 e he
    linarith
  have hnefh' := (isRelativelyNef_iff_hasIntersectionNumber (sX := p ≫ sX) (p ≫ f)).1 hnefh
  have hnefq : IsRelativelyNef ℂ (p ≫ sX) q (-(pD - qD)) :=
    (isRelativelyNef_iff_hasIntersectionNumber q).2 ⟨hnefh'.1, fun C hC x hx => hnefh'.2 C (by
      rw [hh]
      intro y hy
      simp only [Scheme.Hom.comp_base, TopCat.comp_app, hC y hy]) x hx⟩
  haveI hWqp : AlgebraicGeometry.IsQuasiProjectiveVariety ℂ (p ≫ sX) :=
    (isQuasiProjectiveVariety_iff ℂ _).2 ⟨hW.1, IsQuasiProjective.comp p sX
      (isQuasiProjective_of_isProjective hpq.isGrothendieckProjective_fst)
      ((isQuasiProjectiveVariety_iff ℂ sX).1
        hφ.isProjectiveVariety_source.isQuasiProjectiveVariety).2⟩
  have hEeff : (pD - qD).IsEffective :=
    MMP.Flips.isEffective_of_isRelativelyNef_neg_of_isEffective_transformDivisor ℂ sY (p ≫ sX)
      hYn hW q hqY
      (MMP.isProjectiveMorphism_of_isProper_of_isQuasiProjectiveVariety (p ≫ sX) sY q hqY)
      hpq.isBirationalMorphism_snd hCCE hnefq
      (by rw [hq0]; exact DivisorWithCoeffs.isEffective_iff_nonneg.2 le_rfl)
  have hfibres := MMP.Flips.preimage_singleton_subset_supp_or_disjoint_of_isRelativelyNef_neg ℂ
    sZ (p ≫ sX) hZn hW (p ≫ f) (by rw [Category.assoc, hfs])
    (MMP.Fourfold.Crepant.isBirationalMorphism_comp hpq.isBirationalMorphism_fst hfb)
    hCCE hEeff hnefh
  haveI : Surjective p := surjective_of_isDominant_of_isClosed_range p p.isClosedMap.isClosed_range
  haveI : Surjective q := surjective_of_isDominant_of_isClosed_range q q.isClosedMap.isClosed_range
  haveI : LocallyOfFiniteType (p ≫ sX) := hW.1.toLocallyOfFiniteType
  let ZE : TopologicalSpace.Closeds Z :=
    ⟨(p ≫ f) '' ((pD - qD).supp : Set W), (p ≫ f).isClosedMap _ (pD - qD).supp.isClosed⟩
  have hsupp : (((pD - qD).supp : Set W)) = (p ≫ f) ⁻¹' (ZE : Set Z) := by
    refine Set.Subset.antisymm (fun x hx => ⟨x, hx, rfl⟩) ?_
    rintro x ⟨y, hy, hyx⟩
    rcases hfibres ((p ≫ f) x) with hsub | hdisj
    · exact hsub (show x ∈ (p ≫ f) ⁻¹' {(p ≫ f) x} from rfl)
    · exact absurd hy (Set.disjoint_left.1 hdisj (show y ∈ (p ≫ f) ⁻¹' {(p ≫ f) x} from hyx))
  have hzero : ∀ C : ProperCurve (p ≫ sX), C.IsContractedBy (p ≫ f) →
      (p ≫ f) C.point ∉ (ZE : Set Z) →
        ∀ e, HasIntersectionNumber (p ≫ sX) (pD - qD) C e → e = 0 := by
    intro C hC hz e he
    refine HasIntersectionNumber.eq_zero_of_disjoint hsm C (fun c hc => hz ?_) he
    have h1 : (p ≫ f) (C.ι c) = (p ≫ f) C.point :=
      hC _ (by rw [← C.range_ι]; exact ⟨c, rfl⟩)
    rw [← h1]
    have : C.ι c ∈ (((pD - qD).supp : Set W)) := hc
    rwa [hsupp] at this
  have hnonempty : ((f ⁻¹ᵁ ZE.compl : X.Opens) : Set X).Nonempty := by
    refine ⟨p (genericPoint W), ?_⟩
    change f (p (genericPoint W)) ∈ (ZE : Set Z)ᶜ
    intro hmem
    have : genericPoint W ∈ (((pD - qD).supp : Set W)) := by
      rw [hsupp]; exact hmem
    exact MMP.Fourfold.genericPoint_notMem_supp (pD - qD) this
  have hfiso : IsIso (f ∣_ ZE.compl) := by
    refine isIso_morphismRestrict_of_forall_isContractedBy hXv hZn f hfs hfb ZE.compl ?_
    intro C_X hC hmem
    obtain ⟨C, hCp, hd⟩ := MMP.Fourfold.exists_properCurve_map_eq (p ≫ sX) sX p rfl C_X
    have hCc : C.IsContractedBy (p ≫ f) := isContractedBy_comp_of_apply_point_eq hC hCp
    have hz : (p ≫ f) C.point ∉ (ZE : Set Z) := by
      rwa [Scheme.Hom.comp_apply, hCp]
    obtain ⟨e, he⟩ := hCCE.exists_hasIntersectionNumber C
    have h0 := hzero C hCc hz e he
    have hpc : IsProperCurve sX (p C.point) := by rw [hCp]; exact C_X.isProperCurve
    have := (hest C hCc).2.1 hpc hd e he
    linarith
  have hfYiso : IsIso (fY ∣_ ZE.compl) := by
    rcases hφ.divisorial_or_flip with ⟨-, hiso, -⟩ | hfl
    · haveI := hiso
      infer_instance
    · refine isIso_morphismRestrict_of_forall_isContractedBy hYv hZn fY hfYs
        (IsSmall.isBirationalMorphism sZ sY hfl.isFlip.isSmall) ZE.compl ?_
      intro C_Y hC hmem
      obtain ⟨C, hCp, hd⟩ := MMP.Fourfold.exists_properCurve_map_eq (p ≫ sX) sY q hqY C_Y
      have hCc : C.IsContractedBy (p ≫ f) := by
        rw [hh]
        exact isContractedBy_comp_of_apply_point_eq hC hCp
      have hz : (p ≫ f) C.point ∉ (ZE : Set Z) := by
        rwa [hh, Scheme.Hom.comp_apply, hCp]
      obtain ⟨e, he⟩ := hCCE.exists_hasIntersectionNumber C
      have h0 := hzero C hCc hz e he
      have hpc : IsProperCurve sY (q C.point) := by rw [hCp]; exact C_Y.isProperCurve
      have := (hest C hCc).2.2 hpc hd e he
      linarith
  haveI := hfiso
  haveI := hfYiso
  obtain ⟨ι, g, hg, hO, hgι⟩ :=
    Scheme.RationalMap.exists_partialMap_of_isIso_morphismRestrict (f := f) (fY := fY) hmod
      ZE.compl hnonempty
  exact ⟨W, p, q, hpq, hsm, hh, hWln, hWn, hWc, pD, qD, ZE, hpD, hqD, hEeff, hsupp, hfiso,
    hfYiso, ι, g, hg, hO, hgι⟩

end MMP.BCHM.IsMMPStep
