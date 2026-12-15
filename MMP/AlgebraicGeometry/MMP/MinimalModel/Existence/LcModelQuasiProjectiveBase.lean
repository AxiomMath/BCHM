module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.LogTerminalModelProjectiveBase
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.SemiampleProjectiveBase
public import MMP.AlgebraicGeometry.MMP.Contraction.SemiampleContraction
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleAbsorbBase
public import MMP.AlgebraicGeometry.MMP.Contraction.BigDivisorContractionBirational
public import MMP.AlgebraicGeometry.Positivity.BigPushforwardContraction
public import MMP.AlgebraicGeometry.Positivity.BigRestrictOpenBase
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.LogTerminalModelRestrictOpen
public import MMP.AlgebraicGeometry.MMP.Compactification.KltCompactificationExists
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.TheoremsAToFAllDimensions
public import MMP.AlgebraicGeometry.Positivity.Big.FiniteBaseModification
public import MMP.AlgebraicGeometry.Positivity.BigPullbackBirational
public import MMP.AlgebraicGeometry.MMP.Compactification.KltCompactificationExistsAux
public import MMP.AlgebraicGeometry.MMP.MinimalModel.CompactifiedBaseRestriction
import all MMP.AlgebraicGeometry.MMP.FiniteGeneration.LogTerminalModelAffineBase
import all MMP.AlgebraicGeometry.Positivity.PseffRestrictOpenBase
public import MMP.AlgebraicGeometry.Positivity.AmpleOpenImmersion
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# The log canonical model data over a normal quasi-projective base

Let `U` be a normal quasi-projective complex variety, `π : X ⟶ U` a projective morphism and
`(X, Δ)` a Kawamata log terminal pair with `K_X + Δ` big over `U`. Then `K_X + Δ` has a log
terminal model `φ : X ⤏ Y` over `U`, and `K_Y + φ_* Δ` is `ℝ`-linearly equivalent to the
pull-back `h^*H` of a divisor `H` ample over `U` along a birational contraction `h : Y ⟶ Z` over
`U`, with `Z` normal and projective over `U`.

One compactifies `π` to a projective morphism `π̄ : X̄ ⟶ Ū` of normal projective varieties with
`(X̄, Δ̄)` klt and `K_X̄ + Δ̄` big over `Ū`. A log terminal model `φ̄ : X̄ ⤏ Ȳ` over `Ū` exists,
and `K_Ȳ + φ̄_* Δ̄` is semiample over `Ū`, hence the pull-back of a divisor ample over `Ū` along a
contraction `h̄ : Ȳ ⟶ Z̄`, which is birational since `K_Ȳ + φ̄_* Δ̄` is big over `Ū`. The
restrictions of `φ̄`, `h̄` and this ample divisor over `U` are `φ`, `h` and `H`.

## Main results

* `BCHM.exists_isLogTerminalModel_isBirationalContraction_of_isBigOver`: the log terminal model
  `φ : X ⤏ Y`, the birational contraction `h : Y ⟶ Z` over `U` and the divisor `H` on `Z` ample
  over `U` with `K_Y + φ_* Δ ∼_ℝ h^*H`.

## Implementation notes

The setting is that of `BCHM.ExistenceOfLogTerminalModels`: varieties over `ℂ` in `Scheme.{0}`,
the scheme-theoretic properties of `X` as instances, `π` a morphism over `ℂ` (`π ≫ s_U = s_X`), and
an explicit canonical divisor `K` of `X` of dimension `n`, so that the klt condition is
`Flips.IsKawamataLogTerminal sX n K Δ`. The projectivity of `π` is part of the bigness
`Mori.RDivisor.IsBigOver π (K + Δ)`, so it is not a separate hypothesis.

The divisor `K_Y + φ_* Δ` is written `φ_* (K + Δ)`, the birational transform
`Mori.RationalMap.transformDivisor φ (K + Δ)`, as in `BCHM.RationalMap.IsLogTerminalModel`. The
pull-back `h^*H` is an `ℝ`-divisor `G` on `Y` with `Flips.IsRCartierPullback h H G`, which also
records that `H` is `ℝ`-Cartier. The instances on `Y` and `Z` needed to speak of these divisors are
quantified together with `Y` and `Z`. The structure morphism of `Z` is `π_Z ≫ s_U`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Theorem 1.2 (2)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

open Helpers_lem_bqp_affine_birational_model

/-- An isomorphism is projective. -/
private theorem isProjective_of_isIso_aux {Y Z : Scheme.{0}} (e : Y ⟶ Z) [IsIso e] :
    IsGrothendieckProjective e := by
  obtain ⟨E, h1, h2, h3, i, hi, hie⟩ := AlgebraicGeometry.isProjective_id Z
  haveI := hi
  exact ⟨E, h1, h2, h3, e ≫ i, inferInstance, by rw [Category.assoc, hie, Category.comp_id]⟩

/-- Bigness over the base descends along a compactification. -/
private theorem isBigOver_of_compactification
    {U Ubar X Xbar : Scheme.{0}} {sUbar : Ubar ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sUbar]
    [IsIntegral Ubar] [CompactSpace U] [QuasiSeparatedSpace U]
    {sX : X ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sX]
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral Xbar] [IsLocallyNoetherian Xbar] [IsNormal Xbar] [CompactSpace Xbar]
    {ι : U ⟶ Ubar} [IsOpenImmersion ι] {j : X ⟶ Xbar} [IsOpenImmersion j]
    {π : X ⟶ U} {πbar : Xbar ⟶ Ubar} (hjπ : j ≫ πbar = π ≫ ι)
    (hrange : j.opensRange = πbar ⁻¹ᵁ ι.opensRange) (hπbar : IsGrothendieckProjective πbar)
    {D : RDivisor X} (hDc : IsCartierCombination D) {Dbar : RDivisor Xbar}
    (hDD : ∀ P, Dbar.coeff (OpenWeilRestriction.primeDivisorMap j P) = D.coeff P)
    (hD : D.IsBigOver π) : Dbar.IsBigOver πbar := by
  classical
  set V : Ubar.Opens := ι.opensRange with hV
  haveI : Nonempty X := ⟨genericPoint X⟩
  have hmem : j (genericPoint X) ∈ πbar ⁻¹ᵁ V := by
    have : j (genericPoint X) ∈ j.opensRange := ⟨_, rfl⟩
    rwa [hrange] at this
  haveI : Nonempty (πbar ⁻¹ᵁ V) := ⟨⟨_, hmem⟩⟩
  haveI : Nonempty V := ⟨⟨πbar (j (genericPoint X)), hmem⟩⟩
  haveI : IsNoetherian Xbar := {}
  haveI : CompactSpace (πbar ⁻¹ᵁ V) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  refine (MMP.Mori.RDivisor.isBigOver_restrictOpen_iff (sU := sUbar) hπbar V Dbar).1 ?_
  obtain ⟨eS, heSiso, heS⟩ := exists_iso_lift_of_opensRange_eq (πbar ⁻¹ᵁ V) j hrange
  obtain ⟨eT, heTiso, heT⟩ := exists_iso_lift_of_opensRange_eq V ι rfl
  haveI := heSiso
  haveI := heTiso
  have hcomm : eS ≫ (πbar ∣_ V) = π ≫ eT := by
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, heT, morphismRestrict_ι,
      ← Category.assoc, heS, hjπ]
  have hpb : IsRCartierPullback (inv eS) D (Dbar.restrictOpen (πbar ⁻¹ᵁ V)) := by
    obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback (inv eS) hDc
    have hGeq : G = Dbar.restrictOpen (πbar ⁻¹ᵁ V) := by
      refine Finsupp.ext fun Q => ?_
      have hη : (OpenWeilRestriction.primeDivisorMap (inv eS) Q).genericPoint =
          (inv eS) Q.genericPoint := OpenWeilRestriction.genericPoint_primeDivisorMap _ Q
      have h1 := MMP.Fourfold.coeff_eq_of_isRCartierPullback (f := inv eS) Q
        (OpenWeilRestriction.primeDivisorMap (inv eS) Q) hη.symm hG
      have hj : inv eS ≫ j = (πbar ⁻¹ᵁ V).ι := by rw [← heS, IsIso.inv_hom_id_assoc]
      have h2 := hDD (OpenWeilRestriction.primeDivisorMap (inv eS) Q)
      rw [primeDivisorMap_comp_eq (inv eS) j _ hj] at h2
      change G.coeff Q = Dbar.coeff (OpenWeilRestriction.primeDivisorMap (πbar ⁻¹ᵁ V).ι Q)
      rw [h2]
      exact h1
    rwa [hGeq] at hG
  have hbig1 := MMP.Mori.RDivisor.IsBigOver.comp_of_isRCartierPullback (sX := sX)
    (isProjective_of_isIso_aux (inv eS)) (isBirationalMorphism_of_isIso _) hD hpb
  have hπ' : inv eS ≫ π = (πbar ∣_ V) ≫ inv eT := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, hcomm, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  rw [hπ'] at hbig1
  exact (MMP.Mori.RDivisor.isBigOver_comp_iff (ν := inv eT) (isBirationalMorphism_of_isIso _)
    (hπ' ▸ MMP.isProjective_comp (isProjective_of_isIso_aux (inv eS)) hD.1) _).1 hbig1

/-- Over a normal projective base `U`, a klt pair `(X, Δ)` with `K + Δ` big over `U` has a log
terminal model `φ : X ⤏ Y` over `U` and a birational contraction `h : Y ⟶ Z` to a normal
projective variety `Z` over `U`, with an `ℝ`-divisor `H` on `Z` ample over `U` such that
`φ_* (K + Δ) ∼_ℝ h^*H`. -/
private theorem exists_data_of_projective {n : ℕ}
    {Ub : Scheme.{0}} {sUb : Ub ⟶ Spec (.of ℂ)} [IsNormal Ub]
    (hUp : Mori.IsProjectiveVariety ℂ sUb)
    {Xb : Scheme.{0}} {sXb : Xb ⟶ Spec (.of ℂ)} [IsIntegral Xb] [IsLocallyNoetherian Xb]
    [IsNormal Xb] [CompactSpace Xb] [LocallyOfFiniteType sXb] {πb : Xb ⟶ Ub}
    (hπ : πb ≫ sUb = sXb) {Kb : Divisor Xb} {Δb : RDivisor Xb}
    (hklt : IsKawamataLogTerminal sXb n Kb Δb)
    (hbig : (Divisor.toRDivisor Kb + Δb).IsBigOver πb) :
    ∃ (Yb : Scheme.{0}) (_ : IsLocallyNoetherian Yb) (_ : IsNormal Yb) (_ : CompactSpace Yb)
      (sYb : Yb ⟶ Spec (.of ℂ)) (ψb : Yb ⟶ Ub) (μb : Xb.RationalMap Yb),
      ψb ≫ sUb = sYb ∧ RationalMap.IsLogTerminalModel sXb sYb πb ψb n Kb Δb μb ∧
      ∃ (Zb : Scheme.{0}) (_ : IsLocallyNoetherian Zb) (_ : IsNormal Zb) (_ : CompactSpace Zb)
        (sZb : Zb ⟶ Spec (.of ℂ)) (πZb : Zb ⟶ Ub) (hb : Yb ⟶ Zb) (Hb : RDivisor Zb)
        (Gb : RDivisor Yb),
        IsNormalVariety ℂ sZb ∧ Mori.IsProjectiveVariety ℂ sZb ∧ πZb ≫ sUb = sZb ∧
          IsBirationalContraction ℂ sZb sYb hb ∧ IsBirationalMorphism hb ∧ hb ≫ πZb = ψb ∧
          Flips.IsRelativelyAmple πZb Hb ∧ IsRCartierPullback hb Hb Gb ∧
          RDivisor.RLinearlyEquivalent
            (Mori.RationalMap.transformDivisor μb (Divisor.toRDivisor Kb + Δb)) Gb := by
  classical
  obtain ⟨Yb, hYn, hYnorm, sYb, ψb, μb, hψs, hltm⟩ :=
    exists_isLogTerminalModel_of_isBigOver hUp hπ hklt (Or.inr hbig)
  haveI := hYn
  haveI := hYnorm
  have hYv : Mori.IsVariety ℂ sYb := hltm.isQuasiProjectiveVariety_target.toIsVariety
  haveI : IsIntegral Yb := hYv.toIsIntegral
  haveI : QuasiCompact sYb := hYv.toQuasiCompact
  haveI : CompactSpace Yb := QuasiCompact.compactSpace_of_compactSpace sYb
  have hsemi := RationalMap.IsLogTerminalModel.isSemiampleOver hUp hπ hψs hltm hklt (Or.inr hbig)
  have hbc := hltm.isNegative.isBirationalContractionOver
  have hYp : Mori.IsProjectiveVariety ℂ sYb :=
    Mori.IsProjectiveVariety.of_isProjective hUp hbc.isGrothendieckProjective_target hψs
  have hYn' : IsNormalVariety ℂ sYb := ⟨hYv, inferInstance⟩
  have hXn : IsNormalVariety ℂ sXb := hklt.1.isNormalVariety
  have hUn : IsNormalVariety ℂ sUb := ⟨hUp.toIsVariety, inferInstance⟩
  have hUq : Mori.IsQuasiProjectiveVariety ℂ sUb := by
    haveI : AlgebraicGeometry.IsProjectiveVariety ℂ sUb := hUp
    exact AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sUb
  obtain ⟨Zb, hZ1, hZ2, hZ3, sZb, πZb, hb, Hb, Gb, hZn, hZp, hπZs, hcontr, hhπ, hamp, hpb, hlin⟩ :=
    MMP.Mori.RDivisor.IsSemiampleOver.exists_isContraction hYn' hYp hUn hUp hψs hsemi
  haveI := hZ1
  haveI := hZ2
  haveI := hZ3
  haveI : Ub.IsSeparated := ⟨isSeparated_terminal_of'' hUn⟩
  have hDbig := MMP.BCHM.RationalMap.IsBirationalContractionOver.isBigOver_transformDivisor
    hXn hYn' hbc hbig
  haveI : IrreducibleSpace Yb := inferInstance
  have hbir : IsBirationalMorphism hb :=
    MMP.Flips.IsContraction.isBirationalMorphism_of_isBigOver hUq hψs hcontr hhπ hpb hDbig hlin
  haveI : IsDominant hb := hbir.isDominant
  have hdim : topologicalKrullDim Yb = topologicalKrullDim Zb :=
    (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sZb sYb hbir).symm
  subst hhπ
  obtain ⟨H', G', hH', hG', hlin'⟩ :=
    MMP.Mori.RDivisor.RLinearlyEquivalentOver.exists_isRelativelyAmple_rLinearlyEquivalent hlin
      hamp hpb
  exact ⟨Yb, hYn, hYnorm, inferInstance, sYb, hb ≫ πZb, μb, hψs, hltm, Zb, hZ1, hZ3, hZ2, sZb,
    πZb, hb, H', G', hZn, hZp, hπZs, ⟨hcontr, hdim⟩, hbir, rfl, hH', hG', hlin'⟩

/-- Pull-backs restrict to the preimage of an open subset. -/
private theorem isRCartierPullback_morphismRestrict
    {Y Z : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    (f : Y ⟶ Z) [IsDominant f] (W : Z.Opens) [Nonempty (f ⁻¹ᵁ W)]
    {D : RDivisor Z} {G : RDivisor Y} (h : IsRCartierPullback f D G) :
    IsRCartierPullback (f ∣_ W) (D.restrictOpen W) (G.restrictOpen (f ⁻¹ᵁ W)) := by
  haveI : Nonempty W :=
    ⟨⟨f (Classical.arbitrary (f ⁻¹ᵁ W)).1, (Classical.arbitrary (f ⁻¹ᵁ W)).2⟩⟩
  haveI : IsNoetherian Y := {}
  haveI : IsNoetherian Z := {}
  haveI : CompactSpace W :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : CompactSpace (f ⁻¹ᵁ W) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : IsDominant W.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty W
  haveI : IsDominant (f ⁻¹ᵁ W).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  haveI : IsDominant (f ∣_ W) := IsDominant.morphismRestrict f W
  have hDc :=
    Helpers_lem_bcv_scaling_step_resolution.isCartierCombination_of_isRCartierPullback_target h
  have hGc := Helpers_lem_bcv_scaling_step_resolution.isCartierCombination_of_isRCartierPullback h
  have h1 := Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen W hDc
  have h2 := Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen (f ⁻¹ᵁ W) hGc
  have h3 : IsRCartierPullback ((f ⁻¹ᵁ W).ι ≫ f) D (G.restrictOpen (f ⁻¹ᵁ W)) :=
    (IsRCartierPullback.comp_iff h).2 h2
  rw [← morphismRestrict_ι] at h3
  exact (IsRCartierPullback.comp_iff h1).1 h3

/-- `ℝ`-linear equivalence restricts to a nonempty open subscheme. -/
private theorem rLinearlyEquivalent_restrictOpen {Y : Scheme.{0}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] (W : Y.Opens) [Nonempty W]
    [CompactSpace W] {D D' : RDivisor Y}
    (h : RDivisor.RLinearlyEquivalent D D') :
    RDivisor.RLinearlyEquivalent (D.restrictOpen W) (D'.restrictOpen W) := by
  haveI : IsDominant W.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty W
  obtain ⟨k, r, φ, hφ⟩ := h
  refine ⟨k, r, fun i => Units.map (rationalFunctionsEquiv' W.ι).toMonoidHom (φ i), ?_⟩
  refine DivisorWithCoeffs.ext' fun P => ?_
  have h1 := congrArg (fun E : RDivisor Y => E.coeff (OpenWeilRestriction.primeDivisorMap W.ι P))
    hφ
  simp only [DivisorWithCoeffs.coeff_sub, MMP.Flips.coeff_sum_smul_toRDivisor,
    Divisor.coeff_toRDivisor, coeff_principalDivisor] at h1 ⊢
  simp only [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_sub]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ord_rationalFunctionsEquiv']

/-- Contractions restrict to the preimage of an open subset of the target. -/
private theorem isContraction_morphismRestrict
    {Y Z : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)} {f : Y ⟶ Z}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    (hf : Flips.IsContraction ℂ sZ sY f) (hZn : IsNormalVariety ℂ sZ)
    (hYn : IsNormalVariety ℂ sY) (W : Z.Opens) [Nonempty (f ⁻¹ᵁ W)] [Nonempty W]
    [CompactSpace W] [CompactSpace (f ⁻¹ᵁ W)] :
    Flips.IsContraction ℂ (W.ι ≫ sZ) ((f ⁻¹ᵁ W).ι ≫ sY) (f ∣_ W) where
  isVariety_target := (hZn.restrictOpen W).1
  isVariety_source := (hYn.restrictOpen (f ⁻¹ᵁ W)).1
  comp_eq := by rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hf.comp_eq]
  isProper := by haveI := hf.isProper; infer_instance
  isIso_app := fun O => by
    rw [morphismRestrict_app]
    have h1 := hf.isIso_app (W.ι ''ᵁ O)
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (Functor.map_isIso Y.presheaf _)

/-- Relative ampleness is stable under composition with an isomorphism of the base. -/
private theorem isRelativelyAmple_comp_iso {Y B B' : Scheme.{0}} [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {g : Y ⟶ B} (e : B ⟶ B') [IsIso e] {A : RDivisor Y}
    (h : Flips.IsRelativelyAmple g A) : Flips.IsRelativelyAmple (g ≫ e) A := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := h
  refine ⟨m, r, L, hm, hr, fun j => ?_, rfl⟩
  obtain ⟨hLc, hamp⟩ := hL j
  exact ⟨hLc, fun W hW => hamp (e ⁻¹ᵁ W) (hW.preimage_of_isIso e)⟩

end Aux

/-- **The log canonical model data over a normal quasi-projective base.** Let `U` be a normal
quasi-projective complex variety, `π : X ⟶ U` a morphism over `ℂ`, `K` a canonical divisor of `X`
of dimension `n` and `(X, Δ)` a klt pair with `K + Δ` big over `U` (so `π` is projective). Then
there are a log terminal model `φ : X ⤏ Y` of `K + Δ` over `U`, with `π_Y : Y ⟶ U` over `ℂ`, a
normal variety `Z` with a projective morphism `π_Z : Z ⟶ U`, a birational contraction `h : Y ⟶ Z`
with `h ≫ π_Z = π_Y`, an `ℝ`-Cartier divisor `H` on `Z` ample over `U` and its pull-back
`G = h^*H` with `K_Y + φ_* Δ = φ_* (K + Δ) ∼_ℝ G`. -/
@[mmp "lem_bmn_qp_semiample_contraction"]
public theorem exists_isLogTerminalModel_isBirationalContraction_of_isBigOver {n : ℕ}
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} [IsNormal U]
    (hU : Mori.IsQuasiProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {K : Divisor X} {Δ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ)
    (hbig : (Divisor.toRDivisor K + Δ).IsBigOver π) :
    ∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (_ : CompactSpace Y)
      (sY : Y ⟶ Spec (.of ℂ)) (πY : Y ⟶ U) (φ : X.RationalMap Y),
      πY ≫ sU = sY ∧ RationalMap.IsLogTerminalModel sX sY π πY n K Δ φ ∧
      ∃ (Z : Scheme.{0}) (_ : IsLocallyNoetherian Z) (_ : IsNormal Z) (_ : CompactSpace Z)
        (sZ : Z ⟶ Spec (.of ℂ)) (πZ : Z ⟶ U) (h : Y ⟶ Z) (H : RDivisor Z) (G : RDivisor Y),
        IsNormalVariety ℂ sZ ∧ IsGrothendieckProjective πZ ∧ πZ ≫ sU = sZ ∧
          IsBirationalContraction ℂ sZ sY h ∧ h ≫ πZ = πY ∧ Flips.IsRelativelyAmple πZ H ∧
          IsRCartierPullback h H G ∧
          RDivisor.RLinearlyEquivalent
            (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) G := by
  classical
  have hC : ExistenceOfLogTerminalModels n := (theoremsAToF n).existenceOfLogTerminalModels
  obtain ⟨Ubar, sUbar, ι, hιo, hUbN, hUbP, hιs, Xbar, hXbI, hXbLN, hXbN, hXbC, sXbar, hXbLF,
    πbar, j, hjo, hXbNv, hXbP, hπbarp, hπbars, hjπ, hrange, Kbar0, hkltbar0⟩ :=
    hC.exists_kltCompactification sU hU sX π hbig.1 hπ K Δ hklt
  haveI := hιo
  haveI := hjo
  haveI := hXbI
  haveI := hXbLN
  haveI := hXbN
  haveI := hXbC
  haveI := hXbLF
  haveI : IsNormal Ubar := hUbN.2
  haveI : IsIntegral Ubar := hUbN.1.toIsIntegral
  haveI : LocallyOfFiniteType sUbar := hUbN.1.toLocallyOfFiniteType
  have hXn : IsNormalVariety ℂ sX := hklt.1.isNormalVariety
  haveI : Nonempty X := ⟨genericPoint X⟩
  have hjs : j ≫ sXbar = sX := by
    rw [← hπbars, ← Category.assoc, hjπ, Category.assoc, hιs, hπ]
  have hKcan : K.IsCanonicalDivisor (j ≫ sXbar) n := by rw [hjs]; exact hklt.2.1
  obtain ⟨Kbar, hKbar, hKc⟩ := exists_isCanonicalDivisor_coeff_primeDivisorMap' hXbNv j hKcan
  have hkltbar : IsKawamataLogTerminal sXbar n Kbar (DivisorWithCoeffs.closure j Δ) :=
    Helpers_thm_bqp_klt_compactification.isKawamataLogTerminal_of_isCanonicalDivisor hXbNv
      hkltbar0.2.1 hKbar hkltbar0
  haveI : IsSeparated sU := hU.toIsVariety.toIsSeparated
  haveI : QuasiCompact sU := hU.toIsVariety.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : LocallyOfFiniteType sU := hU.toIsVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : IsNoetherian U := {}
  haveI : QuasiSeparatedSpace U := inferInstance
  haveI : IsSeparated (Xbar ↘ ⊤_ Scheme) := isSeparated_terminal_of'' hXbNv
  have hDDc : ∀ P, (Divisor.toRDivisor Kbar + DivisorWithCoeffs.closure j Δ).coeff
      (OpenWeilRestriction.primeDivisorMap j P) = (Divisor.toRDivisor K + Δ).coeff P := by
    intro P
    rw [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      Divisor.coeff_toRDivisor, hKc P]
    congr 1
    exact coeff_closure_of_genericPoint_eq'' j Δ
      (OpenWeilRestriction.genericPoint_primeDivisorMap j P).symm
  have hbigbar : (Divisor.toRDivisor Kbar + DivisorWithCoeffs.closure j Δ).IsBigOver πbar :=
    isBigOver_of_compactification (sX := sX) (sUbar := sUbar) hjπ hrange hπbarp
      hklt.2.2.1 hDDc hbig
  obtain ⟨Yb, hYLN, hYN, hYC, sYb, ψb, μb, hψs, hltm, Zb, hZLN, hZN, hZC, sZb, πZb, hb, Hb, Gb,
    hZnv, hZp, hπZs, hbc, hbir, hhπ, hamp, hpbHG, hlinb⟩ :=
    exists_data_of_projective hUbP hπbars hkltbar hbigbar
  subst hhπ
  haveI := hYLN
  haveI := hYN
  haveI := hYC
  haveI := hZLN
  haveI := hZN
  haveI := hZC
  have hYv : Mori.IsVariety ℂ sYb := hltm.isQuasiProjectiveVariety_target.toIsVariety
  have hYnv : IsNormalVariety ℂ sYb := ⟨hYv, hYN⟩
  have hUnv : IsNormalVariety ℂ sU := ⟨hU.toIsVariety, inferInstance⟩
  haveI : IsIntegral Yb := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sYb := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact sYb := hYv.toQuasiCompact
  haveI : Yb.IsSeparated := ⟨isSeparated_terminal_of'' hYnv⟩
  haveI : Ubar.IsSeparated := ⟨isSeparated_terminal_of'' hUbN⟩
  haveI : Xbar.IsSeparated := ⟨isSeparated_terminal_of'' hXbNv⟩
  haveI : U.IsSeparated := ⟨isSeparated_terminal_of'' hUnv⟩
  haveI : IsNoetherian Xbar := {}
  haveI : IsNoetherian Yb := {}
  set V : Ubar.Opens := ι.opensRange with hV
  have hmem : j (genericPoint X) ∈ πbar ⁻¹ᵁ V := by
    have : j (genericPoint X) ∈ j.opensRange := ⟨_, rfl⟩
    rwa [hrange] at this
  haveI : Nonempty (πbar ⁻¹ᵁ V) := ⟨⟨_, hmem⟩⟩
  obtain ⟨φ'', ⟨gbar, hgbar, h, hh, hle, hcomm⟩, hLTM⟩ :=
    RationalMap.IsLogTerminalModel.exists_isLogTerminalModel_restrict hltm V
  subst hh
  haveI : CompactSpace (πbar ⁻¹ᵁ V) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : CompactSpace ((hb ≫ πZb) ⁻¹ᵁ V) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : Nonempty ((hb ≫ πZb) ⁻¹ᵁ V) := by
    haveI : Nonempty h.domain := h.dense_domain.nonempty.to_subtype
    exact ⟨⟨_, (h.hom (Classical.arbitrary _)).2⟩⟩
  obtain ⟨eS, heSiso, heS⟩ := exists_iso_lift_of_opensRange_eq (πbar ⁻¹ᵁ V) j hrange
  obtain ⟨eT, heTiso, heT⟩ := exists_iso_lift_of_opensRange_eq V ι rfl
  haveI := heSiso
  haveI := heTiso
  have hcommT : eS ≫ (πbar ∣_ V) = π ≫ eT := by
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, heT, morphismRestrict_ι,
      ← Category.assoc, heS, hjπ]
  have hfeq : π = eS ≫ (πbar ∣_ V ≫ inv eT) := by
    rw [← Category.assoc, hcommT, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hfYι : ((hb ≫ πZb) ∣_ V ≫ inv eT) ≫ ι = ((hb ≫ πZb) ⁻¹ᵁ V).ι ≫ (hb ≫ πZb) := by
    have : inv eT ≫ ι = V.ι := by rw [← heT, IsIso.inv_hom_id_assoc]
    rw [Category.assoc, this, morphismRestrict_ι]
  have hfYs : ((hb ≫ πZb) ∣_ V ≫ inv eT) ≫ sU = ((hb ≫ πZb) ⁻¹ᵁ V).ι ≫ sYb := by
    rw [← hιs, ← Category.assoc, hfYι, Category.assoc, hψs]
  have hL1 := isLogTerminalModel_comp_iso (inv eT) hLTM
  have hes : eS ≫ ((πbar ⁻¹ᵁ V).ι ≫ sXbar) = sX := by rw [← Category.assoc, heS, hjs]
  have hKc' : ∀ P, (Kbar.restrictOpen (πbar ⁻¹ᵁ V)).coeff
      (OpenWeilRestriction.primeDivisorMap eS P) = K.coeff P := fun P => by
    rw [DivisorWithCoeffs.coeff_restrictOpen, primeDivisorMap_comp_eq eS _ j heS]
    exact hKc P
  haveI : IsSeparated (Xbar ↘ ⊤_ Scheme) := isSeparated_terminal_of'' hXbNv
  have hΘc' : ∀ P, ((DivisorWithCoeffs.closure j Δ).restrictOpen (πbar ⁻¹ᵁ V)).coeff
      (OpenWeilRestriction.primeDivisorMap eS P) = Δ.coeff P := fun P => by
    rw [DivisorWithCoeffs.coeff_restrictOpen, primeDivisorMap_comp_eq eS _ j heS]
    exact coeff_closure_of_genericPoint_eq'' j Δ
      (OpenWeilRestriction.genericPoint_primeDivisorMap j P).symm
  have hL2 := isLogTerminalModel_of_isIso_source eS hes hKc' hΘc' hklt hL1
  rw [← hfeq] at hL2
  have hbcO := hltm.isNegative.isBirationalContractionOver
  have hcontr1 := hL1.isNegative.isBirationalContractionOver
  have hX1n : IsNormalVariety ℂ ((πbar ⁻¹ᵁ V).ι ≫ sXbar) :=
    hLTM.isLogCanonical.1.isNormalVariety
  have hVq := hLTM.isQuasiProjectiveVariety_target.toIsVariety
  have hVn : IsNormalVariety ℂ (((hb ≫ πZb) ⁻¹ᵁ V).ι ≫ sYb) := ⟨hVq, inferInstance⟩
  haveI : IsIntegral (πbar ⁻¹ᵁ V).toScheme := hX1n.1.toIsIntegral
  haveI : IsSeparated (((hb ≫ πZb) ⁻¹ᵁ V).toScheme ↘ ⊤_ Scheme) := isSeparated_terminal_of'' hVn
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_terminal_of'' hXn
  haveI : IsSeparated ((πbar ⁻¹ᵁ V).toScheme ↘ ⊤_ Scheme) := isSeparated_terminal_of'' hX1n
  haveI : IsIntegral ((hb ≫ πZb) ⁻¹ᵁ V).toScheme := hVq.toIsIntegral
  have hX1proj : IsGrothendieckProjective (eS ≫ (πbar ∣_ V ≫ inv eT)) :=
    MMP.isProjective_comp (isProjective_of_isIso_aux eS) hcontr1.isGrothendieckProjective
  have hRel : ∀ {R : Type} [AddCommMonoid R] (D : DivisorWithCoeffs R Xbar)
      (DS : DivisorWithCoeffs R X),
      (∀ P, D.coeff (OpenWeilRestriction.primeDivisorMap j P) = DS.coeff P) →
      Mori.RationalMap.transformDivisor (eS.toRationalMap.comp h.toRationalMap) DS =
        (Mori.RationalMap.transformDivisor μb D).restrictOpen ((hb ≫ πZb) ⁻¹ᵁ V) := by
    intro R _ D DS hD
    rw [transformDivisor_comp_iso eS hes hXn hX1n hVn hX1proj hcontr1.isGrothendieckProjective
      hcontr1 DS,
      transformDivisor_iso_eq eS DS (D.restrictOpen (πbar ⁻¹ᵁ V)) (fun P => by
        rw [DivisorWithCoeffs.coeff_restrictOpen, primeDivisorMap_comp_eq eS _ j heS]
        exact hD P)]
    exact transformDivisor_restrict_of_rep hbcO V gbar hgbar h hle hcomm D
  haveI : IsDominant hb := hbir.isDominant
  haveI : Nonempty (hb ⁻¹ᵁ (πZb ⁻¹ᵁ V)) := inferInstanceAs (Nonempty ((hb ≫ πZb) ⁻¹ᵁ V))
  haveI : Nonempty (πZb ⁻¹ᵁ V) :=
    ⟨⟨hb (Classical.arbitrary (hb ⁻¹ᵁ (πZb ⁻¹ᵁ V))).1,
      (Classical.arbitrary (hb ⁻¹ᵁ (πZb ⁻¹ᵁ V))).2⟩⟩
  haveI : IsNoetherian Zb := {}
  haveI : CompactSpace (πZb ⁻¹ᵁ V) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : CompactSpace (hb ⁻¹ᵁ (πZb ⁻¹ᵁ V)) :=
    inferInstanceAs (CompactSpace ((hb ≫ πZb) ⁻¹ᵁ V))
  haveI : IsIntegral Zb := hZnv.1.toIsIntegral
  have hfZι : (πZb ∣_ V ≫ inv eT) ≫ ι = (πZb ⁻¹ᵁ V).ι ≫ πZb := by
    have : inv eT ≫ ι = V.ι := by rw [← heT, IsIso.inv_hom_id_assoc]
    rw [Category.assoc, this, morphismRestrict_ι]
  have hZVn : IsNormalVariety ℂ ((πZb ⁻¹ᵁ V).ι ≫ sZb) := hZnv.restrictOpen _
  have hYVn : IsNormalVariety ℂ ((hb ⁻¹ᵁ (πZb ⁻¹ᵁ V)).ι ≫ sYb) := hYnv.restrictOpen _
  haveI : Mori.IsVariety ℂ ((πZb ⁻¹ᵁ V).ι ≫ sZb) := hZVn.1
  haveI : Mori.IsVariety ℂ ((hb ⁻¹ᵁ (πZb ⁻¹ᵁ V)).ι ≫ sYb) := hYVn.1
  have hπZp : IsGrothendieckProjective πZb :=
    IsProjective.of_comp πZb sUbar (hπZs ▸ IsProjectiveMorphism.isProjective hZp.isProjective)
  refine ⟨(hb ⁻¹ᵁ (πZb ⁻¹ᵁ V)).toScheme, inferInstance, inferInstance, inferInstance,
    (hb ⁻¹ᵁ (πZb ⁻¹ᵁ V)).ι ≫ sYb, (hb ≫ πZb) ∣_ V ≫ inv eT,
    eS.toRationalMap.comp h.toRationalMap,
    hfYs, hL2, (πZb ⁻¹ᵁ V).toScheme, inferInstance, inferInstance, inferInstance,
    (πZb ⁻¹ᵁ V).ι ≫ sZb, πZb ∣_ V ≫ inv eT, hb ∣_ (πZb ⁻¹ᵁ V),
    Hb.restrictOpen (πZb ⁻¹ᵁ V), Gb.restrictOpen (hb ⁻¹ᵁ (πZb ⁻¹ᵁ V)), hZVn, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact MMP.isProjective_comp
      (IsProjective.of_isPullback (isPullback_morphismRestrict πZb V) hπZp)
      (isProjective_of_isIso_aux _)
  · rw [← hιs, ← Category.assoc, hfZι, Category.assoc, hπZs]
  · refine ⟨isContraction_morphismRestrict hbc.toIsContraction hZnv hYnv (πZb ⁻¹ᵁ V), ?_⟩
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism
      ((πZb ⁻¹ᵁ V).ι ≫ sZb) ((hb ⁻¹ᵁ (πZb ⁻¹ᵁ V)).ι ≫ sYb)
      (isBirationalMorphism_morphismRestrict hbir (πZb ⁻¹ᵁ V))).symm
  · rw [← Category.assoc, ← morphismRestrict_comp]
  · exact isRelativelyAmple_comp_iso (inv eT)
      (MMP.Mori.RDivisor.isRelativelyAmple_restrictOpen πZb V hamp)
  · exact isRCartierPullback_morphismRestrict hb (πZb ⁻¹ᵁ V) hpbHG
  · have key := rLinearlyEquivalent_restrictOpen ((hb ≫ πZb) ⁻¹ᵁ V) hlinb
    have e := hRel (R := ℝ) _ _ hDDc
    exact Eq.mpr (congrArg (fun T => RDivisor.RLinearlyEquivalent T
      (Gb.restrictOpen ((hb ≫ πZb) ⁻¹ᵁ V))) e) key

end MMP.BCHM
