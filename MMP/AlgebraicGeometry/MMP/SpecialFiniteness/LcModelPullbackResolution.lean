module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogCanonicalModel
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.AmpleModelPullbackExceptional
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardComp
public import MMP.AlgebraicGeometry.MMP.Contraction.ProjectiveBirationalContraction
public import MMP.AlgebraicGeometry.Morphisms.Birational.MorphismInCodimOne
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompResolution
public import MMP.AlgebraicGeometry.Morphisms.Birational.PartialMapComp

/-!
# A log canonical model pulled back to a resolution

Let `π : X ⟶ U` be a projective morphism of normal varieties, `φ : X ⤏ Y` a log canonical model
of `K_X + Θ` over `U`, and `f : X' ⟶ X` a projective birational morphism. Let `E ≥ 0` be an
`ℝ`-divisor on `X'` all of whose components are exceptional over `X`, and `Θ'` an `ℝ`-divisor on
`X'` such that `(X', Θ')` is log canonical and `K_{X'} + Θ' ∼_{ℝ,U} f^*(K_X + Θ) + E`. Then
`φ ∘ f` is a log canonical model of `K_{X'} + Θ'` over `U`.

## Main results

* `BCHM.RationalMap.IsLogCanonicalModel.comp_of_rLinearlyEquivalentOver`: `φ ∘ f` is a log
  canonical model of `K_{X'} + Θ'` over `U`.

## Implementation notes

The pull-back `f^*(K_X + Θ)` is an `ℝ`-divisor `fD` on `X'` with
`Flips.IsRCartierPullback f (K_X + Θ) fD`, and a component `P` of `E` is exceptional over `X` in
the sense of `Flips.IsExceptionalPrimeDivisor`. The structure morphism of `X'` is `f ≫ s_X`, and
the composite `φ ∘ f` is `f.toRationalMap.comp φ`.

In [BCHM] `U` is a normal projective variety, `X'` is smooth, `(X, Θ)` is log canonical and
`K_X`, `K_{X'}` are computed from one rational top form. These are not hypotheses here. The log
canonicity of `(X, Θ)`, the normality of `X` and the projectivity of `π` are part of the log
canonical model condition on `φ`. Smoothness of `X'` serves in [BCHM] to make `E` and
`K_{X'} + Θ'` `ℝ`-Cartier: the second is part of the log canonicity of `(X', Θ')`, and then `E`
is `ℝ`-Cartier, being the difference of `K_{X'} + Θ' - f^*(K_X + Θ)` and an `ℝ`-combination of
principal and Cartier divisors. The conclusion depends on `K_{X'} + Θ'` only through its class
under `∼_{ℝ,U}`, and the hypothesis is stated with arbitrary canonical divisors `K_X`, `K_{X'}`;
replacing either by a linearly equivalent one does not change it, so the choice of a common
rational top form is not needed. The dimensions `n` of `X` and `n'` of `X'` attached to the
canonical divisors are separate arguments.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section LinearEquivalence

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rLE_symm {π : X ⟶ U} {A B : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) : RDivisor.RLinearlyEquivalentOver π B A := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  refine ⟨k, l, fun i => -r i, φ, fun j => -s j, L, hL, ?_⟩
  rw [← neg_sub, h]
  simp only [neg_smul, Finset.sum_neg_distrib, neg_add_rev]
  abel

private theorem rLE_trans {π : X ⟶ U} {A B C : RDivisor X}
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

private theorem isCartierCombination_of_rLE {π : X ⟶ U} {A B : RDivisor X}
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

private theorem isCartierCombination_sub {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    {A B : RDivisor X} (hA : IsCartierCombination A) (hB : IsCartierCombination B) :
    IsCartierCombination (A - B) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hA
  obtain ⟨m', r', L', hL', rfl⟩ := hB
  refine ⟨m + m', Fin.append r (fun j => -r' j), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, sub_eq_add_neg, neg_smul,
      Finset.sum_neg_distrib]

/-- Projectivity of a morphism is preserved by post-composition with a closed immersion
`ι : Z ⟶ U`: the projective bundle `ℙ_Z(ℰ)` of a quasi-coherent module of finite type on `Z` is the
closed subscheme `ℙ_U(ι_* ℰ) ×_U Z` of `ℙ_U(ι_* ℰ)`. -/
private theorem isProjective_comp_closedImmersion_right {X Z U : Scheme.{u}} (g : X ⟶ Z)
    (ι : Z ⟶ U) [IsClosedImmersion ι] (hg : IsProjective g) : IsProjective (g ≫ ι) := by
  obtain ⟨E, hE1, hE2, hqc, i, ⟨hi, hcomp⟩⟩ := hg
  haveI : SheafOfModules.IsQuasicoherent ((Scheme.Modules.pushforward ι).obj E) :=
    Stacks.Modules.isQuasicoherent_pushforward_of_isAffineHom ι E hE1
  haveI : SheafOfModules.IsFiniteType ((Scheme.Modules.pushforward ι).obj E) :=
    Stacks.AlgebraicGeometry.FinitePushforwardCoherent.isFiniteType_pushforward ι E
  haveI : (Scheme.Modules.pushforward ι).Full := Stacks.ClosedImmersion.full_pushforward ι
  haveI : (Scheme.Modules.pushforward ι).Faithful := Stacks.ClosedImmersion.faithful_pushforward ι
  haveI : IsIso (Scheme.Modules.pullbackPushforwardAdjunction ι).counit :=
    Adjunction.counit_isIso_of_R_fully_faithful _
  let a : E ≅ (Scheme.Modules.pullback ι).obj ((Scheme.Modules.pushforward ι).obj E) :=
    (asIso ((Scheme.Modules.pullbackPushforwardAdjunction ι).counit.app E)).symm
  obtain ⟨e, he⟩ := projectiveBundleBaseChangeComparison ι ((Scheme.Modules.pushforward ι).obj E)
    (Stacks.SymGraded.isQuasicoherentPieces_of_isQuasicoherent _) E hqc a
  haveI : IsClosedImmersion (i ≫ e.hom ≫ Limits.pullback.snd ι
    (Stacks.SymGraded.schemeProjectiveBundle ((Scheme.Modules.pushforward ι).obj E)
      (Stacks.SymGraded.isQuasicoherentPieces_of_isQuasicoherent _)).toBase) := by
    haveI := hi
    infer_instance
  refine isProjective_of_isClosedImmersion ((Scheme.Modules.pushforward ι).obj E)
    (i ≫ e.hom ≫ Limits.pullback.snd ι
    (Stacks.SymGraded.schemeProjectiveBundle ((Scheme.Modules.pushforward ι).obj E)
      (Stacks.SymGraded.isQuasicoherentPieces_of_isQuasicoherent _)).toBase) ?_
  rw [Category.assoc, Category.assoc, ← Limits.pullback.condition, ← Category.assoc e.hom,
    he, ← Category.assoc, hcomp]

/-- The composite of projective morphisms `f : X' ⟶ X` and `π : X ⟶ U` is projective as soon as
`X` is quasi-compact and quasi-separated, with no hypothesis on `U`: `π` is projective onto its
scheme-theoretic image `Z`, which is quasi-compact and quasi-separated, being the image of `X`
under a surjective quasi-compact morphism, and `Z ⟶ U` is a closed immersion. -/
private theorem isProjective_comp_of_qcqs_source {X X' U : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (π : X ⟶ U) (f : X' ⟶ X) (hπ : IsProjective π) (hf : IsProjective f) :
    IsProjective (f ≫ π) := by
  haveI : IsProper π := hπ.isProper
  haveI : QuasiCompact π := hπ.quasiCompact
  have hsurj : Function.Surjective π.toImage := (inferInstance : Surjective π.toImage).surj
  haveI : CompactSpace π.image := by
    exact (isCompact_univ_iff.mp (by simpa [Set.range_eq_univ.mpr hsurj] using
      (isCompact_univ (X := X)).image π.toImage.continuous))
  haveI : QuasiSeparatedSpace π.image := by
    rw [quasiSeparatedSpace_iff]
    intro V W hV hVc hW hWc
    have h1 := QuasiCompact.isCompact_preimage (f := π.toImage) V hV hVc
    have h2 := QuasiCompact.isCompact_preimage (f := π.toImage) W hW hWc
    have h3 := QuasiSeparatedSpace.inter_isCompact _ _ (hV.preimage π.toImage.continuous) h1
      (hW.preimage π.toImage.continuous) h2
    have := h3.image π.toImage.continuous
    rwa [← Set.preimage_inter, Set.image_preimage_eq _ hsurj] at this
  have hπ' : IsProjective π.toImage := by
    have hp := IsProjective.pullback_fst π.imageι hπ
    let l : X ⟶ Limits.pullback π.imageι π := Limits.pullback.lift π.toImage (𝟙 X) (by simp)
    have hls : l ≫ Limits.pullback.snd π.imageι π = 𝟙 X := by simp [l]
    haveI : IsClosedImmersion l := by
      haveI : IsClosedImmersion (l ≫ Limits.pullback.snd π.imageι π) := by
        rw [hls]; infer_instance
      exact IsClosedImmersion.of_comp l (Limits.pullback.snd π.imageι π)
    have := Stacks.QuasiProjectiveCompactification.isProjective_comp_of_isClosedImmersion l _
      inferInstance hp
    simpa [l] using this
  have := isProjective_comp_closedImmersion_right _ π.imageι (IsProjective.comp hf hπ')
  simpa using this

/-- The composite of two birational maps is birational. -/
private theorem isBirational_comp {X Y Z : Scheme.{u}} [IsIntegral X] [Nonempty Y]
    {ϕ : X.RationalMap Y} [ϕ.IsDominant] {φ : Y.RationalMap Z}
    (h₁ : MMP.Mori.RationalMap.IsBirational ϕ) (h₂ : MMP.Mori.RationalMap.IsBirational φ) :
    MMP.Mori.RationalMap.IsBirational (ϕ.comp φ) := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  exact ⟨e₁.trans e₂, e₁.toRationalMap_trans e₂⟩

/-- The statement of `IsLogCanonicalModel.comp_of_rLinearlyEquivalentOver` with the projectivity of
the composite `f ≫ π` as an explicit hypothesis. -/
private theorem comp_aux {k : Type u} [Field k]
    {X X' Y U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] [Nonempty X]
    {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ} {K : Divisor X} {Θ : RDivisor X} {φ : X.RationalMap Y}
    (hφ : IsLogCanonicalModel sX sY π πY n K Θ φ)
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {f : X' ⟶ X} [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    (hfp : IsGrothendieckProjective f) (hfb : IsBirationalMorphism f)
    (hfπ : IsGrothendieckProjective (f ≫ π))
    {fD : RDivisor X'} (hfD : IsRCartierPullback f (Divisor.toRDivisor K + Θ) fD)
    {E : RDivisor X'} (hE : 0 ≤ E) (hEexc : ∀ P ∈ E.support, IsExceptionalPrimeDivisor sX f P)
    {n' : ℕ} {K' : Divisor X'} {Θ' : RDivisor X'}
    (hΘ' : IsLogCanonical (f ≫ sX) n' K' Θ')
    (hlin : RDivisor.RLinearlyEquivalentOver (f ≫ π) (Divisor.toRDivisor K' + Θ') (fD + E)) :
    IsLogCanonicalModel (f ≫ sX) sY (f ≫ π) πY n' K' Θ' (f.toRationalMap.comp φ) := by
  classical
  have hlc := hφ.isLogCanonical
  have hX : IsNormalVariety k sX := hlc.1.isNormalVariety
  have hX' : IsNormalVariety k (f ≫ sX) := hΘ'.1.isNormalVariety
  have hYn : IsNormalVariety k sY := ⟨hφ.isQuasiProjectiveVariety_target.toIsVariety, inferInstance⟩
  have hbc := hφ.isBirationalContractionOver
  haveI : IsProper f := IsProjective.isProper hfp
  haveI : IsDominant f := hfb.isDominant
  have hfc : IsBirationalContractionOver (f ≫ π) π f.toRationalMap :=
    isBirationalContractionOver_toRationalMap hX'.1 hX rfl hfb hfπ hbc.isGrothendieckProjective rfl
  have hover : Flips.RationalMap.IsOver (f ≫ π) πY (f.toRationalMap.comp φ) :=
    hbc.isOver.toRationalMap_comp f
  have hcomp : IsBirationalContractionOver (f ≫ π) πY (f.toRationalMap.comp φ) := by
    refine ⟨hfc.isGrothendieckProjective, hbc.isGrothendieckProjective_target, ?_, hover,
      isMorphismInCodimOne_of_isOver_of_isGrothendieckProjective hX'
        hbc.isGrothendieckProjective_target hover, ?_⟩
    · exact isBirational_comp hfc.isBirational hbc.isBirational
    · intro F hF
      obtain ⟨P, hP⟩ : ∃ P, Mori.RationalMap.transformPrimeDivisor φ P = some F := by
        by_contra hne
        exact hbc.not_isInverseExceptional F fun P hP => hne ⟨P, hP⟩
      obtain ⟨P', hP'⟩ : ∃ P', Mori.RationalMap.transformPrimeDivisor f.toRationalMap P' = some P := by
        by_contra hne
        exact hfc.not_isInverseExceptional P fun P' hP' => hne ⟨P', hP'⟩
      have key := IsBirationalContractionOver.transformDivisor_comp hX' hX hYn hfc hbc
        (R := ℤ) (Finsupp.single P' 1)
      rw [Mori.RationalMap.transformDivisor_single_of_eq_some hP',
        Mori.RationalMap.transformDivisor_single_of_eq_some hP] at key
      cases hq : Mori.RationalMap.transformPrimeDivisor (f.toRationalMap.comp φ) P' with
      | none =>
        rw [Mori.RationalMap.transformDivisor_single_of_eq_none hq] at key
        exact one_ne_zero (Finsupp.single_eq_zero.1 key.symm)
      | some G =>
        rw [Mori.RationalMap.transformDivisor_single_of_eq_some hq] at key
        have : G = F := (Finsupp.single_left_inj (one_ne_zero : (1 : ℤ) ≠ 0)).1 key
        exact hF P' (hq.trans (by rw [this]))
  haveI : QuasiCompact sY := hφ.isQuasiProjectiveVariety_target.toIsVariety.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  obtain ⟨H, hH⟩ := hφ.exists_isAmpleModel
  have hKΘc : IsCartierCombination (Divisor.toRDivisor K' + Θ') := hΘ'.2.2.1
  have hfDc : IsCartierCombination fD := by
    obtain ⟨m, r, L, L', hLc, -, hpb, rfl⟩ := hfD
    exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hLc j), rfl⟩
  have hsumc : IsCartierCombination (fD + E) := isCartierCombination_of_rLE (rLE_symm hlin) hKΘc
  have hEc : IsCartierCombination E := by
    have := isCartierCombination_sub hsumc hfDc
    rwa [add_sub_cancel_left] at this
  have hAM := IsAmpleModel.pullback_add_exceptional hH hX hX' hfp hfb hfD hE hEc hEexc
  have hAM' : IsAmpleModel (f ≫ sX) sY (f ≫ π) πY (f.toRationalMap.comp φ)
      (Divisor.toRDivisor K' + Θ') H := by
    refine ⟨hKΘc, hAM.isNormalVariety, hAM.isGrothendieckProjective, hAM.isOver,
      hAM.isOver_spec, hAM.isRelativelyAmple, ?_⟩
    intro W p q hW hp hb hex
    obtain ⟨hcontr, hrest⟩ := hAM.forall_resolution W p q hW hp hb hex
    refine ⟨hcontr, ?_⟩
    intro _ _ _ pD' qH hpD' hqH
    have hWi : IsIntegral W := hW.1.toIsIntegral
    haveI : IsDominant p := hb.isDominant
    obtain ⟨pD, hpD, -⟩ := existsUnique_isRCartierPullback p hAM.isCartierCombination
    obtain ⟨EW, hEW0, hEWlin, hEWmin⟩ := hrest pD qH hpD hqH
    have hpp : RDivisor.RLinearlyEquivalentOver (p ≫ f ≫ π) pD' pD :=
      RDivisor.RLinearlyEquivalentOver.pullback hlin hpD' hpD
    refine ⟨EW, hEW0, rLE_trans hpp hEWlin, fun C hC => hEWmin C ⟨hC.1, ?_⟩⟩
    exact rLE_trans hC.2 hpp
  exact ⟨hΘ', hφ.isQuasiProjectiveVariety_target, hcomp, H, hAM'⟩

/-- **A log canonical model pulled back to a resolution.** Let `φ : X ⤏ Y` be a log canonical
model of `K_X + Θ` over `U`, `f : X' ⟶ X` a projective birational morphism, `fD = f^*(K_X + Θ)`,
`E ≥ 0` an `ℝ`-divisor on `X'` all of whose components are exceptional over `X`, and `Θ'` an
`ℝ`-divisor on `X'` such that `(X', Θ')` is log canonical with canonical divisor `K'` and
`K' + Θ' ∼_{ℝ,U} f^*(K_X + Θ) + E` along `π ∘ f`. Then `φ ∘ f` is a log canonical model of
`K' + Θ'` over `U`. -/
@[mmp "lem_bsl_bad_terminal_lc_model"]
public theorem IsLogCanonicalModel.comp_of_rLinearlyEquivalentOver {k : Type u} [Field k]
    {X X' Y U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] [Nonempty X]
    {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ} {K : Divisor X} {Θ : RDivisor X} {φ : X.RationalMap Y}
    (hφ : IsLogCanonicalModel sX sY π πY n K Θ φ)
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {f : X' ⟶ X} [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    (hfp : IsGrothendieckProjective f) (hfb : IsBirationalMorphism f)
    {fD : RDivisor X'} (hfD : IsRCartierPullback f (Divisor.toRDivisor K + Θ) fD)
    {E : RDivisor X'} (hE : 0 ≤ E) (hEexc : ∀ P ∈ E.support, IsExceptionalPrimeDivisor sX f P)
    {n' : ℕ} {K' : Divisor X'} {Θ' : RDivisor X'}
    (hΘ' : IsLogCanonical (f ≫ sX) n' K' Θ')
    (hlin : RDivisor.RLinearlyEquivalentOver (f ≫ π) (Divisor.toRDivisor K' + Θ') (fD + E)) :
    IsLogCanonicalModel (f ≫ sX) sY (f ≫ π) πY n' K' Θ' (f.toRationalMap.comp φ) := by
  refine comp_aux hφ hfp hfb ?_ hfD hE hEexc hΘ' hlin
  haveI : QuasiSeparatedSpace X := by
    haveI := hφ.isLogCanonical.1.isNormalVariety.1.toIsSeparated
    haveI : QuasiSeparated sX := inferInstance
    exact quasiSeparatedSpace_of_quasiSeparated sX
  exact isProjective_comp_of_qcqs_source π f hφ.isBirationalContractionOver.isGrothendieckProjective
    hfp

end MMP.BCHM.RationalMap

end
