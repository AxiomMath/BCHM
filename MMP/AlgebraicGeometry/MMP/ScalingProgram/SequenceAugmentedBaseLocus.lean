module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepSequence
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepSequenceTransform
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedBaseLocus
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepAugmentedBaseLocus
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepAmpleDecomposition
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver

/-!
# The augmented base locus along a sequence of steps of the minimal model program

Let `S : MMPSequence sX sU π d K Δ` be a finite sequence of steps of the minimal model program for
`K + Δ` over `U` starting from `X`, and let `A` be an `ℝ`-divisor on `X` which is big over `U` and
such that the augmented base locus `𝐁₊(A/U)` contains no non-klt centre of `(X, Δ)`. Then for every
`i ≤ S.N` the augmented base locus of the transform `S.transform A i` on `modelSeq X S.Y i`
contains no non-klt centre of `(modelSeq X S.Y i, divisorSeq Δ S.ΔY i)`.

## Main results

* `MMPSequence.not_subset_augmentedBaseLocusOver`: for `i ≤ S.N`, no non-klt centre of
  `(modelSeq X S.Y i, divisorSeq Δ S.ΔY i)` is contained in the augmented base locus of
  `S.transform A i` over `U`.

## Implementation notes

The models are indexed from `0`, as in `MMPSequence`, and the statement is made for every model
with index `i ≤ S.N`, not only for the last one. The structure morphism of the `i`-th model over
`U` is `modelMap π S.πY i` and its boundary is `divisorSeq Δ S.ΔY i`. The base field is `ℂ` and
the schemes live in `Scheme.{0}`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Fourfold

/-- If `φ : X ⤏ Y` is a birational map over `U` and `X ⟶ U` is dominant, then so is `Y ⟶ U`. -/
private theorem isDominant_of_isOver_isBirational_aux {X Y U : Scheme.{0}}
    {φ : X.RationalMap Y} (hφ : MMP.Mori.RationalMap.IsBirational φ) {π : X ⟶ U} {πY : Y ⟶ U}
    [IsDominant π] (h : MMP.Flips.RationalMap.IsOver π πY φ) : IsDominant πY := by
  obtain ⟨e, rfl⟩ := hφ
  unfold MMP.Flips.RationalMap.IsOver at h
  rw [← Scheme.RationalMap.compHom_toRationalMap] at h
  have h2 : (e.toPartialMap.compHom πY).toRationalMap = π.toPartialMap.toRationalMap := h
  rw [Scheme.PartialMap.toRationalMap_eq_iff] at h2
  obtain ⟨W, hW, hWl, hWr, heq⟩ := h2
  refine ⟨?_⟩
  have e1 : (π.toPartialMap.restrict W hW hWr).hom = W.ι ≫ π := by
    simp [Scheme.PartialMap.restrict, Scheme.Hom.toPartialMap]
    erw [← Category.assoc, Scheme.homOfLE_ι]
  have e2 : ((e.toPartialMap.compHom πY).restrict W hW hWl).hom =
      (X.homOfLE hWl ≫ e.toPartialMap.hom) ≫ πY := by
    simp [Scheme.PartialMap.restrict, Scheme.PartialMap.compHom]
    rfl
  rw [e1, e2] at heq
  have hπ : DenseRange π := IsDominant.denseRange (f := π)
  have himg : Dense (π '' (W : Set X)) := hπ.dense_image π.continuous hW
  have hr : π '' (W : Set X) ⊆ Set.range (W.ι ≫ π) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hs : Set.range ((X.homOfLE hWl ≫ e.toPartialMap.hom) ≫ πY) ⊆ Set.range πY := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(X.homOfLE hWl ≫ e.toPartialMap.hom) x, rfl⟩
  rw [heq] at hs
  exact (himg.mono hr).mono hs

/-- If `A` is big over `U`, then so is its transform `S.transform A i` for every `i ≤ S.N`. -/
private theorem isBigOver_transform_aux' {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (S : MMPSequence sX sU π d K Δ) {A : RDivisor X} (hA : A.IsBigOver π) :
    ∀ i, i ≤ S.N → RDivisor.IsBigOver (modelMap π S.πY i) (S.transform A i) := by
  intro i
  induction i with
  | zero => intro _; exact hA
  | succ i ih =>
    intro hi
    have hi' : i < S.N := hi
    have hbig := ih hi'.le
    have h := S.isMMPStep i hi'
    obtain ⟨H, hH, D, hD0, -, hlin⟩ :=
      h.exists_isRelativelyAmple_rLinearlyEquivalentOver_add_transformDivisor hbig
        (ι := Empty) (T := fun e => e.elim) (fun e => e.elim)
    have hbc := h.isBirationalContractionOver
    haveI : IsDominant (modelMap π S.πY i) := hbig.2.1
    haveI hdom : IsDominant (S.fY i ≫ S.πZ i) :=
      isDominant_of_isOver_isBirational_aux hbc.isBirational hbc.isOver
    have hcomp := S.fY_comp_eq i hi'
    rw [hcomp] at hdom hlin hH
    have hproj : MMP.IsGrothendieckProjective (S.πY i) := by
      have := hbc.isGrothendieckProjective_target
      rwa [hcomp] at this
    have hnn : 0 ≤ RationalMap.transformDivisor (S.φ i) D :=
      RationalMap.transformDivisor_nonneg (S.φ i) hD0
    exact RDivisor.isBigOver_of_rLinearlyEquivalentOver_add S.isNormalVariety_base.1
      (S.πY i) hproj hH hnn hlin

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
  {sU : U ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [LocallyOfFiniteType sX] {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ : RDivisor X}

/-- Let `S` be a finite sequence of steps of the minimal model program for `K + Δ` over `U` and
`A` an `ℝ`-divisor on `X`, big over `U`, such that `𝐁₊(A/U)` contains no non-klt centre of
`(X, Δ)`. Then for every `i ≤ S.N`, no non-klt centre `W` of
`(modelSeq X S.Y i, divisorSeq Δ S.ΔY i)` is contained in the augmented base locus of
`S.transform A i` over `U`. -/
@[mmp "lem_bcv_centre_ii_c"]
public theorem MMPSequence.not_subset_augmentedBaseLocusOver
    (S : MMPSequence sX sU π d K Δ) {A : RDivisor X} (hA : RDivisor.IsBigOver π A)
    (hAcentre : ∀ T : Set X, IsNonKltCentre sX Δ T →
      ¬ T ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X))
    {i : ℕ} (hi : i ≤ S.N) {W : Set (modelSeq X S.Y i)}
    (hW : IsNonKltCentre (modelStr sX S.sY i) (divisorSeq Δ S.ΔY i) W) :
    ¬ W ⊆ (RDivisor.augmentedBaseLocusOver (modelMap π S.πY i) (S.transform A i) :
      Set (modelSeq X S.Y i)) := by
  induction i with
  | zero => exact hAcentre W hW
  | succ i ih =>
    have hi' : i < S.N := hi
    haveI : LocallyOfFiniteType (S.sY i) := S.locallyOfFiniteType (i + 1)
    have hbig := isBigOver_transform_aux' S hA i hi'.le
    have hW' : IsNonKltCentre (S.sY i)
        (RationalMap.transformDivisor (S.φ i) (divisorSeq Δ S.ΔY i)) W := by
      rw [← S.ΔY_eq i hi']
      exact hW
    have key := (S.isMMPStep i hi').not_subset_augmentedBaseLocusOver hbig
      (fun T hT => ih hi'.le hT) hW'
    rw [S.fY_comp_eq i hi'] at key
    exact key

end MMP.BCHM
