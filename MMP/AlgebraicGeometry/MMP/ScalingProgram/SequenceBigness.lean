module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepSequence
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepSequenceTransform
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepAmpleDecomposition
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver

/-!
# Bigness of transforms along a sequence of steps of the minimal model program

Let `S : MMPSequence sX sU π d K Δ` be a finite sequence of steps of the minimal model program for
`K + Δ` over `U`, starting from `π : X ⟶ U`, and let `A` be an `ℝ`-divisor on `X` that is big over
`U`. Then the last transform `S.transform A S.N` is big over `U` along `modelMap π S.πY S.N`.
Bigness over `U` passes across each step `S.φ i`: the pushforward of a big divisor is
`ℝ`-linearly equivalent over `U` to a relatively ample divisor plus an effective one, and such a
sum is big.

## Main results

* `MMPSequence.isBigOver_transform`: the last transform of a divisor big over `U` is big over `U`.

## Implementation notes

The models are indexed from `0`, as in `MMPSequence`: the source's `X_{N+1}` and `A_{N+1}` are
`modelSeq X S.Y S.N` and `S.transform A S.N`, and the source's `π_{N+1}` is `modelMap π S.πY S.N`.
The base field is `ℂ`, as in the source.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Fourfold

/-- If `φ : X ⤏ Y` is a birational map over `U` and `X ⟶ U` is dominant, then so is `Y ⟶ U`. -/
private theorem isDominant_of_isOver_isBirational {X Y U : Scheme.{0}}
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

private theorem isBigOver_transform_aux {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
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
      isDominant_of_isOver_isBirational hbc.isBirational hbc.isOver
    have hcomp := S.fY_comp_eq i hi'
    rw [hcomp] at hdom hlin hH
    have hproj : MMP.IsGrothendieckProjective (S.πY i) := by
      have := hbc.isGrothendieckProjective_target
      rwa [hcomp] at this
    have hnn : 0 ≤ RationalMap.transformDivisor (S.φ i) D :=
      RationalMap.transformDivisor_nonneg (S.φ i) hD0
    exact RDivisor.isBigOver_of_rLinearlyEquivalentOver_add S.isNormalVariety_base.1
      (S.πY i) hproj hH hnn hlin

/-- Let `S` be a finite sequence of steps of the minimal model program for `K + Δ` over `U`
starting from `π : X ⟶ U`, and let `A` be an `ℝ`-divisor on `X` big over `U`. Then the last
transform `S.transform A S.N` is big over `U` along `modelMap π S.πY S.N`. -/
@[mmp "lem_bcv_centre_ii_b"]
public theorem MMPSequence.isBigOver_transform {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (S : MMPSequence sX sU π d K Δ) {A : RDivisor X} (hA : A.IsBigOver π) :
    RDivisor.IsBigOver (modelMap π S.πY S.N) (S.transform A S.N) :=
  isBigOver_transform_aux S hA S.N le_rfl

end MMP.BCHM
