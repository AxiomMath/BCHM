module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.Fan.Defs
public import MMP.Analysis.Convex.Fan.LinearitySubdivision
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Singularities.Snc.MonomialIdealSheaf
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.NormalizedBlowupBaseSnc
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.VarietyAndNormal
public import MMP.AlgebraicGeometry.IdealSheafComapNeBot
public import MMP.AlgebraicGeometry.Singularities.Snc.BoundaryPreimageDivisor
public import MMP.AlgebraicGeometry.Resolution.Blowup.VarietyNonzeroIdeal
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.IsoOffCentre
public import MMP.AlgebraicGeometry.IdealSheafCosupportNonempty
import all MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.VerticalChartsAfterModification
import all MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.LiftChartMaps
import all MMP.AlgebraicGeometry.Toroidal.RemoveHorizontalDivisors
public import MMP.AlgebraicGeometry.Curves.NormalizationSmooth
public import MMP.AlgebraicGeometry.Resolution.Blowup.CoherentIdealBlowup
public import MMP.AlgebraicGeometry.Resolution.CurveOnSurface.WeakSequenceLengthBound
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.Analysis.Convex.RationalCone.ToricMonoidPullback

/-!
# Dominance of the induced morphism of normalized blow-ups

Let `k` be an algebraically closed field, let `B` be a smooth variety over `k` with structure
morphism `sB : B → Spec k` and a reduced snc divisor `D_B = ∑_{i ∈ I} D_i`, and let `f : X → B` be
a dominant morphism from a variety `X` over `k`. Let `A ⊆ ℕ^I` be finite and nonempty, and let
`𝓘_A = ∑_{a ∈ A} ∏_i 𝓘_{D_i}^{a_i}` be the monomial ideal of `A`, where `𝓘_{D_i}` is the ideal
sheaf of `D_i`. Assume that the linearity subdivision `Σ_A` of the orthant `ℝ^I_{≥0}` for the
linear functions `∑_i a_i e_i^*`, `a ∈ A`, is smooth, where `(e_i^*)` is the basis dual to the
standard basis `(e_i)` of `ℤ^I`. Let `π_B : B_A → B` and `π_X : X_A → X` be the normalized blow-ups
of `𝓘_A` and of `f⁻¹𝓘_A · 𝒪_X`, let `f_A : X_A → B_A` be a morphism with `π_B ∘ f_A = f ∘ π_X`,
and put `D_{B_A} = π_B⁻¹(D_B)_red`. Then `X_A` and `B_A` are normal varieties, `B_A` is a smooth
variety with reduced snc divisor `D_{B_A}`, `f_A` is dominant, and the reduced divisor
`f_A⁻¹(D_{B_A})_red` has support `f_A⁻¹(D_{B_A})`.

## Main results

* `IsSNCPair.isDominant_and_supp_preimageDivisor_normalizedBlowUp`: `X_A` and `B_A` are normal
  varieties, `(B_A, D_{B_A})` is an snc pair, `f_A` is dominant, and `f_A⁻¹(D_{B_A})_red` has
  support `f_A⁻¹(D_{B_A})`.

## Implementation notes

* The components `D_i` are indexed by `I = D_B.support`, and `𝓘_A` is the `monomialIdealSheaf` of
  `A` for the inclusion `Subtype.val` of `I`; its inverse image `f⁻¹𝓘_A · 𝒪_X` is
  `AlgebraicGeometry.Scheme.IdealSheafData.comap`. The normalized blow-ups `normalizedBlowUp` are
  formed under the assumption that every quasi-compact open subset of the blow-up of `B` along
  `𝓘_A`, and of the blow-up of `X` along `f⁻¹𝓘_A · 𝒪_X`, has finitely many irreducible components.
* `Σ_A` is smooth when every cone of `linearitySubdivision` of the orthant `ℝ^I_{≥0}` for the
  linear functions `∑_i a_i e_i^*`, `a ∈ A`, is `PointedCone.IsSmooth`.
* The divisors `π_B⁻¹(D_B)_red` and `f_A⁻¹(D_{B_A})_red` are `Mori.preimageDivisor` of the supports
  of `D_B` and `D_{B_A}`. That `B_A` is a smooth variety with reduced snc divisor `D_{B_A}` is
  `IsSNCPair` for the structure morphism `π_B ≫ sB`, and `X_A` lies over `k` through
  `π_X ≫ f ≫ sB`.
* `X` is an arbitrary variety over `k`; `X_A` is normal, being the normalization of the blow-up of
  `X` along `f⁻¹𝓘_A · 𝒪_X`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

/-- The blow-up of a variety along a nonzero ideal sheaf is dominant. -/
private theorem isDominant_blowUpToBase_of_isVariety {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (hX : AlgebraicGeometry.IsVariety k f) (I : X.IdealSheafData)
    (hI : I ≠ ⊥) : IsDominant (blowUpToBase I) := by
  obtain ⟨-, -, hne, hiso⟩ := isVariety_blowUp_and_isGrothendieckProjective_blowUpToBase f hX I hI
  haveI := hiso
  haveI : IsIntegral X := hX.toIsIntegral
  have hU : ((I.support : Set X)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    intro h
    apply hne
    exact SetLike.coe_injective (by simpa using h)
  exact ⟨denseRange_of_isIso_restrict_aux _ I.support.compl
    ((I.support.isClosed.isOpen_compl).dense hU)⟩

open Classical in
/-- Let `(B, D_B)` be an snc pair over an algebraically closed field `k`, `f : X ⟶ B` a dominant
morphism from a variety, `A ⊆ ℕ^{D_B.support}` finite and nonempty with smooth linearity
subdivision `Σ_A` of the orthant `ℝ^{D_B.support}_{≥0}`, `𝓘_A` the monomial ideal sheaf of `A`,
`π_B : B_A ⟶ B` and `π_X : X_A ⟶ X` the normalized blow-ups of `𝓘_A` and of `f⁻¹𝓘_A · 𝒪_X`, and
`f_A : X_A ⟶ B_A` with `f_A ≫ π_B = π_X ≫ f`. Put `D_{B_A} = π_B⁻¹(D_B)_red`. Then `X_A` is a
normal variety, `(B_A, D_{B_A})` is an snc pair with `B_A` normal, `f_A` is dominant, and the
support of `f_A⁻¹(D_{B_A})_red` is `f_A⁻¹(Supp D_{B_A})`. -/
@[mmp "lem_tsr_ak_upstairs_chart_dominant"]
public theorem IsSNCPair.isDominant_and_supp_preimageDivisor_normalizedBlowUp
    {k : Type u} [Field k] [IsAlgClosed k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} (hB : IsSNCPair sB DB)
    {f : X ⟶ B} [IsDominant f] (hX : AlgebraicGeometry.IsVariety k (f ≫ sB))
    (A : Finset (DB.support → ℕ)) (hA : A.Nonempty)
    (hsmooth : ∀ τ ∈ linearitySubdivision ℝ
        (LinearMap.id : Module.Dual ℤ (DB.support → ℤ) →ₗ[ℤ] Module.Dual ℤ (DB.support → ℤ))
        (_root_.PointedCone.hull ℝ (Set.range fun l : DB.support =>
          (1 : ℝ) ⊗ₜ[ℤ] (Pi.single l 1 : DB.support → ℤ)))
        (A.image fun a => ∑ l, (a l : ℤ) • (LinearMap.proj l : (DB.support → ℤ) →ₗ[ℤ] ℤ))
        (hA.image _), PointedCone.IsSmooth τ)
    (hI : ∀ U : (blowUp
        (monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A)).Opens,
      IsCompact (U : Set (blowUp
        (monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A))) →
      (irreducibleComponents U).Finite)
    (hIX : ∀ U : (blowUp
        ((monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f)).Opens,
      IsCompact (U : Set (blowUp
        ((monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f))) →
      (irreducibleComponents U).Finite)
    (fA : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp
        ((monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f)) hIX ⟶
      Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp
        (monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A)) hI)
    (hfA : fA ≫ normalizedBlowUp _ hI = normalizedBlowUp _ hIX ≫ f) :
    AlgebraicGeometry.IsVariety k (normalizedBlowUp _ hIX ≫ f ≫ sB) ∧
      IsNormal (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp
        ((monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f)) hIX) ∧
      IsSNCPair (normalizedBlowUp _ hI ≫ sB) (preimageDivisor (normalizedBlowUp _ hI) DB.supp) ∧
      IsNormal (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp
        (monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A)) hI) ∧
      IsDominant fA ∧
      ((preimageDivisor fA (preimageDivisor (normalizedBlowUp _ hI) DB.supp).supp).supp :
          Set (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp
            ((monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f))
            hIX)) =
        fA.base ⁻¹' ((preimageDivisor (normalizedBlowUp _ hI) DB.supp).supp : Set _) := by
  classical
  haveI := hB.isVariety
  haveI : LocallyOfFiniteType sB := hB.isVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  haveI : IsIntegral B := hB.isVariety.toIsIntegral
  haveI hsmB : Smooth sB := (isSmoothScheme_iff sB).mp hB.isSmoothScheme
  haveI : IsNormal B := isNormal_of_smooth_over_field sB
  haveI := hX
  haveI : IsIntegral X := hX.toIsIntegral
  have hI0 := monomialIdealSheaf_ne_bot_aux
    (Subtype.val : DB.support → Mori.PrimeDivisor B) A hA
  have hI0X := MMP.Scheme.IdealSheafData.comap_ne_bot f _ hI0
  obtain ⟨hXAvar, hXAnormal⟩ := isVariety_normalizedBlowUp_and_isNormal (f ≫ sB) _ hI0X hIX
  obtain ⟨hBAvar, hBAnormal⟩ := isVariety_normalizedBlowUp_and_isNormal sB _ hI0 hI
  have hBA := hB.isSNCPair_normalizedBlowUp_preimageDivisor A hA hsmooth hI
  haveI := hXAnormal
  haveI := hBAnormal
  haveI : IsIntegral (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hIX) :=
    hXAvar.toIsIntegral
  haveI : IsIntegral (Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI) :=
    hBAvar.toIsIntegral
  obtain ⟨hbl, -, -, -⟩ :=
    isVariety_blowUp_and_isGrothendieckProjective_blowUpToBase (f ≫ sB) hX _ hI0X
  haveI : LocallyOfFiniteType (blowUpToBase
      ((monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f) ≫
        f ≫ sB) := hbl.toLocallyOfFiniteType
  haveI : IsDominant (blowUpToBase
      ((monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f)) :=
    isDominant_blowUpToBase_of_isVariety (f ≫ sB) hX _ hI0X
  haveI : IsDominant (Stacks.AlgebraicGeometry.Normalization.normalization (blowUp
      ((monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f)) hIX) :=
    isDominant_normalizationOverField k (blowUpToBase
      ((monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).comap f) ≫ f ≫ sB)
  haveI : IsDominant (normalizedBlowUp _ hIX) := by
    unfold normalizedBlowUp
    infer_instance
  haveI := isDominant_normalizedBlowUp_aux _ hI0 hI
  haveI : IsIso (normalizedBlowUp _ hI ∣_
      (monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).support.compl) :=
    isIso_normalizedBlowUp_restrict_compl_support _ hI
  have hUne := (Scheme.IdealSheafData.compl_support_nonempty_and_comap_eq_top _ hI0).1
  haveI hdomA : IsDominant fA := by
    refine isDominant_of_comp (normalizedBlowUp _ hI) IsDominant.denseRange
      (monomialIdealSheaf (Subtype.val : DB.support → Mori.PrimeDivisor B) A).support.compl
      hUne fA ?_
    rw [hfA]
    exact IsDominant.denseRange
  have hfA' : fA ≫ normalizedBlowUp _ hI ≫ sB = normalizedBlowUp _ hIX ≫ f ≫ sB := by
    rw [← Category.assoc, hfA, Category.assoc]
  have hXA' : AlgebraicGeometry.IsVariety k (fA ≫ normalizedBlowUp _ hI ≫ sB) := by
    rw [hfA']; exact hXAvar
  exact ⟨hXAvar, hXAnormal, hBA, hBAnormal, hdomA, supp_preimageDivisor_eq_preimage hBA hXA'⟩

end MMP
