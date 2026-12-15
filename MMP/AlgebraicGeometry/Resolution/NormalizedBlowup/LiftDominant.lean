module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.IdealSheafCosupportNonempty
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.VarietyAndNormal
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.IsoOffCentre
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.LiftUnique
public import MMP.AlgebraicGeometry.IdealSheafComapNeBot
public import MMP.AlgebraicGeometry.Resolution.Blowup.VarietyBasic
public import MMP.AlgebraicGeometry.Resolution.Blowup.UniversalPropertyCanonicalLift
public import MMP.AlgebraicGeometry.Normalization.LocallyOfFiniteTypeField
public import MMP.AlgebraicGeometry.Curves.NormalizationSmooth
public import MMP.AlgebraicGeometry.Normalization.Completion
public import MMP.AlgebraicGeometry.Resolution.Blowup.CoherentIdealBlowup
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.Analysis.Convex.RationalCone.Defs

/-!
# Lifting a dominant morphism to normalized blow-ups

Let `g : Y ⟶ Z` be a dominant morphism of normal varieties over a field `k` and `I ⊆ 𝒪_Z` a
non-zero ideal sheaf, with inverse image ideal `J = g⁻¹I · 𝒪_Y`. Write `π_I : Z_I ⟶ Z` and
`π_J : Y_J ⟶ Y` for the normalized blow-ups. Then `g` lifts uniquely to a morphism
`g_I : Y_J ⟶ Z_I` with `π_I ∘ g_I = g ∘ π_J`.

## Main results

* `existsUnique_lift_normalizedBlowUp_comap`: the unique lift `g_I : Y_J ⟶ Z_I` of `g` to the
  normalized blow-ups.

## Implementation notes

Ideal sheaves are `AlgebraicGeometry.Scheme.IdealSheafData`, "non-zero" is `I ≠ ⊥`, and the
inverse image ideal `g⁻¹I · 𝒪_Y` is `I.comap g`. The normalized blow-ups `normalizedBlowUp` are
formed under the hypothesis that every quasi-compact open of the blow-up has finitely many
irreducible components. The morphism `g` is not required to be a morphism over `k`.

## References

* [Stacks Project, Tag 0806](https://stacks.math.columbia.edu/tag/0806)
* [Stacks Project, Tag 035E](https://stacks.math.columbia.edu/tag/035E)
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- If `μ` is an isomorphism over a dense open `U`, then `μ` is dominant. -/
private theorem denseRange_of_isIso_restrict_aux {B Z : Scheme.{u}} (μ : B ⟶ Z) (U : Z.Opens)
    [IsIso (μ ∣_ U)] (hU : Dense (U : Set Z)) : DenseRange μ := by
  refine hU.mono ?_
  intro u hu
  let q : U.toScheme := ⟨u, hu⟩
  let p := inv (μ ∣_ U) q
  refine ⟨(μ ⁻¹ᵁ U).ι p, ?_⟩
  have h1 : (μ ∣_ U) p = q := by
    show (inv (μ ∣_ U) ≫ μ ∣_ U) q = q
    simp
  calc μ ((μ ⁻¹ᵁ U).ι p) = U.ι ((μ ∣_ U) p) := by
        rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply]
    _ = u := by rw [h1]; rfl

/-- If `μ` is an isomorphism over `U`, then `μ` is injective on `μ ⁻¹ U`. -/
private theorem eq_of_apply_mem_aux {B Z : Scheme.{u}} (μ : B ⟶ Z) (U : Z.Opens)
    [IsIso (μ ∣_ U)] {x y : B} (hx : μ x ∈ U) (hy : μ y ∈ U) (h : μ x = μ y) : x = y := by
  have hx' : x ∈ μ ⁻¹ᵁ U := hx
  have hy' : y ∈ μ ⁻¹ᵁ U := hy
  let p : (μ ⁻¹ᵁ U).toScheme := ⟨x, hx'⟩
  let q : (μ ⁻¹ᵁ U).toScheme := ⟨y, hy'⟩
  have e : ∀ r : (μ ⁻¹ᵁ U).toScheme, U.ι ((μ ∣_ U) r) = μ ((μ ⁻¹ᵁ U).ι r) := fun r => by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  have h1 : (μ ∣_ U) p = (μ ∣_ U) q := by
    apply U.ι.isOpenEmbedding.injective
    rw [e, e]
    exact h
  have inj : Function.LeftInverse (inv (μ ∣_ U)) (μ ∣_ U) := fun a => by
    show (μ ∣_ U ≫ inv (μ ∣_ U)) a = a
    simp
  have h2 : p = q := inj.injective h1
  exact congrArg (fun r : (μ ⁻¹ᵁ U).toScheme => r.1) h2

/-- The generic point of an irreducible sober space lies in every nonempty open set. -/
private theorem genericPoint_mem_aux {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    [QuasiSober X] {s : Set X} (hs : IsOpen s) (hne : s.Nonempty) : genericPoint X ∈ s := by
  have := (genericPoint_spec X).mem_open_set_iff hs
  have h2 : ((⊤ : Set X) ∩ s).Nonempty := by simpa using hne
  simpa using this.2 h2

/-- Let `g : Y ⟶ Z` be a dominant morphism of normal varieties over `k` and `I ≠ ⊥` an ideal sheaf
on `Z`. Then there is a unique morphism `g_I` from the source of the normalized blow-up
`normalizedBlowUp (I.comap g)` to the source of `normalizedBlowUp I` such that
`g_I ≫ normalizedBlowUp I = normalizedBlowUp (I.comap g) ≫ g`. -/
@[mmp "lem_tsr_ak_normalized_blowup_lift"]
public theorem existsUnique_lift_normalizedBlowUp_comap
    {k : Type u} [Field k] {Y Z : Scheme.{u}}
    (fY : Y ⟶ Spec (.of k)) [IsVariety k fY] [IsNormal Y]
    (fZ : Z ⟶ Spec (.of k)) [IsVariety k fZ] [IsNormal Z]
    (g : Y ⟶ Z) [IsDominant g] (I : Z.IdealSheafData) (hI0 : I ≠ ⊥)
    (hI : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite)
    (hJ : ∀ U : (blowUp (I.comap g)).Opens, IsCompact (U : Set (blowUp (I.comap g))) →
      (irreducibleComponents U).Finite) :
    ∃! gI : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp (I.comap g)) hJ ⟶
        Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hI,
      gI ≫ normalizedBlowUp I hI = normalizedBlowUp (I.comap g) hJ ≫ g := by
  have hJ0 : I.comap g ≠ ⊥ := Scheme.IdealSheafData.comap_ne_bot g I hI0
  obtain ⟨hvJ, hnJ⟩ := isVariety_normalizedBlowUp_and_isNormal fY (I.comap g) hJ0 hJ
  obtain ⟨hbI, -, -, -⟩ := Blowup.isVariety_blowUp_and_isProjective_and_isEffectiveCartierDivisor_and_isIso
    fZ I hI0
  obtain ⟨hbJ, -, hcJ, -⟩ :=
    Blowup.isVariety_blowUp_and_isProjective_and_isEffectiveCartierDivisor_and_isIso
    fY (I.comap g) hJ0
  haveI hIntJ : IsIntegral
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp (I.comap g)) hJ) :=
    hvJ.toIsIntegral
  haveI := hnJ
  haveI hIntBI : IsIntegral (blowUp I) := hbI.toIsIntegral
  haveI hIntBJ : IsIntegral (blowUp (I.comap g)) := hbJ.toIsIntegral
  haveI : IsIntegral Y := IsVariety.toIsIntegral (k := k) (f := fY)
  haveI : IsIntegral Z := IsVariety.toIsIntegral (k := k) (f := fZ)
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian fZ
  have hcart : Stacks.Divisors.IsEffectiveCartierDivisor
      (I.comap (blowUpToBase (I.comap g) ≫ g)) := by
    rw [Scheme.IdealSheafData.comap_comp]; exact hcJ
  obtain ⟨β, hβ, -⟩ := existsUnique_comp_blowUpToBase_eq' I (blowUpToBase (I.comap g) ≫ g) hcart
  have hUne : ((I.support : Set Z)ᶜ).Nonempty :=
    (Scheme.IdealSheafData.compl_support_nonempty_and_comap_eq_top I hI0).1
  have hVne : (((I.comap g).support : Set Y)ᶜ).Nonempty :=
    (Scheme.IdealSheafData.compl_support_nonempty_and_comap_eq_top (I.comap g) hJ0).1
  have hUo : IsOpen ((I.support : Set Z)ᶜ) := I.support.isClosed.isOpen_compl
  have hVo : IsOpen (((I.comap g).support : Set Y)ᶜ) := (I.comap g).support.isClosed.isOpen_compl
  haveI hisoI : IsIso (blowUpToBase I ∣_ I.support.compl) :=
    isIso_blowUpToBase_restrict_compl_support I
  have hμZ : DenseRange (blowUpToBase I) :=
    denseRange_of_isIso_restrict_aux _ I.support.compl (hUo.dense hUne)
  haveI : IsDominant (blowUpToBase I) := ⟨hμZ⟩
  haveI hisoJ : IsIso (normalizedBlowUp (I.comap g) hJ ∣_ (I.comap g).support.compl) :=
    isIso_normalizedBlowUp_restrict_compl_support _ hJ
  haveI : IsDominant (normalizedBlowUp (I.comap g) hJ) :=
    ⟨denseRange_of_isIso_restrict_aux _ (I.comap g).support.compl (hVo.dense hVne)⟩
  have hηY := genericPoint_eq_of_isDominant (normalizedBlowUp (I.comap g) hJ)
  have hηZ := genericPoint_eq_of_isDominant g
  have hηB := genericPoint_eq_of_isDominant (blowUpToBase I)
  have hηU : genericPoint Z ∈ ((I.support : Set Z)ᶜ) := genericPoint_mem_aux hUo hUne
  have hcomm0 : (Stacks.AlgebraicGeometry.Normalization.normalization (blowUp (I.comap g)) hJ ≫ β)
      ≫ blowUpToBase I = normalizedBlowUp (I.comap g) hJ ≫ g := by
    rw [Category.assoc, hβ]
    simp [normalizedBlowUp]
  have hkey : blowUpToBase I
      ((Stacks.AlgebraicGeometry.Normalization.normalization (blowUp (I.comap g)) hJ ≫ β)
        (genericPoint
          (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp (I.comap g)) hJ)))
      = genericPoint Z := by
    rw [← Scheme.Hom.comp_apply, hcomm0, Scheme.Hom.comp_apply, hηY, hηZ]
  have hgen : ∀ η : ↑(genericPoints
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp (I.comap g)) hJ)),
      (Stacks.AlgebraicGeometry.Normalization.normalization (blowUp (I.comap g)) hJ ≫ β) η.1
        ∈ genericPoints (blowUp I) := by
    rintro ⟨η, hη⟩
    rw [genericPoints_eq_singleton] at hη ⊢
    obtain rfl : η = genericPoint _ := hη
    rw [Set.mem_singleton_iff]
    refine eq_of_apply_mem_aux (blowUpToBase I) I.support.compl ?_ ?_ ?_
    · rw [hkey]; exact hηU
    · rw [hηB]; exact hηU
    · rw [hkey, hηB]
  obtain ⟨gI, hgI, -⟩ := Scheme.existsUnique_lift_normalization hI _ hgen
  have hcomm : gI ≫ normalizedBlowUp I hI = normalizedBlowUp (I.comap g) hJ ≫ g := by
    have e : gI ≫ normalizedBlowUp I hI = (gI ≫ (blowUp I).normalization hI) ≫ blowUpToBase I := by
      rw [Category.assoc]; rfl
    rw [e, hgI, hcomm0]
  haveI hredJ : AlgebraicGeometry.IsReduced
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp (I.comap g)) hJ) :=
    (fun (X : Scheme.{u}) [IsIntegral X] => (inferInstance : AlgebraicGeometry.IsReduced X)) _
  have hdense : Dense ((((normalizedBlowUp (I.comap g) hJ ≫ g) ⁻¹ᵁ I.support.compl :
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
        (blowUp (I.comap g)) hJ).Opens)) : Set
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp (I.comap g)) hJ)) := by
    refine IsOpen.dense (TopologicalSpace.Opens.isOpen _) ⟨genericPoint _, ?_⟩
    show (normalizedBlowUp (I.comap g) hJ ≫ g) (genericPoint _) ∈ I.support.compl
    rw [Scheme.Hom.comp_apply, hηY, hηZ]
    exact hηU
  refine ⟨gI, hcomm, fun y hy => ?_⟩
  exact ext_of_comp_normalizedBlowUp I hI (normalizedBlowUp (I.comap g) hJ ≫ g) hdense hy hcomm

end MMP

end
