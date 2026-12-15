module
public import MMP.AlgebraicGeometry.MMP.Contraction.ExtremalRayContraction
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Morphisms.FiniteCoverTrace
public import MMP.AlgebraicGeometry.Intersection.SelfIntersectionHilbertDegree

/-!
# A relative contraction of an extremal ray is a contraction of the ray

Let `π : X ⟶ U` be a morphism of normal projective varieties over a field `k`, `R` an extremal
ray of the relative closed cone of curves `Mori.relativeClosedConeOfCurves sX π`, and
`(ψ : X ⟶ Z, g : Z ⟶ U)` a relative contraction of `R` over `U`: `g` is projective,
`g ∘ ψ = π`, `ψ_* 𝒪_X = 𝒪_Z`, and a curve `C ⊆ X` with `π(C)` a point is mapped to a point by
`ψ` if and only if `[C] ∈ R`.
Then `(ψ, g)` is a contraction of the extremal ray `R` with `π_Z = g`: the target `Z` is a
normal variety (the isomorphism `𝒪_Z ≅ ψ_* 𝒪_X` makes `ψ` dominant, hence surjective, and
transports reducedness and integral closedness from `X` to `Z`), it is projective since it is
projective over the projective variety `U`, and so `ψ` is a projective morphism between
projective varieties.

## Main results

* `BCHM.IsContractionOfExtremalRay.of_isRelativeContractionOfFace`: a contraction
  `Mori.IsRelativeContractionOfFace` of an extremal ray of the relative closed cone of curves
  is a contraction `BCHM.IsContractionOfExtremalRay` of that ray.

## Implementation notes

The structure morphism of `Z` is any `sZ : Z ⟶ Spec k` with `g ≫ sU = sZ`. The base `U` is assumed
normal, as `BCHM.IsContractionOfExtremalRay` records the normality of `U`. The morphism `π` is not
assumed projective: a morphism of projective varieties is projective. The source works over
`k = ℂ`; here `k` is an arbitrary field.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KM98], Theorem 3.25
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- A proper morphism `ψ : X ⟶ Z` from an integral scheme, with `𝒪_Z ⟶ ψ_* 𝒪_X` an isomorphism,
is surjective, and `Z` is integral. -/
private theorem surjective_and_isIntegral_of_isIso_app {X Z : Scheme.{u}} [IsIntegral X]
    (ψ : X ⟶ Z) [IsProper ψ] (hiso : ∀ V : Z.Opens, IsIso (ψ.app V)) :
    Function.Surjective ψ ∧ IsIntegral Z := by
  have hcl : IsClosed (Set.range ψ) := ψ.isClosedMap.isClosed_range
  have hsurj : Function.Surjective ψ := by
    intro z
    by_contra hz
    let V : Z.Opens := ⟨(Set.range ψ)ᶜ, hcl.isOpen_compl⟩
    have hzV : z ∈ V := fun ⟨x, hx⟩ => hz ⟨x, hx⟩
    have hbot : ψ ⁻¹ᵁ V = ⊥ := by
      refine TopologicalSpace.Opens.ext (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · exact absurd ⟨x, rfl⟩ (show ψ x ∈ (Set.range ψ)ᶜ from hx)
      · exact hx.elim
    have hb := (ConcreteCategory.isIso_iff_bijective (ψ.app V)).1 (hiso V)
    haveI : Subsingleton Γ(X, ψ ⁻¹ᵁ V) := by rw [hbot]; infer_instance
    haveI : Subsingleton Γ(Z, V) := hb.1.subsingleton
    have h1 : (1 : Γ(Z, V)) = 0 := Subsingleton.elim _ _
    have h2 := congrArg (Z.presheaf.germ V z hzV).hom h1
    rw [map_one, map_zero] at h2
    exact one_ne_zero h2
  haveI : Nonempty Z := ⟨ψ (Classical.arbitrary X)⟩
  haveI : IrreducibleSpace Z := Function.Surjective.irreducibleSpace ψ.continuous hsurj
  haveI : AlgebraicGeometry.IsReduced Z := ⟨fun V => by
    haveI : _root_.IsReduced Γ(X, ψ ⁻¹ᵁ V) := inferInstance
    exact isReduced_of_injective (ψ.app V).hom
      ((ConcreteCategory.isIso_iff_bijective _).1 (hiso V)).1⟩
  exact ⟨hsurj, (isIntegral_iff_irreducibleSpace_and_isReduced Z).2 ⟨inferInstance, inferInstance⟩⟩

/-- Let `π : X ⟶ U` be a morphism of projective varieties over `k` with `X` and `U` normal, `R` an
extremal ray of `relativeClosedConeOfCurves sX π`, and `(ψ, g)` a contraction of `R` over `U` in
the sense of `Mori.IsRelativeContractionOfFace`. Then `(ψ, g)` is a contraction of the extremal ray
`R` in the sense of `IsContractionOfExtremalRay`, for the structure morphism `sZ = g ≫ sU` of `Z`.
-/
@[mmp "lem_bcv_scaling_contraction_voc"]
public theorem IsContractionOfExtremalRay.of_isRelativeContractionOfFace {k : Type u} [Field k]
    {X U Z : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    {sZ : Z ⟶ Spec (.of k)} (hX : Mori.IsProjectiveVariety k sX) [IsNormal X]
    (hU : Mori.IsProjectiveVariety k sU) [IsNormal U] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {R : Set (RelativeNumericalCurveClasses sX π)}
    (hR : IsExtremalRay ℝ
      (relativeClosedConeOfCurves sX π : Set (RelativeNumericalCurveClasses sX π)) R)
    {ψ : X ⟶ Z} {g : Z ⟶ U} (h : IsRelativeContractionOfFace π R ψ g) (hg : g ≫ sU = sZ) :
    IsContractionOfExtremalRay k sX sU sZ π R ψ g := by
  have hXv : AlgebraicGeometry.IsVariety k sX := hX.toIsVariety
  have hUv : AlgebraicGeometry.IsVariety k sU := hU.toIsVariety
  haveI : IsIntegral X := hXv.toIsIntegral
  have hsXp : IsProjective sX := hX.isProjective.isProjective
  have hgP : IsProjective g := h.isProjectiveMorphism.isProjective
  haveI : IsSeparated g := hgP.isSeparated
  haveI : IsSeparated sU := hUv.toIsSeparated
  have hψZ : ψ ≫ sZ = sX := by rw [← hg, ← Category.assoc, h.comp_eq, hπ]
  haveI : IsSeparated sZ := by rw [← hg]; infer_instance
  haveI : IsProper sX := hsXp.isProper
  haveI : IsProper (ψ ≫ sZ) := by rw [hψZ]; infer_instance
  haveI : IsProper ψ := IsProper.of_comp ψ sZ
  obtain ⟨hsurj, hZint⟩ := surjective_and_isIntegral_of_isIso_app ψ h.isIso_app
  haveI := hZint
  have hZp : Mori.IsProjectiveVariety k sZ := IsProjectiveVariety.of_isProjective hU hgP hg
  have hZv : AlgebraicGeometry.IsVariety k sZ := hZp.toIsVariety
  haveI : IsDominant ψ := ⟨by rw [DenseRange, hsurj.range_eq]; exact dense_univ⟩
  haveI : IsIso ψ.c := by
    haveI : ∀ V, IsIso (ψ.c.app V) := fun V => h.isIso_app V.unop
    exact NatIso.isIso_of_isIso_app ψ.c
  have hXZ : AlgebraicGeometry.IsVariety k (ψ ≫ sZ) := by rw [hψZ]; exact hXv
  haveI hZn : IsNormal Z := isNormal_of_isIso_c sZ ψ hZv hXZ
  have hpt : AlgebraicGeometry.IsVariety k (𝟙 (Spec (.of k))) := IsVariety.mk
  have hψP : IsProjective ψ := by
    have := (MMP.Foundations.projective_proper_operations_of_isVariety k).2.2.2.1
      sX sZ (𝟙 _) hXv hZv hpt ψ sZ (by rw [hψZ]) (Category.comp_id _)
    refine this.2 ?_
    rw [hψZ]; exact hsXp
  have hπP : IsProjective π := by
    have := (MMP.Foundations.projective_proper_operations_of_isVariety k).2.2.2.1
      sX sU (𝟙 _) hXv hUv hpt π sU hπ (Category.comp_id _)
    refine this.2 ?_
    rw [hπ]; exact hsXp
  exact
    { isNormalVariety_source := ⟨hXv, inferInstance⟩
      isNormalVariety_base := ⟨hUv, inferInstance⟩
      comp_eq_source := hπ
      isGrothendieckProjective_source := hπP
      isExtremalRay := hR
      isContraction := ⟨hZv, hXv, hψZ, inferInstance, h.isIso_app⟩
      isNormalVariety_target := ⟨hZv, hZn⟩
      comp_eq_target := hg
      isGrothendieckProjective_target := hgP
      comp_eq := h.comp_eq
      isGrothendieckProjective := hψP
      isContractedBy_iff := h.isContractedBy_iff }

end MMP.BCHM
