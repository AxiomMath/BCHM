module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.Birational

/-!
Helpers of card `lem_tzn1_qt_tower_untouched`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_tower_untouched` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_tower_untouched

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
open Stacks.RelativeProj HomogeneousLocalization

  Opposite Limits



section Aux


variable {X : Scheme.{u}} {𝒮 : Situation.{u}} {π : X ⟶ 𝒮.base} {ι : ∀ (V : 𝒮.base.Opens) (e : ℤ), (𝒮.algebra.piece e).val.obj (op V) → Γ(X, π ⁻¹ᵁ V)}


/-- If the relative `Proj` over an affine open `V` is `V`, the structure morphism restricts to an
isomorphism over `V`. -/
theorem isIso_restrict_of_isIso_projInclusion (𝒮 : Situation.{u})
    {V : 𝒮.base.Opens} (hV : IsAffineOpen V) [IsIso (𝒮.projInclusionToOpen V hV)] :
    IsIso (𝒮.relativeProjToBase ∣_ V) := by
  have hpb := (𝒮.relativeProjChart_isPullback ⟨V, hV⟩).flip
  have hpb' := (isPullback_morphismRestrict 𝒮.relativeProjToBase V)
  have e : (𝒮.relativeProjToBase ∣_ V) = hpb'.isoPullback.hom ≫ hpb.isoPullback.inv ≫
      𝒮.projInclusionToOpen V hV := by
    rw [hpb.isoPullback_inv_fst, hpb'.isoPullback_hom_fst]
  rw [e]
  infer_instance

end Aux

/-- A morphism of schemes is an isomorphism over an open `W` of the target as soon as it is one
over every affine open contained in `W`. -/
theorem isIso_morphismRestrict_of_forall_affine {X Y : Scheme.{u}} (f : X ⟶ Y)
    (W : Y.Opens) (h : ∀ V : Y.Opens, IsAffineOpen V → V ≤ W → IsIso (f ∣_ V)) :
    IsIso (f ∣_ W) := by
  have : MorphismProperty.isomorphisms Scheme (f ∣_ W) := by
    refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
      (P := MorphismProperty.isomorphisms Scheme) fun x => ?_
    obtain ⟨V, hV, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset (x := x.1) (U := W) x.2
    refine ⟨W.ι ⁻¹ᵁ V, hxV, ?_⟩
    have hVeq : W.ι ''ᵁ (W.ι ⁻¹ᵁ V) = V := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.2 hVW
    have h1 : IsIso (f ∣_ (W.ι ''ᵁ (W.ι ⁻¹ᵁ V))) := by rw [hVeq]; exact h V hV hVW
    have e := morphismRestrict_morphismRestrict_ι_isoImage_hom f W (W.ι ⁻¹ᵁ V)
    have h3 : IsIso (X.homOfLE (image_morphismRestrict_preimage f W (W.ι ⁻¹ᵁ V)).le) :=
      (X.isoOfEq (image_morphismRestrict_preimage f W (W.ι ⁻¹ᵁ V))).isIso_hom
    have h2 : IsIso (f ∣_ W ∣_ (W.ι ⁻¹ᵁ V) ≫ (W.ι.isoImage (W.ι ⁻¹ᵁ V)).hom) := by
      rw [e]
      infer_instance
    show IsIso _
    exact IsIso.of_isIso_comp_right _ (W.ι.isoImage (W.ι ⁻¹ᵁ V)).hom
  exact this

/-- Over an affine open disjoint from the support of an ideal sheaf, the ideal sheaf is trivial. -/
theorem ideal_eq_top_of_forall_notMem_support {Z : Scheme.{u}} (K : Z.IdealSheafData)
    (U : Z.affineOpens) (hU : ∀ x ∈ (U : Z.Opens), x ∉ K.support) : K.ideal U = ⊤ := by
  have h1 := Scheme.IdealSheafData.coe_support_inter K U
  have h2 : (K.support : Set Z) ∩ (U : Set Z) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hx1, hx2⟩
    exact hU x hx2 hx1
  have h3 : Z.zeroLocus (U := U.1) (K.ideal U : Set Γ(Z, U.1)) ∩ (U : Set Z) = ∅ := by
    rw [← h1, h2]
  have h4 := U.2.fromSpec_image_zeroLocus (K.ideal U : Set Γ(Z, U.1))
  rw [h3] at h4
  exact PrimeSpectrum.zeroLocus_empty_iff_eq_top.1 (Set.image_eq_empty.1 h4)


end Helpers_lem_tzn1_qt_tower_untouched
