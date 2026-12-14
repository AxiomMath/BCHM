module
public import MMP.AlgebraicGeometry.Variety.Basic
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The normalization of an integral scheme over an affine open

Let `Y` be an integral scheme with function field `R(Y)` and let `ν : Ỹ ⟶ Y` be its
normalization `Scheme.fromIntegralNormalization Y`. For every nonempty affine open `W = Spec B`
of `Y`, the preimage `ν⁻¹(W)` is affine, and it is isomorphic over `W` to `Spec B'`, where `B'`
is the integral closure of the domain `B` in its fraction field `R(Y)` and `Spec B' ⟶ W` is
induced by the inclusion `B ⊆ B'`.

## Main results

* `Scheme.isAffineOpen_preimage_fromIntegralNormalization_and_exists_iso`: the preimage of a
  nonempty affine open `W = Spec B` under the normalization is affine and isomorphic over `W` to
  the spectrum of the integral closure of `B` in the function field.

## Implementation notes

The affine open `W` is required to be nonempty, since the empty open has the zero ring as
coordinate ring, which is not a domain. The fraction field of `B = Γ(Y, W)` is taken to be the
function field `R(Y)`, which is a fraction field of `B` by
`AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen`. That the isomorphism
`ν⁻¹(W) ≅ Spec B'` lies over `W` is expressed by the commutativity of
`ν⁻¹(W) ≅ Spec B' ⟶ Spec B ⟶ Y` with `ν⁻¹(W) ⟶ Ỹ ⟶ Y`, where `Spec B ⟶ Y` is the open immersion
onto `W`.

## References

* [Stacks Project, Tag 035E](https://stacks.math.columbia.edu/tag/035E)
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Intersection.Scheme

/-- The normalization `ν : Ỹ ⟶ Y` of an integral scheme is affine over every nonempty affine open
`W` of `Y`: the preimage `ν⁻¹(W)` is affine and isomorphic over `W` to the spectrum of the integral
closure of `Γ(Y, W)` in the function field of `Y`. -/
@[mmp "lem_tsr_lib_normalization_affine"]
public theorem isAffineOpen_preimage_fromIntegralNormalization_and_exists_iso
    (Y : AlgebraicGeometry.Scheme.{u}) [IsIntegral Y] {W : Y.Opens} (hW : IsAffineOpen W)
    [Nonempty W] :
    IsAffineOpen (fromIntegralNormalization Y ⁻¹ᵁ W) ∧
      ∃ e : (fromIntegralNormalization Y ⁻¹ᵁ W).toScheme ≅
          Spec (.of (integralClosure Γ(Y, W) Y.functionField)),
        e.hom ≫ Spec.map (CommRingCat.ofHom
            (algebraMap Γ(Y, W) (integralClosure Γ(Y, W) Y.functionField))) ≫ hW.fromSpec =
          (fromIntegralNormalization Y ⁻¹ᵁ W).ι ≫ fromIntegralNormalization Y := by
  set f := Y.fromSpecStalk (genericPoint Y)
  suffices IsAffineOpen (f.fromNormalization ⁻¹ᵁ W) ∧
      ∃ e : (f.fromNormalization ⁻¹ᵁ W).toScheme ≅
          Spec (.of (integralClosure Γ(Y, W) Y.functionField)),
        e.hom ≫ Spec.map (CommRingCat.ofHom
            (algebraMap Γ(Y, W) (integralClosure Γ(Y, W) Y.functionField))) ≫ hW.fromSpec =
          (f.fromNormalization ⁻¹ᵁ W).ι ≫ f.fromNormalization from this
  have hpre : IsAffineOpen (f.fromNormalization ⁻¹ᵁ W) := hW.preimage _
  have hη : genericPoint Y ∈ W := by
    obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty W›
    exact ((genericPoint_spec Y).specializes (Set.mem_univ x)).mem_open W.2 hx
  have hfW : f ⁻¹ᵁ W = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : Y.fromSpecStalk (genericPoint Y) x ⤳ genericPoint Y := by
      have := Set.mem_range_self (f := Y.fromSpecStalk (genericPoint Y)) x
      rwa [Scheme.range_fromSpecStalk] at this
    exact hx.mem_open W.2 hη
  letI := (f.app W).hom.toAlgebra
  let ρ : Γ(Spec (Y.presheaf.stalk (genericPoint Y)), f ⁻¹ᵁ W) ≅ CommRingCat.of Y.functionField :=
    (Spec _).presheaf.mapIso (eqToIso hfW.symm).op ≪≫ Scheme.ΓSpecIso _
  have hρ : f.app W ≫ ρ.hom = Y.germToFunctionField W := by
    simp only [ρ, f, Scheme.fromSpecStalk_app hη, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, ← Functor.map_comp_assoc]
    simp [Scheme.germToFunctionField]
  let σ : Γ(Spec (Y.presheaf.stalk (genericPoint Y)), f ⁻¹ᵁ W) ≃ₐ[Γ(Y, W)] Y.functionField :=
    { toRingEquiv := ρ.commRingCatIsoToRingEquiv
      commutes' r := congr($hρ r) }
  let α : CommRingCat.of (integralClosure Γ(Y, W) Y.functionField) ≅
      Γ(f.normalization, f.fromNormalization ⁻¹ᵁ W) :=
    σ.mapIntegralClosure.symm.toRingEquiv.toCommRingCatIso ≪≫ (f.normalizationObjIso hW).symm
  refine ⟨hpre, hpre.isoSpec ≪≫ Scheme.Spec.mapIso α.op, ?_⟩
  have hα : CommRingCat.ofHom (algebraMap Γ(Y, W) (integralClosure Γ(Y, W) Y.functionField)) ≫
      α.hom = f.fromNormalization.app W := by
    rw [f.fromNormalization_app hW]
    simp only [α, Iso.trans_hom, Iso.symm_hom, ← Category.assoc]
    congr 1
    ext x
    exact congrArg Subtype.val (σ.mapIntegralClosure.symm.commutes x)
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map, Quiver.Hom.unop_op,
    Category.assoc, ← Spec.map_comp_assoc, hα, Scheme.Hom.app_eq_appLE,
    IsAffineOpen.SpecMap_appLE_fromSpec _ hW hpre]
  rw [← hpre.isoSpec_inv_ι, Category.assoc, Iso.hom_inv_id_assoc]

end MMP.Intersection.Scheme
