module
public import MMP.Formalized.def_tsr_ak_normalization_in_field
public import MMP.AlgebraicGeometry.Normalization.EtaleGenericFibre

/-!
# The normalization in a field extension over an étale chart

Let `B` be an integral scheme with function field `K(B)`, let `L ⊇ K(B)` be a field extension
and let `p : B^L ⟶ B` be the normalization of `B` in `L`. Let `U ⊆ B` be an affine open, `V₁` an
integral affine scheme and `h : V₁ ⟶ B` an étale morphism with `h(V₁) ⊆ U`. Then the base change
`B^L ×_B V₁` is, as a scheme over `V₁`, the spectrum of the integral closure of `𝒪(V₁)` in
`K(V₁) ⊗_{K(B)} L`.

The generic fibre of `h` is `Spec K(V₁)`: the ring `K(B) ⊗_{𝒪(U)} 𝒪(V₁)` is a localization of
the domain `𝒪(V₁)` and is étale over `K(B)`, hence a field between `𝒪(V₁)` and `K(V₁)`. So
`Spec L ×_B V₁ = Spec (K(V₁) ⊗_{K(B)} L)`, and the statement follows because normalization
commutes with smooth base change.

## Main results

* `Scheme.exists_pullback_fromNormalizationIn_iso_spec_integralClosure`: the isomorphism
  `B^L ×_B V₁ ≅ Spec (integralClosure 𝒪(V₁) (K(V₁) ⊗_{K(B)} L))` over `V₁`.

## Implementation notes

* Abramovich and Karu take `B` to be a normal variety and `L` finite over `K(B)`. Neither is
  needed: the argument works for any integral scheme `B` and any field extension `L`, and `V₁` is
  only required to be integral and affine.
* The extension `K(B) ⟶ K(V₁)` is `Mori.functionFieldMapAlgebra h`, which is defined for a dominant
  `h`; dominance is recorded as an instance argument. It holds automatically, since an étale
  morphism is open and `B` is irreducible.
* Abramovich and Karu write `L ⊗_{K(B)} K(V₁)`; here the factors are swapped, `K(V₁) ⊗_{K(B)} L`,
  so that the `𝒪(V₁)`-algebra structure is the one through the left factor,
  `𝒪(V₁) ⟶ K(V₁) ⟶ K(V₁) ⊗ L`, with `𝒪(V₁) ⟶ K(V₁)` the germ at the generic point.
* "As a scheme over `V₁`" says that the isomorphism, followed by the structure morphism
  `Spec (integralClosure …) ⟶ Spec 𝒪(V₁) ≅ V₁`, is the second projection of the pullback.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273, §5, [arXiv:alg-geom/9707012](https://arxiv.org/abs/alg-geom/9707012)
* [Stacks Project, Tag 03GV](https://stacks.math.columbia.edu/tag/03GV)
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace MMP.Scheme

/-- **The normalization in `L` over an étale chart.** Let `B` be an integral scheme, `L` a field
extension of `K(B)`, `U ⊆ B` an affine open, `V₁` an integral affine scheme and `h : V₁ ⟶ B` an
étale morphism with image in `U`. Then the base change of the normalization `B^L ⟶ B` of `B` in
`L` along `h` is isomorphic over `V₁` to `Spec` of the integral closure of `Γ(V₁, ⊤)` in
`K(V₁) ⊗_{K(B)} L`. -/
@[mmp "lem_tsr_ak_kummer_local_normalization_pullback"]
public theorem exists_pullback_fromNormalizationIn_iso_spec_integralClosure
    {B V₁ : AlgebraicGeometry.Scheme.{u}} [IsIntegral B] [IsIntegral V₁] [IsAffine V₁]
    (L : Type u) [Field L] [Algebra B.functionField L] (U : B.Opens) (hU : IsAffineOpen U)
    (h : V₁ ⟶ B) [Etale h] [IsDominant h] (hhU : Set.range h.base ⊆ U) :
    letI := MMP.Mori.functionFieldMapAlgebra h
    letI : Algebra Γ(V₁, ⊤) (V₁.functionField ⊗[B.functionField] L) :=
      (Algebra.TensorProduct.includeLeftRingHom.comp
        (V₁.presheaf.Γgerm (genericPoint V₁)).hom).toAlgebra
    ∃ φ : pullback (fromNormalizationIn B L) h ≅
        Spec (.of (integralClosure Γ(V₁, ⊤) (V₁.functionField ⊗[B.functionField] L))),
      φ.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(V₁, ⊤) _)) ≫ V₁.isoSpec.inv =
        pullback.snd (fromNormalizationIn B L) h := by
  letI := MMP.Mori.functionFieldMapAlgebra h
  letI : Algebra Γ(V₁, ⊤) (V₁.functionField ⊗[B.functionField] L) :=
    (Algebra.TensorProduct.includeLeftRingHom.comp
      (V₁.presheaf.Γgerm (genericPoint V₁)).hom).toAlgebra
  have hP := isPullback_spec_tensorProduct_functionField L U hU h hhU
  let F : Spec (.of (V₁.functionField ⊗[B.functionField] L)) ⟶ V₁ :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(V₁, ⊤) (V₁.functionField ⊗[B.functionField] L))) ≫
      V₁.isoSpec.inv
  obtain ⟨ψT, hψT⟩ := (pullback.snd (fromSpecExtension B L) h).exists_normalization_iso_of_iso_comp
    hP.isoPullback F hP.isoPullback_hom_snd
  obtain ⟨ψP, hψP⟩ := F.exists_normalization_iso_spec_integralClosure
  letI : Algebra Γ(V₁, ⊤) Γ(Spec (.of (V₁.functionField ⊗[B.functionField] L)), ⊤) :=
    F.appTop.hom.toAlgebra
  let ε : Γ(Spec (.of (V₁.functionField ⊗[B.functionField] L)), ⊤) ≃ₐ[Γ(V₁, ⊤)]
      (V₁.functionField ⊗[B.functionField] L) :=
    { toRingEquiv :=
        (Scheme.ΓSpecIso (.of (V₁.functionField ⊗[B.functionField] L))).commRingCatIsoToRingEquiv
      commutes' r := congr($(Scheme.SpecMap_comp_isoSpec_inv_appTop (Y := V₁)
        (CommRingCat.ofHom (algebraMap Γ(V₁, ⊤) (V₁.functionField ⊗[B.functionField] L)))) r) }
  let ε' := ε.mapIntegralClosure
  let Θ : Spec (.of (integralClosure Γ(V₁, ⊤)
      Γ(Spec (.of (V₁.functionField ⊗[B.functionField] L)), ⊤))) ≅
      Spec (.of (integralClosure Γ(V₁, ⊤) (V₁.functionField ⊗[B.functionField] L))) :=
    Scheme.Spec.mapIso ε'.toRingEquiv.toCommRingCatIso.op.symm
  have hΘ : Θ.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(V₁, ⊤)
      (integralClosure Γ(V₁, ⊤) (V₁.functionField ⊗[B.functionField] L)))) =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(V₁, ⊤)
        (integralClosure Γ(V₁, ⊤) Γ(Spec (.of (V₁.functionField ⊗[B.functionField] L)), ⊤)))) := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    congr 1
    ext r
    exact congrArg Subtype.val (ε'.symm.commutes r)
  refine ⟨(asIso ((fromSpecExtension B L).normalizationPullback h)).symm ≪≫ ψT.symm ≪≫ ψP ≪≫ Θ,
    ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc]
  rw [reassoc_of% hΘ, hψP, (Iso.inv_comp_eq ψT).2 hψT.symm, IsIso.inv_comp_eq]
  exact (Scheme.Hom.normalizationPullback_snd (fromSpecExtension B L) h).symm

end MMP.Scheme
