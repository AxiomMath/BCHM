module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Normalization.NormalConnectedComponents

/-!
# An affine variety neighbourhood on which two étale maps restrict

Let `W` be a normal scheme, locally of finite type over a field `k`, and let
`P : W ⟶ F₁`, `C : W ⟶ F₂` be étale morphisms with `ϖ₁ ∘ P = ϖ₂ ∘ C =: Θ` for morphisms
`ϖ₁ : F₁ ⟶ V`, `ϖ₂ : F₂ ⟶ V`. For an open `V₀ ⊆ V` and a point `w ∈ Θ⁻¹(V₀)` there is an affine
open neighbourhood `W''` of `w` inside `Θ⁻¹(V₀)` which is a variety over `k`, and the
restrictions `P|_{W''} : W'' ⟶ ϖ₁⁻¹(V₀)` and `C|_{W''} : W'' ⟶ ϖ₂⁻¹(V₀)` are étale with
`ϖ₁ ∘ P|_{W''} = ϖ₂ ∘ C|_{W''}`.

## Main results

* `AlgebraicGeometry.exists_isAffineOpen_isVariety_etale_resLE`: the statement above.

## Implementation notes

* The source works over `ℂ`, with `W` of finite type and `w` a closed point. The statement here
  is over an arbitrary field and asks only that `W` be locally of finite type; closedness of `w`
  plays no role, so it is not assumed.
* The containment `W'' ⊆ Θ⁻¹(V₀)` is recorded as the two containments `W'' ⊆ P⁻¹(ϖ₁⁻¹(V₀))` and
  `W'' ⊆ C⁻¹(ϖ₂⁻¹(V₀))`, each equivalent to it, which are exactly what the restrictions
  `Scheme.Hom.resLE` need. The restricted target `ϖᵢ⁻¹(V₀)` is the open subscheme `ϖᵢ ⁻¹ᵁ V₀`, and
  `ϖᵢ` on it is `ϖᵢ ∣_ V₀`.
-/

open CategoryTheory

namespace AlgebraicGeometry

universe u

private theorem exists_variety_nbhd {k : Type u} [Field k] {WA : Scheme.{u}}
    (sW : WA ⟶ Spec (.of k)) [LocallyOfFiniteType sW] [IsNormal WA] (w' : ↥WA)
    (O : WA.Opens) (hwO : w' ∈ O) :
    ∃ (U : WA.Opens) (_ : IsAffineOpen U), w' ∈ U ∧ U ≤ O ∧
      AlgebraicGeometry.IsVariety k (U.ι ≫ sW) := by
  haveI : IsLocallyNoetherian WA := LocallyOfFiniteType.isLocallyNoetherian sW
  obtain ⟨⟨Uc, hUc, hint, -⟩, -⟩ :=
    MMP.exists_opens_connectedComponents_isIntegral_of_isNormal (X := WA)
  have hw : w' ∈ Uc (ConnectedComponents.mk w') := by
    have : w' ∈ (Uc (ConnectedComponents.mk w') : Set WA) := by rw [hUc]; rfl
    exact this
  obtain ⟨B, hBaff, hwB, hBsub⟩ := exists_isAffineOpen_mem_and_subset
    (x := w') (U := Uc (ConnectedComponents.mk w') ⊓ O) ⟨hw, hwO⟩
  have hBUc : B ≤ Uc (ConnectedComponents.mk w') := fun x hx => (hBsub hx).1
  have hBO : B ≤ O := fun x hx => (hBsub hx).2
  refine ⟨B, hBaff, hwB, hBO, ?_⟩
  haveI : IsAffine B.toScheme := hBaff
  haveI : Nonempty B := ⟨⟨w', hwB⟩⟩
  haveI : IrreducibleSpace ↥(Uc (ConnectedComponents.mk w')) :=
    ((isIntegral_iff_irreducibleSpace_and_isReduced _).1 (hint (ConnectedComponents.mk w')).1).1
  have hS : IsIrreducible ((Uc (ConnectedComponents.mk w') : WA.Opens) : Set WA) := by
    have := (IrreducibleSpace.isIrreducible_univ ↥(Uc (ConnectedComponents.mk w'))).image
      (Uc (ConnectedComponents.mk w')).ι.base
      (Scheme.Hom.continuous _).continuousOn
    have h2 : ((Uc (ConnectedComponents.mk w')).ι.base '' Set.univ : Set WA) =
        ((Uc (ConnectedComponents.mk w') : WA.Opens) : Set WA) := by
      rw [Set.image_univ]
      exact Scheme.Opens.range_ι _
    exact h2 ▸ this
  have hBirr : IsIrreducible ((B : WA.Opens) : Set WA) := by
    refine ⟨⟨w', hwB⟩, fun u v hu hv hBu hBv => ?_⟩
    obtain ⟨x, hxB, hxu⟩ := hBu
    obtain ⟨y, hyB, hyv⟩ := hBv
    obtain ⟨z, -, ⟨hzB, hzu⟩, -, hzv⟩ := hS.2 ((B : Set WA) ∩ u) ((B : Set WA) ∩ v)
      (B.isOpen.inter hu) (B.isOpen.inter hv) ⟨x, hBUc hxB, hxB, hxu⟩ ⟨y, hBUc hyB, hyB, hyv⟩
    exact ⟨z, hzB, hzu, hzv⟩
  haveI : IrreducibleSpace B.toScheme := Subtype.irreducibleSpace hBirr
  haveI : IsIntegral B.toScheme :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).2 ⟨inferInstance, inferInstance⟩
  haveI : LocallyOfFiniteType (B.ι ≫ sW) := inferInstance
  haveI : IsSeparated (B.ι ≫ sW) := inferInstance
  haveI : QuasiCompact (B.ι ≫ sW) := inferInstance
  exact IsVariety.mk

/-- Given étale `P : W ⟶ F₁`, `C : W ⟶ F₂` with `P ≫ ϖ₁ = C ≫ ϖ₂` on a normal `W` locally of
finite type over `k`, every point `w` of `(P ≫ ϖ₁)⁻¹(V₀)` has an affine open neighbourhood
`W'' ⊆ (P ≫ ϖ₁)⁻¹(V₀)` which is a `k`-variety, on which `P` and `C` restrict to étale morphisms
`W'' ⟶ ϖ₁ ⁻¹ᵁ V₀` and `W'' ⟶ ϖ₂ ⁻¹ᵁ V₀` with `ϖ₁ ∘ P|_{W''} = ϖ₂ ∘ C|_{W''}`. -/
@[mmp "lem_tsr_ak_upstairs_chart_neighbourhood"]
public theorem exists_isAffineOpen_isVariety_etale_resLE {k : Type u} [Field k]
    {W F₁ F₂ V : Scheme.{u}} (sW : W ⟶ Spec (.of k)) [LocallyOfFiniteType sW] [IsNormal W]
    (ϖ₁ : F₁ ⟶ V) (ϖ₂ : F₂ ⟶ V) (P : W ⟶ F₁) (C : W ⟶ F₂) [Etale P] [Etale C]
    (hPC : P ≫ ϖ₁ = C ≫ ϖ₂) (V₀ : V.Opens) (w : W) (hw : w ∈ (P ≫ ϖ₁) ⁻¹ᵁ V₀) :
    ∃ (W'' : W.Opens) (hP : W'' ≤ P ⁻¹ᵁ ϖ₁ ⁻¹ᵁ V₀) (hC : W'' ≤ C ⁻¹ᵁ ϖ₂ ⁻¹ᵁ V₀),
      IsAffineOpen W'' ∧ w ∈ W'' ∧ IsVariety k (W''.ι ≫ sW) ∧
      Etale (P.resLE (ϖ₁ ⁻¹ᵁ V₀) W'' hP) ∧ Etale (C.resLE (ϖ₂ ⁻¹ᵁ V₀) W'' hC) ∧
      P.resLE (ϖ₁ ⁻¹ᵁ V₀) W'' hP ≫ ϖ₁ ∣_ V₀ = C.resLE (ϖ₂ ⁻¹ᵁ V₀) W'' hC ≫ ϖ₂ ∣_ V₀ := by
  have hw' : w ∈ P ⁻¹ᵁ ϖ₁ ⁻¹ᵁ V₀ := hw
  obtain ⟨U, hU, hwU, hUle, hvar⟩ := exists_variety_nbhd sW w _ hw'
  have hP : U ≤ P ⁻¹ᵁ ϖ₁ ⁻¹ᵁ V₀ := hUle
  have hC : U ≤ C ⁻¹ᵁ ϖ₂ ⁻¹ᵁ V₀ := by
    intro x hx
    have : x ∈ (P ≫ ϖ₁) ⁻¹ᵁ V₀ := hP hx
    rw [hPC] at this
    exact this
  refine ⟨U, hP, hC, hU, hwU, hvar, inferInstance, inferInstance, ?_⟩
  rw [← cancel_mono V₀.ι]
  simp [Category.assoc, hPC]

end AlgebraicGeometry
