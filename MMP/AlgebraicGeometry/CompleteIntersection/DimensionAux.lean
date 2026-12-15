module

public import Mathlib
public import MMP.Attr

/-!
Auxiliary lemmas on the dimension of closed subschemes and smooth morphisms, used for the dimension
of a complete intersection (`MMP/AlgebraicGeometry/CompleteIntersection/Dimension.lean`).
-/

@[expose] public section

namespace MMP.CompleteIntersectionDimension

universe u

open AlgebraicGeometry CategoryTheory




theorem locallyOfFiniteType_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] :
    LocallyOfFiniteType f := by
  haveI : LocallyOfFinitePresentation f := inferInstance
  infer_instance

theorem dim_subscheme_eq {Y : Scheme.{u}} (I : Y.IdealSheafData) :
    topologicalKrullDim I.subscheme = topologicalKrullDim (I.support : Set Y) := by
  have h :=
    I.subschemeι.isClosedEmbedding.toIsEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq
  rwa [Scheme.IdealSheafData.range_subschemeι] at h


theorem support_comap_eq_range_inclusion {X : Scheme.{u}} (W Z : X.IdealSheafData)
    (h : W ≤ W ⊔ Z) :
    ((Z.comap W.subschemeι).support : Set W.subscheme) =
      Set.range (Scheme.IdealSheafData.inclusion h) := by
  set W' := W ⊔ Z
  set ι := W.subschemeι
  let inc := Scheme.IdealSheafData.inclusion h
  have hinc : inc ≫ ι = W'.subschemeι := Scheme.IdealSheafData.inclusion_subschemeι h
  have hinj : Function.Injective ι := ι.isClosedEmbedding.injective
  have hW' : (W'.support : Set X) = (W.support : Set X) ∩ (Z.support : Set X) := by
    rw [Scheme.IdealSheafData.support_sup]
    rfl
  ext t
  rw [Scheme.IdealSheafData.support_comap]
  constructor
  · intro ht
    have h1 : ι t ∈ (Z.support : Set X) := ht
    have h2 : ι t ∈ (W.support : Set X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨t, rfl⟩
    have h3 : ι t ∈ (W'.support : Set X) := by rw [hW']; exact ⟨h2, h1⟩
    rw [← Scheme.IdealSheafData.range_subschemeι] at h3
    obtain ⟨x, hx⟩ := h3
    refine ⟨x, hinj ?_⟩
    rw [← hx, ← hinc]
    rfl
  · rintro ⟨x, rfl⟩
    have h3 : W'.subschemeι x ∈ (W'.support : Set X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨x, rfl⟩
    rw [hW'] at h3
    have : ι (inc x) = W'.subschemeι x := by rw [← hinc]; rfl
    show ι (inc x) ∈ (Z.support : Set X)
    rw [this]; exact h3.2


end MMP.CompleteIntersectionDimension
