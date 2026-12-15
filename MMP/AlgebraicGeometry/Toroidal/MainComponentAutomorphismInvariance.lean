module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Pullbacks.MainComponent

/-!
# Invariance of the closure of the generic fibre of a base change under automorphisms

An automorphism of a scheme over a base, base changed along a morphism with irreducible source,
maps the closure of the generic fibre of the base change onto itself.

Precisely, let `Z`, `B` and `B'` be schemes with `B'` irreducible, let `g : Z ⟶ B` and
`β : B' ⟶ B` be morphisms, and let `Z' ⊆ Z ×_B B'` be the closure of the fibre of the second
projection `Z ×_B B' ⟶ B'` over the generic point of `B'`, with its reduced structure; its ideal
sheaf is `genericFiberMainComponent g β`. If `γ` is an automorphism of `Z` with `γ ≫ g = g`,
then the automorphism `γ ×_B id_{B'}` of `Z ×_B B'` maps `Z'` onto itself.

## Main results

* `genericFiberMainComponent_comap_pullbackMap`: for an automorphism `γ` of `Z` over `B`,
  the ideal sheaf `genericFiberMainComponent g β` is invariant under pulling back along
  `γ ×_B id_{B'}`.

## Implementation notes

A closed subscheme is recorded by its ideal sheaf, so, writing `φ` for `γ ×_B id_{B'}`, "`φ`
maps `Z'` onto itself" is stated as
`(genericFiberMainComponent g β).comap φ = genericFiberMainComponent g β`; since `φ` is an
isomorphism, this says exactly that `φ` restricts to an automorphism of the closed subscheme
`Z'`. The statement needs no hypotheses beyond those of `genericFiberMainComponent`
(varieties, dominance and birationality are not used).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

private lemma closure_image_closure_eq {X : Scheme} (e : X ⟶ X) [IsIso e] (F : Set X)
    (h : e ⁻¹' F = F) : closure (e '' closure F) = closure F := by
  have hs : Function.Surjective e := (inferInstance : Surjective e).surj
  have himg : e '' F = F := by
    have := Set.image_preimage_eq F hs
    rwa [h] at this
  apply le_antisymm
  · refine closure_minimal ?_ isClosed_closure
    calc e '' closure F ⊆ closure (e '' F) := image_closure_subset_closure_image e.continuous
      _ = closure F := by rw [himg]
  · apply closure_mono
    calc F = e '' F := himg.symm
      _ ⊆ _ := Set.image_mono subset_closure

private lemma comap_le_of_iso {X : Scheme} (e : X ⟶ X) [IsIso e] (F : Set X)
    (h : e ⁻¹' F = F) :
    (Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure F)).comap e ≤
      Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure F) := by
  refine le_trans (le_of_eq ?_) (Scheme.IdealSheafData.comap_map_le _ e)
  rw [Scheme.IdealSheafData.map_vanishingIdeal]
  congr 2
  apply SetLike.coe_injective
  exact (closure_image_closure_eq e F h).symm

private lemma comap_eq_of_iso {X : Scheme} (e : X ≅ X) (F : Set X)
    (h : e.hom ⁻¹' F = F) (h' : e.inv ⁻¹' F = F) :
    (Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure F)).comap e.hom =
      Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure F) := by
  apply le_antisymm (comap_le_of_iso e.hom F h)
  have h1 := comap_le_of_iso e.inv F h'
  have h3 := Scheme.IdealSheafData.comap_comp
    (Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure F)) e.hom e.inv
  rw [Iso.hom_inv_id, Scheme.IdealSheafData.comap_id] at h3
  calc _ = _ := h3
    _ ≤ _ := Scheme.IdealSheafData.comap_mono e.hom h1

private lemma preimage_fiber_eq {X Y : Scheme} (s : X ⟶ Y) (y : Y) (f : X ⟶ X)
    (hf : f ≫ s = s) : f ⁻¹' (s ⁻¹' {y}) = s ⁻¹' {y} := by
  ext x
  have h2 : s (f x) = s x := by rw [← Scheme.Hom.comp_apply, hf]
  simp only [Set.mem_preimage, Set.mem_singleton_iff, h2]

/-- If `γ` is an automorphism of `Z` over `B` (i.e. `γ ≫ g = g`), then the automorphism
`γ ×_B id_{B'}` of `Z ×_B B'` maps the closure of the fibre of `Z ×_B B' ⟶ B'` over the generic
point of `B'` onto itself: its ideal sheaf `genericFiberMainComponent g β` is invariant under
pullback along `γ ×_B id_{B'}`. -/
@[mmp "lem_tzn1_tz_main_component_action"]
public theorem genericFiberMainComponent_comap_pullbackMap {Z B B' : Scheme.{u}} (g : Z ⟶ B)
    (β : B' ⟶ B) [IrreducibleSpace B'] (γ : Z ≅ Z) (hγ : γ.hom ≫ g = g) :
    (genericFiberMainComponent g β).comap
        (pullback.map g β g β γ.hom (𝟙 B') (𝟙 B) (by simp [hγ]) (by simp)) =
      genericFiberMainComponent g β := by
  have hγ' : γ.inv ≫ g = g := by rw [Iso.inv_comp_eq, hγ]
  let e : pullback g β ≅ pullback g β :=
    { hom := pullback.map g β g β γ.hom (𝟙 B') (𝟙 B) (by simp [hγ]) (by simp)
      inv := pullback.map g β g β γ.inv (𝟙 B') (𝟙 B) (by simp [hγ']) (by simp)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  exact comap_eq_of_iso e _ (preimage_fiber_eq _ _ _ (by simp [e]))
    (preimage_fiber_eq _ _ _ (by simp [e]))

end MMP

end
