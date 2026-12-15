module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Etale.StalkMap

/-!
# Flatness at a point along a source flat at that point

Let `f : X ⟶ B` and `g : W ⟶ X` be morphisms of schemes, `w ∈ W` and `x = g w`, and suppose that
the stalk map `𝒪_{X,x} ⟶ 𝒪_{W,w}` is flat (for instance, when `g` is étale). Then `f` is flat at
`x` if and only if `g ≫ f` is flat at `w`.

One direction is the stability of flatness under composition. For the other, the stalk map of
`g` at `w` is a flat local homomorphism of local rings, hence faithfully flat, and flatness
descends along a faithfully flat extension: if `A → R → C` with `C` flat over `A` and faithfully
flat over `R`, then `R ⊗_A -` preserves injections because `C ⊗_R (R ⊗_A -) ≅ C ⊗_A -` does
and `C ⊗_R -` reflects them.

## Main results

* `flat_stalkMap_iff_flat_stalkMap_comp`: flatness of `f` at `g w` is equivalent to flatness
  of `g ≫ f` at `w` when `g` is flat at `w`.

## Implementation notes

Flatness of a morphism at a point is flatness of its stalk map, `(f.stalkMap x).hom.Flat`.

## References

* [The Stacks Project, Tag 00HT][stacks-project]
-/

universe u

open AlgebraicGeometry TensorProduct CategoryTheory

namespace MMP

/-- **Flatness at a point, checked on a source flat there.** If `g : W ⟶ X` is flat at `w`, then
`f : X ⟶ B` is flat at `g w` if and only if `g ≫ f` is flat at `w`. -/
@[mmp "lem_tsr_lib_flat_local_source"]
public theorem flat_stalkMap_iff_flat_stalkMap_comp {W X B : Scheme.{u}} (f : X ⟶ B)
    (g : W ⟶ X) (w : W) (hg : (g.stalkMap w).hom.Flat) :
    (f.stalkMap (g w)).hom.Flat ↔ ((g ≫ f).stalkMap w).hom.Flat := by
  have e : ((g ≫ f).stalkMap w).hom = (g.stalkMap w).hom.comp (f.stalkMap (g w)).hom := by
    rw [Scheme.Hom.stalkMap_comp]; rfl
  rw [e]
  refine ⟨fun hf ↦ hf.comp hg, fun h ↦ ?_⟩
  have descent : ∀ {A R C : Type u} [CommRing A] [CommRing R] [CommRing C] [Algebra A R]
      [Algebra R C] [Algebra A C] [IsScalarTower A R C] [Module.FaithfullyFlat R C]
      [Module.Flat A C], Module.Flat A R := by
    intro A R C _ _ _ _ _ _ _ _ _
    rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
    intro N P _ _ _ _ u hu
    rw [← LinearMap.baseChange_eq_ltensor]
    refine (Module.FaithfullyFlat.lTensor_injective_iff_injective R C
      (LinearMap.baseChange R u)).1 ?_
    have heq : ⇑((LinearMap.baseChange R u).lTensor C) =
        (AlgebraTensorModule.cancelBaseChange A R C C P).symm ∘ (u.lTensor C) ∘
          (AlgebraTensorModule.cancelBaseChange A R C C N) := by
      ext x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul c y =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | tmul b n =>
          simp only [Function.comp_apply, LinearMap.lTensor_tmul, LinearMap.baseChange_tmul,
            AlgebraTensorModule.cancelBaseChange_tmul]
          rw [LinearEquiv.eq_symm_apply, AlgebraTensorModule.cancelBaseChange_tmul]
        | add y z hy hz => simp_all [tmul_add]
      | add x y hx hy => simp_all
    rw [heq]
    exact (AlgebraTensorModule.cancelBaseChange A R C C P).symm.injective.comp
      ((Module.Flat.lTensor_preserves_injective_linearMap u hu).comp
        (AlgebraTensorModule.cancelBaseChange A R C C N).injective)
  letI := (f.stalkMap (g w)).hom.toAlgebra
  letI := (g.stalkMap w).hom.toAlgebra
  letI := ((g.stalkMap w).hom.comp (f.stalkMap (g w)).hom).toAlgebra
  haveI : IsScalarTower (B.presheaf.stalk (f (g w))) (X.presheaf.stalk (g w))
      (W.presheaf.stalk w) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : Module.Flat (B.presheaf.stalk (f (g w))) (W.presheaf.stalk w) := h
  haveI : Module.Flat (X.presheaf.stalk (g w)) (W.presheaf.stalk w) := hg
  haveI : IsLocalHom (algebraMap (X.presheaf.stalk (g w)) (W.presheaf.stalk w)) :=
    inferInstanceAs <| IsLocalHom (g.stalkMap w).hom
  haveI : Module.FaithfullyFlat (X.presheaf.stalk (g w)) (W.presheaf.stalk w) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact descent (C := W.presheaf.stalk w)

end MMP
