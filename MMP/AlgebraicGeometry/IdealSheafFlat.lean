module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Ideal sheaves along flat surjective morphisms

Let `p : X' ⟶ X` be a flat surjective morphism of schemes. At every point `x'` of `X'` the map
of stalks `𝒪_{X,p(x')} ⟶ 𝒪_{X',x'}` is a flat local homomorphism, hence faithfully flat and in
particular injective. Since every point of `X` is hit, `p` is injective on sections over every
open, so its kernel is trivial. Consequently, pushing the pullback `𝓘 𝒪_{X'}` of an ideal sheaf
`𝓘 ⊆ 𝒪_X` forward along `p` recovers `𝓘`: the pullback is the kernel of
`X' ×_X V(𝓘) ⟶ X'`, and its pushforward is the kernel of `X' ×_X V(𝓘) ⟶ V(𝓘) ⟶ X`, whose first
factor is a base change of `p` and so has trivial kernel.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.map_comap_of_flat_of_surjective`: for a flat
  surjective morphism `p`, `(I.comap p).map p = I`.
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- A flat surjective morphism is injective on sections over every open: the stalk maps are
faithfully flat, hence injective. -/
private lemma Scheme.Hom.injective_app_of_flat_of_surjective {W Y : Scheme.{u}} (g : W ⟶ Y)
    [Flat g] [Surjective g] (U : Y.Opens) : Function.Injective (g.app U) := by
  intro a b hab
  refine TopCat.Presheaf.section_ext Y.sheaf U a b fun y hy => ?_
  obtain ⟨x, rfl⟩ := g.surjective y
  algebraize [(g.stalkMap x).hom]
  have : Module.Flat (Y.presheaf.stalk (g x)) (W.presheaf.stalk x) := Flat.stalkMap g x
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (g x)) (W.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := Y.presheaf.stalk (g x))
    (B := W.presheaf.stalk x)
  apply FaithfulSMul.algebraMap_injective (Y.presheaf.stalk (g x)) (W.presheaf.stalk x)
  exact (g.germ_stalkMap_apply U x hy a).trans
    ((congrArg _ hab).trans (g.germ_stalkMap_apply U x hy b).symm)

/-- The kernel of a flat surjective morphism is trivial. -/
private lemma Scheme.Hom.ker_eq_bot_of_flat_of_surjective {W Y : Scheme.{u}} (g : W ⟶ Y)
    [Flat g] [Surjective g] : g.ker = ⊥ := by
  refine le_bot_iff.mp ?_
  rw [← Scheme.IdealSheafData.ofIdeals_ideal (⊥ : Y.IdealSheafData)]
  refine Scheme.IdealSheafData.ofIdeals_mono fun U a ha => ?_
  have : a = 0 := g.injective_app_of_flat_of_surjective U.1 (by simpa using ha)
  simp [this]

/-- Pushing forward the pullback of an ideal sheaf along a flat surjective morphism recovers it:
the pushforward is the kernel of `X' ×_X V(I) ⟶ V(I) ⟶ X`, whose first factor is a base change
of `p` and so has trivial kernel. -/
theorem Scheme.IdealSheafData.map_comap_of_flat_of_surjective {X X' : Scheme.{u}} (p : X' ⟶ X)
    [Flat p] [Surjective p] (I : X.IdealSheafData) : (I.comap p).map p = I := by
  rw [map, ← comapIso_hom_fst I p, Category.assoc, pullback.condition,
    Scheme.Hom.ker_comp_of_isIso (I.comapIso p).hom, Scheme.Hom.ker_comp,
    (pullback.snd p I.subschemeι).ker_eq_bot_of_flat_of_surjective, map_bot, ker_subschemeι]

end AlgebraicGeometry

end
