module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_log_smooth_boundary_codim_one`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_log_smooth_boundary_codim_one` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_log_smooth_boundary_codim_one

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace IsLocalRing




/-- Étale morphisms preserve the coheight of a point whose local ring is Noetherian; no
Noetherian hypothesis on the target is needed, as faithful flatness of the stalk map descends it. -/
lemma coheight_eq_of_etale_of_isNoetherianRing {W X : Scheme.{u}} (g : W ⟶ X) [Etale g]
    (w : W) [IsNoetherianRing (W.presheaf.stalk w)] :
    Order.coheight w = Order.coheight (g w) := by
  algebraize [(g.stalkMap w).hom]
  have hloc : IsLocalHom (algebraMap (X.presheaf.stalk (g w)) (W.presheaf.stalk w)) :=
    inferInstanceAs <| IsLocalHom (g.stalkMap w).hom
  have hflat : Module.Flat (X.presheaf.stalk (g w)) (W.presheaf.stalk w) := by
    rw [← RingHom.flat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
    exact Flat.stalkMap g w
  have hess : Algebra.EssFiniteType (X.presheaf.stalk (g w)) (W.presheaf.stalk w) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact LocallyOfFiniteType.stalkMap g w
  have hfu : Algebra.FormallyUnramified (X.presheaf.stalk (g w)) (W.presheaf.stalk w) := by
    rw [← RingHom.formallyUnramified_algebraMap, RingHom.algebraMap_toAlgebra]
    exact FormallyUnramified.stalkMap g w
  have hff : Module.FaithfullyFlat (X.presheaf.stalk (g w)) (W.presheaf.stalk w) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hN : IsNoetherianRing (X.presheaf.stalk (g w)) :=
    (isNoetherianRing_iff_ideal_fg _).2 fun I =>
      Ideal.FG.of_FG_map_of_faithfullyFlat (IsNoetherian.noetherian
        (Ideal.map (algebraMap (X.presheaf.stalk (g w)) (W.presheaf.stalk w)) I))
  have hmax := Algebra.FormallyUnramified.map_maximalIdeal (R := X.presheaf.stalk (g w))
    (S := W.presheaf.stalk w)
  have : Algebra.HasGoingDown (X.presheaf.stalk (g w)) (W.presheaf.stalk w) :=
    Algebra.HasGoingDown.of_flat
  have : (maximalIdeal (W.presheaf.stalk w)).LiesOver (maximalIdeal (X.presheaf.stalk (g w))) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap _ (W.presheaf.stalk w))).symm⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (maximalIdeal (X.presheaf.stalk (g w))) (maximalIdeal (W.presheaf.stalk w))
  rw [hmax, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
  have h2 : ringKrullDim (W.presheaf.stalk w) = ringKrullDim (X.presheaf.stalk (g w)) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h]
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h2
  exact_mod_cast h2

/-- A smooth morphism to a locally Noetherian scheme has locally Noetherian source. -/
lemma isLocallyNoetherian_affineSpace_pullback {V A B : Scheme.{u}} (u : V ⟶ A) [Smooth u]
    (v : B ⟶ A) [IsLocallyNoetherian B] (n : Type u) [Finite n] :
    IsLocallyNoetherian 𝔸(n; pullback u v) :=
  LocallyOfFiniteType.isLocallyNoetherian ((𝔸(n; pullback u v) ↘ _) ≫ pullback.snd u v)



end Helpers_lem_tzn1_log_smooth_boundary_codim_one
