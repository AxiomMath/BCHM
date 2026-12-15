module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.CompositeAux

/-!
Helpers of card `lem_tzn1_al_equivariant_pullback_base_change_smooth`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_al_equivariant_pullback_base_change_smooth` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_al_equivariant_pullback_base_change_smooth

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




/-- The relative normalization of a base change of `j` along a smooth morphism `m` is the base
change of the relative normalization of `j`. -/
theorem exists_iso_normalization_pullback_of_isPullback
    {X P P' X' : Scheme.{u}} (j : X ⟶ P) (m : P' ⟶ P) [Smooth m] (j' : X' ⟶ P') (r : X' ⟶ X)
    [QuasiCompact j] [QuasiSeparated j] [QuasiCompact j'] [QuasiSeparated j']
    (hj : IsPullback r j' j m) :
    ∃ E : j'.normalization ≅ pullback j.fromNormalization m,
      E.hom ≫ pullback.snd _ _ = j'.fromNormalization := by
  haveI : QuasiCompact (pullback.snd j m) := inferInstance
  haveI : QuasiSeparated (pullback.snd j m) :=
    MorphismProperty.of_isPullback (P := @QuasiSeparated) (IsPullback.of_hasPullback j m) ‹_›
  let i : X' ≅ pullback j m := hj.isoPullback
  have hi : i.hom ≫ pullback.snd j m = j' := hj.isoPullback_hom_snd
  obtain ⟨e1, he1⟩ :=
    Helpers_lem_tzn1_base_change_composite.exists_iso_normalization_of_iso i (pullback.snd j m)
      j' hi
  refine ⟨e1 ≪≫ asIso (Scheme.Hom.normalizationPullback j m), ?_⟩
  simp only [Iso.trans_hom, asIso_hom, Category.assoc]
  rw [Scheme.Hom.normalizationPullback_snd, he1]

end Helpers_lem_tzn1_al_equivariant_pullback_base_change_smooth
