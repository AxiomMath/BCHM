module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
public import MMP.AlgebraicGeometry.IdealSheafFlat

/-!
# Torus stability descends along equivariant faithfully flat morphisms

Let a monoid scheme `T` over a base `S` act on `S`-schemes `X̃` and `V`, and let `c : X̃ → V` be a
`T`-equivariant surjective flat morphism. If `L ⊆ 𝒪_V` is an ideal sheaf whose extension
`L 𝒪_{X̃}` is `T`-stable, then `L` is `T`-stable.

Writing `act`, `pr : T × V → V` for the action and the projection, and `γ = id_T × c`, which is
a base change of `c` and hence surjective and flat, equivariance gives `act_V ∘ γ = c ∘ act_{X̃}`
and `pr_V ∘ γ = c ∘ pr_{X̃}`. Hence the extensions of `act_V^* L · 𝒪` and `pr_V^* L · 𝒪` along `γ`
agree, and two ideal sheaves with the same extension along a surjective flat morphism are equal.

## Main results

* `comap_smul_eq_comap_snd_of_comap_flat_surjective`: an ideal sheaf whose extension along an
  equivariant surjective flat morphism is stable is itself stable.

## Implementation notes

* The action of `T` on an object `X` of `Over S` is a `CategoryTheory.ModObj T X` structure,
  `act` is `ModObj.smul`, `pr` is `SemiCartesianMonoidalCategory.snd`, and `T`-stability of an
  ideal sheaf `𝒥` is `𝒥.comap act = 𝒥.comap pr`. Equivariance of `c` is `act ≫ c = (T ◁ c) ≫ act`.
* The statement is proved in greater generality than in [ATW20], where `T` is a split torus over
  the ground field, `c` is surjective étale, the schemes are log smooth with boundary-preserving
  actions, and `L` is coherent: here the acting object is any monoid object of `Over S` for any
  base scheme `S`, `c` is only assumed flat, and none of the other hypotheses is imposed.

## References

* [ATW20] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization
  of ideals*, arXiv:2003.03659.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

/-- **Stability descends along equivariant surjective flat morphisms.** Let a monoid object `T`
of `Over S` act on `X` and `Y`, and let `c : X ⟶ Y` be a `T`-equivariant morphism whose
underlying morphism of schemes is flat and surjective. If `L` is an ideal sheaf on `Y` whose
extension `L 𝒪_X` is `T`-stable, `act_X^*(L 𝒪_X) · 𝒪 = pr_X^*(L 𝒪_X) · 𝒪`, then `L` is
`T`-stable, `act_Y^* L · 𝒪 = pr_Y^* L · 𝒪`. -/
@[mmp "lem_tzn1_al_descent_stable"]
public theorem comap_smul_eq_comap_snd_of_comap_flat_surjective {S : Scheme.{u}}
    (T : Over S) [MonObj T] {X Y : Over S} [ModObj T X] [ModObj T Y] (c : X ⟶ Y)
    (hc : ModObj.smul (M := T) (X := X) ≫ c = (T ◁ c) ≫ ModObj.smul (M := T) (X := Y))
    [Flat c.left] [Surjective c.left] (L : Y.left.IdealSheafData)
    (hL : (L.comap c.left).comap (ModObj.smul (M := T) (X := X)).left =
      (L.comap c.left).comap (snd T X).left) :
    L.comap (ModObj.smul (M := T) (X := Y)).left = L.comap (snd T Y).left := by
  have hpb := Helpers_lem_tzn1_qt_normalized_blowup_action.isPullback_whiskerLeft_left_aux T c
  haveI : Flat (T ◁ c).left := MorphismProperty.of_isPullback (P := @Flat) hpb.flip inferInstance
  haveI : Surjective (T ◁ c).left :=
    MorphismProperty.of_isPullback (P := @Surjective) hpb.flip inferInstance
  have h1 : (T ◁ c).left ≫ (ModObj.smul (M := T) (X := Y)).left =
      (ModObj.smul (M := T) (X := X)).left ≫ c.left := by
    have := congrArg Over.Hom.left hc
    simpa using this.symm
  have h2 : (T ◁ c).left ≫ (snd T Y).left = (snd T X).left ≫ c.left :=
    congrArg Over.Hom.left (whiskerLeft_snd T c)
  rw [← (L.comap (ModObj.smul (M := T) (X := Y)).left).map_comap_of_flat_of_surjective
      (T ◁ c).left,
    ← (L.comap (snd T Y).left).map_comap_of_flat_of_surjective (T ◁ c).left,
    ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h1, h2,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hL]

end MMP

end
