module

public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompHomIso

/-!
# Closed subvarieties, stalk maps at generic points, and maps over a base

A closed immersion `j : S ⟶ X` into a variety `X` over a field `k` is separated, of finite type
and quasi-compact, so an integral `S` is a variety over `k` through `j ≫ s_X`, and a normal
variety when `S` is normal.

Let `g : T ⟶ S` be a dominant morphism of integral schemes and `j_S : S ⟶ X` a morphism. The
stalk map of `j_S` at the generic point `η_S` lands in `𝒪_{S, η_S} = k(S)`, and on its image the
extension of function fields `g^* : k(S) → k(T)` is the stalk map of `g ≫ j_S` at `η_T`, which
lands in `𝒪_{T, η_T} = k(T)`.

A rational map `φ : X ⤏ Y` over a base `T` is a map over any `Z` receiving a morphism
`h : T ⟶ Z`, for the structure morphisms composed with `h`.

## Main results

* `MMP.Mori.IsNormalVariety.comp_isClosedImmersion`: a normal integral closed subscheme of a
  normal variety is a normal variety.
* `AlgebraicGeometry.functionFieldMap_stalkMap_genericPoint`: `g^*` on the image of the stalk map
  of `j_S` at `η_S` is the stalk map of `g ≫ j_S` at `η_T`.
* `AlgebraicGeometry.Scheme.Hom.stalkMap_stalkSpecializes_congr`: stalk maps of equal morphisms
  agree after specialisation.
* `MMP.Flips.RationalMap.IsOver.comp_right`: a map over `T` is a map over `Z` for `T ⟶ Z`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

/-- A closed immersion from a normal integral scheme into a normal variety exhibits it as a
normal variety. -/
theorem IsNormalVariety.comp_isClosedImmersion {k : Type u} [Field k] {X S : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {j : S ⟶ X} [IsClosedImmersion j]
    [IsIntegral S] [IsNormal S] : IsNormalVariety k (j ≫ sX) := by
  have := hX.1.toIsSeparated
  have := hX.1.toLocallyOfFiniteType
  have := hX.1.toQuasiCompact
  exact ⟨(isVariety_iff k (j ≫ sX)).mpr ⟨inferInstance, inferInstance, inferInstance,
    inferInstance⟩, inferInstance⟩

end MMP.Mori

namespace AlgebraicGeometry

open MMP.Mori

/-- For the algebra structure of the function field over the stalk at the generic point,
`algebraMap` is the identity. -/
private theorem algebraMap_stalk_genericPoint_apply {S : Scheme.{u}} [IsIntegral S]
    (b : S.presheaf.stalk (genericPoint S)) :
    (@algebraMap (S.presheaf.stalk (genericPoint S)) S.functionField _ _
      (stalkFunctionFieldAlgebra (X := S) (genericPoint S))) b = b := by
  change (S.presheaf.stalkSpecializes _).hom b = b
  simp

/-- Pulling back along `f` the image of a stalk element at `x` in `k(X)` agrees with first
specializing it to `f y` and then applying `f^♯` at `y`. -/
private theorem functionFieldMap_algebraMap_stalkSpecializes {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : Y ⟶ X) [IsDominant f] {x : X} {y : Y}
    (hsp : f y ⤳ x) (r : X.presheaf.stalk x) :
    functionFieldMap f (algebraMap _ X.functionField r) =
      algebraMap _ Y.functionField
        ((f.stalkMap y).hom ((X.presheaf.stalkSpecializes hsp).hom r)) := by
  rw [← functionFieldMap_algebraMap_stalk, algebraMap_stalkSpecializes]

/-- The extension of function fields `g^*` of a dominant morphism `g : T ⟶ S`, applied to the
image of a stalk element under the stalk map of `j_S` at the generic point of `S`, is the stalk
map of `g ≫ j_S` at the generic point of `T` applied to its specialization. -/
theorem functionFieldMap_stalkMap_genericPoint {X S T : Scheme.{u}} [IsIntegral S]
    [IsIntegral T] (g : T ⟶ S) [IsDominant g] (jS : S ⟶ X)
    (hs : (g ≫ jS) (genericPoint T) ⤳ jS (genericPoint S))
    (a : X.presheaf.stalk (jS (genericPoint S))) :
    functionFieldMap g ((jS.stalkMap (genericPoint S)).hom a) =
      ((g ≫ jS).stalkMap (genericPoint T)).hom ((X.presheaf.stalkSpecializes hs).hom a) := by
  have hx : g (genericPoint T) ⤳ genericPoint S := by rw [map_genericPoint_of_isDominant g]
  have h1 := functionFieldMap_algebraMap_stalkSpecializes g hx
    ((jS.stalkMap (genericPoint S)).hom a)
  rw [algebraMap_stalk_genericPoint_apply, algebraMap_stalk_genericPoint_apply] at h1
  have h2 := congrArg (fun m => m.hom a)
    (Scheme.Hom.stalkSpecializes_stalkMap jS (g (genericPoint T)) (genericPoint S) hx)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  rw [h1, Scheme.Hom.stalkMap_comp]
  change _ = (g.stalkMap (genericPoint T)).hom ((jS.stalkMap (g (genericPoint T))).hom _)
  rw [← h2]
  rfl

/-- Stalk maps at a point of equal morphisms agree after specialization to a common point. -/
theorem Scheme.Hom.stalkMap_stalkSpecializes_congr {T X : Scheme.{u}} {m m' : T ⟶ X}
    (hm : m = m') (t : T) {z : X} (h1 : m t ⤳ z) (h2 : m' t ⤳ z) (a : X.presheaf.stalk z) :
    (m.stalkMap t).hom ((X.presheaf.stalkSpecializes h1).hom a) =
      (m'.stalkMap t).hom ((X.presheaf.stalkSpecializes h2).hom a) := by
  subst hm; rfl

end AlgebraicGeometry

namespace MMP.Flips.RationalMap

/-- A rational map over `T` is a map over `Z` for the structure morphisms composed with
`h : T ⟶ Z`. -/
theorem IsOver.comp_right {X Y T Z : Scheme.{u}} {g : X ⟶ T} {πY : Y ⟶ T}
    {φ : X.RationalMap Y} (hφ : IsOver g πY φ) (h : T ⟶ Z) : IsOver (g ≫ h) (πY ≫ h) φ := by
  unfold IsOver at hφ ⊢
  rw [← Scheme.RationalMap.compHom_compHom, hφ, Scheme.Hom.toRationalMap_comp]

end MMP.Flips.RationalMap
