module
public import Mathlib
public import MMP.Attr

/-!
# Algebraicity of function fields under integral surjective morphisms

Let `τ : Y ⟶ Z` be a surjective morphism of integral schemes, with generic points `η_Y` of `Y` and
`η_Z` of `Z`. Then `τ(η_Y) = η_Z`, and the stalk map of `τ` at `η_Y` gives an extension of
function fields `τ^* : R(Z) → R(Y)`. When `τ` is integral, `R(Y)` is algebraic over `R(Z)`: for an
affine open `Spec A ⊆ Z` containing `η_Z`, its preimage `τ⁻¹(Spec A)` is an affine open `Spec B`
with `A → B` an injective integral ring map, and `R(Y) = Frac B` is algebraic over
`R(Z) = Frac A`.

## Main results

* `isAlgebraic_functionField_of_isIntegralHom`: for `τ : Y ⟶ Z` an integral surjective morphism
  of integral schemes, `R(Y)` is algebraic over `τ^* R(Z)`.

## Implementation notes

`isAlgebraic_functionField_of_isIntegralHom` holds for integral morphisms of arbitrary integral
schemes, with no base field. Every finite morphism is integral
(`AlgebraicGeometry.IsFinite.instIsIntegralHom`), so `isAlgebraic_functionField_of_isIntegralHom`
applies to every finite surjective morphism.

The extension `τ^* : R(Z) → R(Y)` is the composite of the specialization map of stalks of `Z` from
`η_Z` to `τ(η_Y)` with the stalk map of `τ` at `η_Y`. The specialization `τ(η_Y) ⤳ η_Z` follows
from surjectivity: if `τ(y) = η_Z`, then `η_Y ⤳ y` gives `τ(η_Y) ⤳ τ(y)`.
-/

open AlgebraicGeometry CategoryTheory

namespace MMP

/-- **Function fields under an integral surjective morphism.** For an integral surjective morphism
`τ : Y ⟶ Z` of integral schemes, the function field `R(Y)` is algebraic over `R(Z)`, for the
extension `τ^* : R(Z) → R(Y)` given by the stalk map of `τ` at the generic point of `Y`. -/
@[mmp "lem_iit_finite_function_field"]
public theorem isAlgebraic_functionField_of_isIntegralHom {Y Z : Scheme} [IsIntegral Y]
    [IsIntegral Z] (τ : Y ⟶ Z) [IsIntegralHom τ] [Surjective τ] :
    letI : Algebra Z.functionField Y.functionField :=
      (Z.presheaf.stalkSpecializes (by
        obtain ⟨y, hy⟩ := τ.surjective (genericPoint Z)
        exact hy ▸ (genericPoint_specializes y).map τ.continuous) ≫
        τ.stalkMap (genericPoint Y)).hom.toAlgebra
    Algebra.IsAlgebraic Z.functionField Y.functionField := by
  obtain ⟨y, hy⟩ := τ.surjective (genericPoint Z)
  have hspec : τ (genericPoint Y) ⤳ genericPoint Z :=
    hy ▸ (genericPoint_specializes y).map τ.continuous
  letI alg : Algebra Z.functionField Y.functionField :=
    (Z.presheaf.stalkSpecializes hspec ≫ τ.stalkMap (genericPoint Y)).hom.toAlgebra
  change @Algebra.IsAlgebraic _ _ _ _ alg
  obtain ⟨U, hU, hηU, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens)
    (show genericPoint Z ∈ (⊤ : Z.Opens) from trivial)
  have hτηU : τ (genericPoint Y) ∈ U := hspec.mem_open U.isOpen hηU
  have hW : IsAffineOpen (τ ⁻¹ᵁ U) := IsAffineHom.isAffine_preimage U hU
  haveI : Nonempty U := ⟨⟨_, hηU⟩⟩
  haveI : Nonempty (τ ⁻¹ᵁ U) := ⟨⟨genericPoint Y, hτηU⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen Y _ hW
  have hcomm : ∀ a : Γ(Z, U), algebraMap Z.functionField Y.functionField
      (Z.germToFunctionField U a) = Y.germToFunctionField (τ ⁻¹ᵁ U) (τ.app U a) := by
    intro a
    have h3 : Z.presheaf.germ U (genericPoint Z) hηU ≫
        (Z.presheaf.stalkSpecializes hspec ≫ τ.stalkMap (genericPoint Y)) =
        τ.app U ≫ Y.presheaf.germ (τ ⁻¹ᵁ U) (genericPoint Y) hτηU := by
      rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]
    exact congrArg (fun f => CommRingCat.Hom.hom f a) h3
  have key : ∀ b : Γ(Y, τ ⁻¹ᵁ U),
      IsAlgebraic Z.functionField (algebraMap Γ(Y, τ ⁻¹ᵁ U) Y.functionField b) := by
    intro b
    obtain ⟨p, hp, hp0⟩ := (IsIntegralHom.isIntegral_app τ U hU) b
    refine IsIntegral.isAlgebraic ⟨p.map (Z.germToFunctionField U).hom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap Z.functionField Y.functionField).comp
        (Z.germToFunctionField U).hom =
        (Y.germToFunctionField (τ ⁻¹ᵁ U)).hom.comp (τ.app U).hom := RingHom.ext hcomm
    rw [hc]
    have := Polynomial.hom_eval₂ p (τ.app U).hom (Y.germToFunctionField (τ ⁻¹ᵁ U)).hom b
    rw [hp0, map_zero] at this
    exact this.symm
  refine ⟨fun x => ?_⟩
  obtain ⟨b, s, hs, rfl⟩ := IsFractionRing.div_surjective Γ(Y, τ ⁻¹ᵁ U) x
  rw [div_eq_mul_inv]
  exact (key b).mul (key s).inv

end MMP
