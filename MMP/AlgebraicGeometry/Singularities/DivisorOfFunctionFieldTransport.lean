module

public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Divisors of the function field along an isomorphism of function fields

Let `X` and `Y` be integral schemes over a field `k`. A rational map `φ : X ⤏ Y` over `k` induces
a ring map `θ : k(Y) → k(X)` at the generic points, and `θ` is `k`-linear. A divisor of the
function field `k(Y)`, transported along a `k`-linear isomorphism `k(Y) ≅ k(X)`, is a divisor of
`k(X)`. The valuation `ord_E` of a divisor `E` over `Y` is a divisor of `k(Y)`, so this applies to
it.

## Main results

* `MMP.Flips.RationalMap.map_algebraMap_of_compHom_eq`: the ring map `θ : k(Y) → k(X)` induced
  by a rational map `φ : X ⤏ Y` over `k` is `k`-linear.
* `MMP.Flips.ProperDivisorOver.isDivisorOfFunctionField`: the valuation `ord_E` of a divisor `E`
  over `X` is a divisor of `k(X)`.
* `MMP.Flips.IsDivisorOfFunctionField.comap_ringEquiv`: a divisor of `k(Y)`, transported along a
  `k`-linear isomorphism `k(Y) ≅ k(X)`, is a divisor of `k(X)`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.Flips

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  {sY : Y ⟶ Spec (.of k)} [IsIntegral X] [IsIntegral Y]

/-- The structure morphism of an integral `k`-scheme restricted to the generic point is `Spec`
of the structure map `k → k(X)`. -/
private theorem fromSpecStalk_genericPoint_comp (sX : X ⟶ Spec (.of k)) :
    letI := Mori.functionFieldAlgebra sX
    X.fromSpecStalk (genericPoint X) ≫ sX =
      Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)) := by
  have h1 := Scheme.toSpecΓ_naturality sX
  rw [← SpecMap_ΓSpecIso_hom] at h1
  have h2 : sX = X.toSpecΓ ≫ Spec.map sX.appTop ≫ Spec.map (Scheme.ΓSpecIso (.of k)).inv := by
    rw [← Category.assoc, ← h1, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
      Category.comp_id]
  conv_lhs => rw [h2]
  rw [← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp, ← Spec.map_comp]
  rfl

/-- The ring map `θ : k(Y) → k(X)` inducing, at the generic points, a rational map `φ : X ⤏ Y`
over `k` is `k`-linear. -/
theorem RationalMap.map_algebraMap_of_compHom_eq {φ : X.RationalMap Y}
    (hover : φ.compHom sY = sX.toRationalMap) (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField) (c : k) :
    letI := Mori.functionFieldAlgebra sX
    letI := Mori.functionFieldAlgebra sY
    θ (algebraMap k Y.functionField c) = algebraMap k X.functionField c := by
  letI := Mori.functionFieldAlgebra sX
  letI := Mori.functionFieldAlgebra sY
  have h : Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)) =
      Spec.map (CommRingCat.ofHom (θ.comp (algebraMap k Y.functionField))) := by
    rw [← fromSpecStalk_genericPoint_comp sX, ← RationalMap.fromFunctionField_hom, ← hover,
      RationalMap.fromFunctionField_compHom, ← hθ, Category.assoc,
      fromSpecStalk_genericPoint_comp sY, ← Spec.map_comp]
    rfl
  exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) c).symm

/-- The valuation `ord_E` of a divisor `E` over `X` is a divisor of the function field `k(X)`. -/
theorem ProperDivisorOver.isDivisorOfFunctionField (E : ProperDivisorOver k sX) :
    IsDivisorOfFunctionField k sX E.valuation := by
  obtain ⟨⟨Y, f, hY, hf, E⟩, hp⟩ := E
  haveI : IsIntegral Y := hY.isIntegral
  exact isDivisorOfFunctionField_valuation_mk f hY hf E

/-- A divisor `v` of the function field `k(Y)`, transported along a `k`-linear isomorphism
`e : k(Y) ≅ k(X)`, is a divisor of `k(X)`. -/
theorem IsDivisorOfFunctionField.comap_ringEquiv {v : Valuation Y.functionField ℤᵐ⁰}
    (hv : IsDivisorOfFunctionField k sY v) (e : Y.functionField ≃+* X.functionField)
    (he : letI := Mori.functionFieldAlgebra sX
      letI := Mori.functionFieldAlgebra sY
      ∀ c : k, e (algebraMap k Y.functionField c) = algebraMap k X.functionField c) :
    IsDivisorOfFunctionField k sX (v.comap (e.symm : X.functionField →+* Y.functionField)) := by
  letI := Mori.functionFieldAlgebra sX
  letI := Mori.functionFieldAlgebra sY
  obtain ⟨Z, sZ, hZ, P, e', rfl⟩ := hv
  haveI : IsIntegral Z := hZ.isIntegral
  letI := Mori.functionFieldAlgebra sZ
  let e₁ : X.functionField ≃ₐ[k] Y.functionField :=
    { e.symm with commutes' := fun c => e.symm_apply_eq.2 (he c).symm }
  let e₂ : X.functionField ≃ₐ[k] Z.functionField := e₁.trans e'
  refine ⟨Z, sZ, hZ, P, e₂, ?_⟩
  ext g
  rfl

end MMP.Flips
