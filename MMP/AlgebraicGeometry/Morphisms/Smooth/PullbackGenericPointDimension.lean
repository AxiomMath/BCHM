module
public import MMP.AlgebraicGeometry.Morphisms.Smooth.PullbackGenericPointMaximalIdeal

/-!
# Dimension of local rings at generic points of components of a smooth pullback

For a smooth morphism of schemes `h : X ⟶ Y` with `Y` locally noetherian, an irreducible closed
subset `Z ⊆ Y` with generic point `η`, and an irreducible component `Z'` of `h⁻¹(Z)` with generic
point `ζ`, the local rings satisfy `dim 𝒪_{X,ζ} = dim 𝒪_{Y,η}`.

The morphism `h` maps `ζ` to `η` and induces a flat local homomorphism of noetherian local rings
`𝒪_{Y,η} → 𝒪_{X,ζ}` whose closed fibre `𝒪_{X,ζ} ⧸ 𝔪_η 𝒪_{X,ζ}` is a field, since
`𝔪_ζ = 𝔪_η 𝒪_{X,ζ}`. The dimension formula for flat local homomorphisms of noetherian local
rings, `dim 𝒪_{X,ζ} = dim 𝒪_{Y,η} + dim (𝒪_{X,ζ} ⧸ 𝔪_η 𝒪_{X,ζ})`, gives the equality.

## Main results

* `Smooth.ringKrullDim_stalk_eq_of_isGenericPoint_of_maximal`: for `ζ` the generic point of an
  irreducible component of `h⁻¹(Z)`, `dim 𝒪_{X,ζ} = dim 𝒪_{Y,η}`.

## Implementation notes

* `Smooth.ringKrullDim_stalk_eq_of_isGenericPoint_of_maximal` assumes only that `h` is smooth and
  `Y` is locally noetherian; `X` is then locally noetherian, as `h` is locally of finite type.
* The subset `Z ⊆ Y` is given by its generic point `η`, so `Z = closure {η}`, and an irreducible
  component of `h⁻¹(Z)` is stated as a maximal irreducible subset of `h⁻¹(Z)`.
* Dimensions are Krull dimensions `ringKrullDim` of the stalks.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Dimension at the generic point of a component of a smooth pullback.**
Let `h : X ⟶ Y` be smooth with `Y` locally noetherian, `Z ⊆ Y` with generic point `η`, and `Z'`
an irreducible component of `h⁻¹(Z)` with generic point `ζ`. Then `dim 𝒪_{X,ζ} = dim 𝒪_{Y,η}`. -/
@[mmp "lem_tsr_ak_smooth_pullback_dimension"]
public theorem Smooth.ringKrullDim_stalk_eq_of_isGenericPoint_of_maximal
    {X Y : Scheme.{u}} (h : X ⟶ Y) [Smooth h] [IsLocallyNoetherian Y] {Z : Set Y} {η : Y}
    (hη : IsGenericPoint η Z) {Z' : Set X}
    (hZ' : Maximal (fun W => IsIrreducible W ∧ W ⊆ h.base ⁻¹' Z) Z') {ζ : X}
    (hζ : IsGenericPoint ζ Z') :
    ringKrullDim (X.presheaf.stalk ζ) = ringKrullDim (Y.presheaf.stalk η) := by
  have hηζ : h.base ζ = η := Flat.apply_eq_of_isGenericPoint_of_maximal h hη hZ' hζ
  have hmap := Smooth.map_maximalIdeal_stalkMap_eq_of_isGenericPoint_of_maximal h hη hZ' hζ
  subst hηζ
  algebraize [(h.stalkMap ζ).hom]
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (h.base ζ)) (X.presheaf.stalk ζ)) :=
    inferInstanceAs <| IsLocalHom (h.stalkMap ζ).hom
  have : Module.Flat (Y.presheaf.stalk (h.base ζ)) (X.presheaf.stalk ζ) := by
    rw [← RingHom.flat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
    exact Flat.stalkMap h ζ
  have hmin : IsLocalRing.maximalIdeal (X.presheaf.stalk ζ) ∈
      ((IsLocalRing.maximalIdeal (Y.presheaf.stalk (h.base ζ))).map
        (algebraMap (Y.presheaf.stalk (h.base ζ)) (X.presheaf.stalk ζ))).minimalPrimes := by
    have hmap' : (IsLocalRing.maximalIdeal (Y.presheaf.stalk (h.base ζ))).map
        (algebraMap (Y.presheaf.stalk (h.base ζ)) (X.presheaf.stalk ζ)) =
        IsLocalRing.maximalIdeal (X.presheaf.stalk ζ) := hmap
    rw [hmap']
    exact ⟨⟨inferInstance, le_rfl⟩, fun Q hQ _ => hQ.2⟩
  have : Algebra.HasGoingDown (Y.presheaf.stalk (h.base ζ)) (X.presheaf.stalk ζ) :=
    Algebra.HasGoingDown.of_flat
  have : (IsLocalRing.maximalIdeal (X.presheaf.stalk ζ)).LiesOver
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (h.base ζ))) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap _ _)).symm⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian h
  have : IsNoetherianRing (X.presheaf.stalk ζ) := inferInstance
  have : IsNoetherianRing (Y.presheaf.stalk (h.base ζ)) := inferInstance
  have h1 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (IsLocalRing.maximalIdeal (Y.presheaf.stalk (h.base ζ)))
    (IsLocalRing.maximalIdeal (X.presheaf.stalk ζ))
  have h0 : ((IsLocalRing.maximalIdeal (X.presheaf.stalk ζ)).map
      (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal (Y.presheaf.stalk (h.base ζ))).map
        (algebraMap _ _)))).height = 0 := by
    have hp : ((IsLocalRing.maximalIdeal (X.presheaf.stalk ζ)).map
        (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal (Y.presheaf.stalk (h.base ζ))).map
          (algebraMap _ _)))).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker]; exact hmin.1.2)
    rw [Ideal.height_eq_zero_iff]
    have hmin' := hmin
    rw [Ideal.minimalPrimes_eq_comap] at hmin'
    obtain ⟨q, hq, hqe⟩ := hmin'
    rw [← hqe, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    exact hq
  rw [h0, add_zero] at h1
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h1]

end MMP
