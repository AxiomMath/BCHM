module
public import MMP.Attr
public import MMP.AlgebraicGeometry.IdealSheafFlat

/-!
# Ideal sheaves are determined by their pullback along a flat surjection

Let `p : X' ⟶ X` be a flat surjective morphism of schemes. For an ideal sheaf `𝓘 ⊆ 𝒪_X`, the
pullback `𝓘 𝒪_{X'}` (`AlgebraicGeometry.Scheme.IdealSheafData.comap`) is the ideal sheaf of the
closed subscheme `X' ×_X V(𝓘)`, and the pushforward of `𝓘 𝒪_{X'}` along `p` is `𝓘`
(`AlgebraicGeometry.Scheme.IdealSheafData.map_comap_of_flat_of_surjective`). Two ideal sheaves
`𝓘₁`, `𝓘₂` on `X` with `𝓘₁ 𝒪_{X'} = 𝓘₂ 𝒪_{X'}` are equal.

## Main results

* `IdealSheafData.eq_of_comap_eq_of_flat_of_surjective`: ideal sheaves whose pullbacks along a
  flat surjective morphism coincide are equal.

## Implementation notes

No noetherian hypotheses on `X` or `X'` are needed for
`IdealSheafData.eq_of_comap_eq_of_flat_of_surjective`: each stalk map of a flat morphism is a flat
local homomorphism of local rings, hence faithfully flat
(`Module.FaithfullyFlat.of_flat_of_isLocalHom`).
-/

open AlgebraicGeometry

namespace MMP.IdealSheafData

universe u

/-- Two ideal sheaves on `X` whose pullbacks along a flat surjective morphism `p : X' ⟶ X`
coincide are equal. -/
@[mmp "lem_tzn1_al_pushforward_exists_faithfully_flat"]
public theorem eq_of_comap_eq_of_flat_of_surjective {X X' : Scheme.{u}} (p : X' ⟶ X) [Flat p]
    [Surjective p] {I₁ I₂ : X.IdealSheafData} (h : I₁.comap p = I₂.comap p) : I₁ = I₂ := by
  rw [← I₁.map_comap_of_flat_of_surjective p, ← I₂.map_comap_of_flat_of_surjective p, h]

end MMP.IdealSheafData
