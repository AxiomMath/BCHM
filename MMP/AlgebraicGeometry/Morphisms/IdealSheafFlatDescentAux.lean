module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.IdealSheafComap

/-!
Equality of ideals descends along flat local maps, used for flat descent of ideal sheaves.
Used in `MMP/AlgebraicGeometry/Morphisms/IdealSheafFlatDescent.lean`.
-/

@[expose] public section

namespace MMP.SmoothPullbackCartierOrder

universe u



/-- A flat local ring homomorphism is injective on ideals after extension. -/
theorem eq_of_map_eq_of_flat {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] (ψ : R →+* S) [IsLocalHom ψ] (hψ : ψ.Flat) {I J : Ideal R}
    (h : I.map ψ = J.map ψ) : I = J := by
  letI := ψ.toAlgebra
  haveI : Module.Flat R S := hψ
  haveI : Module.FaithfullyFlat R S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have h1 := Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) I
  have h2 := Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) J
  rw [← h1, ← h2]
  exact congrArg _ h

end MMP.SmoothPullbackCartierOrder
