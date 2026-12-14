module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.IdealSheafComap

/-!
Helpers of card `lem_tzn1_cb_monomial_center_derivations_etale_descent`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_cb_monomial_center_derivations_etale_descent` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_cb_monomial_center_derivations_etale_descent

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

end Helpers_lem_tzn1_cb_monomial_center_derivations_etale_descent
