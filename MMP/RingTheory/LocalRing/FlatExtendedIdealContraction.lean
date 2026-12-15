module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import MMP.Attr

/-!
# Contraction of extended ideals along flat local homomorphisms

For a flat local homomorphism of local rings `A → A'`, the ring `A'` is faithfully flat over
`A`, so every ideal `𝔞` of `A` is the contraction of its extension `𝔞A'`, that is,
`𝔞A' ∩ A = 𝔞`.

## Main results

* `comap_map_eq_self_of_flat_of_isLocalHom`: for a flat local homomorphism `A → A'` of local
  rings, `(𝔞.map (algebraMap A A')).comap (algebraMap A A') = 𝔞` for every ideal `𝔞`.

## References

* [Stacks Project, Tag 00HR](https://stacks.math.columbia.edu/tag/00HR)
-/

namespace MMP

/-- If `A → A'` is a flat local homomorphism of local rings, then `𝔞A' ∩ A = 𝔞` for every
ideal `𝔞` of `A`. -/
@[mmp "lem_tzn1_or_lib_completion"]
public theorem comap_map_eq_self_of_flat_of_isLocalHom {A A' : Type*} [CommRing A]
    [CommRing A'] [IsLocalRing A] [IsLocalRing A'] [Algebra A A'] [Module.Flat A A']
    [IsLocalHom (algebraMap A A')] (𝔞 : Ideal A) :
    (𝔞.map (algebraMap A A')).comap (algebraMap A A') = 𝔞 := by
  have : Module.FaithfullyFlat A A' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact Ideal.comap_map_eq_self_of_faithfullyFlat 𝔞

end MMP
