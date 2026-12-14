module
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import MMP.Attr

/-!
# Flat local homomorphisms are faithfully flat

Every flat local homomorphism of local rings is faithfully flat. In particular, extension of
ideals along it is injective, and the homomorphism itself is injective.

## Main results

* `faithfullyFlat_and_injective_of_flat_of_isLocalHom`: a flat local homomorphism of local rings
  is faithfully flat, extension of ideals along it is injective, and it is injective.

## Implementation notes

For an algebra `B` over a ring `A`, the extension of an ideal `J` of `A` is
`Ideal.map (algebraMap A B) J`. Faithful flatness is `Module.FaithfullyFlat.of_flat_of_isLocalHom`,
injectivity of extension of ideals is `Ideal.map_injective_of_faithfullyFlat`, and injectivity of
`algebraMap A B` is `FaithfulSMul.algebraMap_injective`.
-/

namespace MMP

/-- A flat local homomorphism of local rings `A → B` is faithfully flat; extension of ideals
along it is injective; and `A → B` is injective. -/
@[mmp "lem_tsr_lib_flat_local_faithful"]
public theorem faithfullyFlat_and_injective_of_flat_of_isLocalHom
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [Module.Flat A B] [IsLocalHom (algebraMap A B)] :
    Module.FaithfullyFlat A B ∧
      (∀ J J' : Ideal A, J.map (algebraMap A B) = J'.map (algebraMap A B) → J = J') ∧
      Function.Injective (algebraMap A B) := by
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact ⟨this, fun _ _ h => Ideal.map_injective_of_faithfullyFlat h,
    FaithfulSMul.algebraMap_injective A B⟩

end MMP
