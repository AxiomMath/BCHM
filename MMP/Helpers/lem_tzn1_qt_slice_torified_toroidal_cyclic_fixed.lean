module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_slice_torified_toroidal_cyclic_fixed`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_slice_torified_toroidal_cyclic_fixed` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_slice_torified_toroidal_cyclic_fixed

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

  AlgebraicGeometry




/-- The additive characters of a finite abelian group into a field form a finite set. -/
theorem finite_addChar_of_finite {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    [Finite M] : Finite (AddChar M k) := by
  have hli : LinearIndependent k (fun ψ : AddChar M k => (ψ : M → k)) :=
    (linearIndependent_monoidHom (Multiplicative M) k).comp
      (fun ψ : AddChar M k => (AddChar.toMonoidHomEquiv ψ)) AddChar.toMonoidHomEquiv.injective
  exact hli.finite


/-- A finite subgroup of the units of a field has enough roots of unity of order its exponent. -/
theorem hasEnoughRootsOfUnity_of_injective {k : Type*} [Field k] {G : Type*}
    [CommGroup G] [Finite G] (f : G →* kˣ) (hf : Function.Injective f) :
    HasEnoughRootsOfUnity k (Monoid.exponent G) := by
  haveI : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  refine ⟨?_, rootsOfUnity.isCyclic k _⟩
  let S : Subgroup kˣ := f.range
  haveI : Finite S := Finite.of_surjective _ f.rangeRestrict_surjective
  haveI : IsCyclic S := inferInstance
  have e : Monoid.exponent G = Nat.card S := by
    rw [← IsCyclic.exponent_eq_card]
    exact Monoid.exponent_eq_of_mulEquiv (MonoidHom.ofInjective hf)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := S)
  have ho : orderOf g = Nat.card S := orderOf_eq_card_of_forall_mem_zpowers hg
  refine ⟨((g : kˣ) : k), ?_⟩
  rw [e, ← ho]
  have : IsPrimitiveRoot (g : kˣ) (orderOf g) := by
    rw [← Subgroup.orderOf_coe g]
    exact IsPrimitiveRoot.orderOf _
  exact IsPrimitiveRoot.coe_units_iff.mpr this

/-- A finite abelian group embedded in the units of a field has enough roots of unity of order
its exponent. -/
theorem hasEnoughRootsOfUnity_of_addInjective {k : Type*} [Field k] {M : Type*}
    [AddCommGroup M] [Finite M] (f : M →+ Additive kˣ) (hf : Function.Injective f) :
    HasEnoughRootsOfUnity k (AddMonoid.exponent M) :=
  hasEnoughRootsOfUnity_of_injective
    ({ toFun := fun m => Additive.toMul (f (Multiplicative.toAdd m))
       map_one' := by simp
       map_mul' := fun a b => by simp } : Multiplicative M →* kˣ)
    (fun a b hab => by
      have := hf (Additive.toMul.injective hab)
      exact Multiplicative.toAdd.injective this)


end Helpers_lem_tzn1_qt_slice_torified_toroidal_cyclic_fixed
