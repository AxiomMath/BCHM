module

public import Mathlib.RingTheory.Valuation.Basic

/-!
# Pulling valuations back along a surjective ring map

For a ring map `f : R →+* S`, every valuation `v` of `S` pulls back to the valuation
`v ∘ f` of `R`. When `f` is surjective, `v` is recovered from `v ∘ f`, so pulling back along `f`
is injective. In algebraic geometry this is used with `f` the isomorphism of function fields
induced by a birational morphism: a valuation of one function field is then determined by the
valuation of the other that it induces.

## Main results

* `Valuation.comap_injective_of_surjective`: if `f` is surjective, then `v ↦ v.comap f` is
  injective.
-/

public section

namespace Valuation

variable {R S Γ₀ : Type*} [Ring R] [Ring S] [LinearOrderedCommMonoidWithZero Γ₀]

/-- Pulling valuations back along a surjective ring map is injective. -/
theorem comap_injective_of_surjective {f : R →+* S} (hf : Function.Surjective f) :
    Function.Injective fun v : Valuation S Γ₀ => v.comap f := by
  intro v w h
  ext x
  obtain ⟨y, rfl⟩ := hf x
  exact congrArg (fun u : Valuation R Γ₀ => u y) h

end Valuation
