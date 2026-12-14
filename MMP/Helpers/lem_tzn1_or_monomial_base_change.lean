module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_or_monomial_base_change`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_monomial_base_change` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_monomial_base_change

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry






/-- Generators that differ by units span the same ideal. -/
theorem span_image_eq_of_unit {R : Type*} [CommRing R] {ι₁ ι₂ : Type*} (S : Finset ι₁)
    (j : ι₁ → ι₂) (x : ι₁ → R) (y : ι₂ → R) (e : ι₁ → Rˣ)
    (h : ∀ q, x q = ↑(e q) * y (j q)) [DecidableEq ι₂] :
    Ideal.span (x '' (S : Set ι₁)) = Ideal.span (y '' ((S.image j : Finset ι₂) : Set ι₂)) := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨q, hq, rfl⟩
    rw [h q]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j q, by simpa using ⟨q, hq, rfl⟩, rfl⟩)
  · rintro _ ⟨q', hq', rfl⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
    have : y (j q) = ↑(e q)⁻¹ * x q := by
      rw [h q, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨q, hq, rfl⟩)

end Helpers_lem_tzn1_or_monomial_base_change
