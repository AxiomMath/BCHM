module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Singularities.Basic

/-!
Helpers of card `lem_bfd_field_extension_prime_image`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bfd_field_extension_prime_image` is a card.
-/

@[expose] public section

namespace Helpers_lem_bfd_field_extension_prime_image

universe u

open CategoryTheory Limits AlgebraicGeometry




theorem lt_of_le_of_ne_scheme {X : Scheme.{u}} {x y : X} (h : x ≤ y) (hne : x ≠ y) :
    x < y :=
  lt_of_le_not_ge h fun h' => hne
    ((Scheme.le_iff_specializes.mp h').antisymm (Scheme.le_iff_specializes.mp h)).eq

/-- Incomparability for an integral morphism of schemes: two points in the same fibre, one a
generization of the other, coincide. -/
theorem eq_of_specializes_of_apply_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f]
    {a b : X} (h : b ⤳ a) (hf : f a = f b) : a = b := by
  obtain ⟨U, hU, hfa, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (U := ⊤)
    (x := f a) trivial
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := IsAffineHom.isAffine_preimage U hU
  have ha : a ∈ f ⁻¹ᵁ U := hfa
  have hb : b ∈ f ⁻¹ᵁ U := show f b ∈ U from hf ▸ hfa
  obtain ⟨a', ha'⟩ : a ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact ha
  obtain ⟨b', hb'⟩ : b ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hb
  haveI := hV.isOpenImmersion_fromSpec
  haveI := hU.isOpenImmersion_fromSpec
  have hspec : b' ⤳ a' := by
    rw [← hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff, ha', hb']
    exact h
  have hint : (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.IsIntegral := by
    rw [Scheme.Hom.appLE_eq_app]
    exact f.isIntegral_app U hU
  have hcomm : ∀ x, hU.fromSpec ((Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)) x) = f (hV.fromSpec x) :=
    fun x => by
      rw [← Scheme.Hom.comp_apply, IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl,
        Scheme.Hom.comp_apply]
  have hmap : (Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)) a' =
      (Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)) b' := by
    apply hU.fromSpec.isOpenEmbedding.injective
    rw [hcomm, hcomm, ha', hb', hf]
  letI := (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  haveI : Algebra.IsIntegral _ _ := ⟨hint⟩
  haveI : b'.asIdeal.IsPrime := b'.isPrime
  have hle : b'.asIdeal ≤ a'.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr hspec
  have heq : b' = a' := by
    refine PrimeSpectrum.ext (hle.eq_of_not_lt fun hlt => ?_)
    have := Ideal.IsIntegral.comap_lt_comap (R := Γ(Y, U)) hlt
    exact this.ne (congrArg PrimeSpectrum.asIdeal hmap).symm
  rw [← ha', ← hb', heq]

end Helpers_lem_bfd_field_extension_prime_image
