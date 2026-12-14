module

public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap

/-!
# Cancelling a morphism over its biregular locus

Let `g : Y ⟶ Z` be a morphism of schemes and `V ⊆ Z` its biregular locus, the largest open over
which `g` is an isomorphism. A morphism `W ⟶ Y` whose composite with `g` lands in `V` factors
through `g⁻¹(V)`, and `g⁻¹(V) ⟶ V` is an isomorphism. Hence two morphisms `a, b : W ⟶ Y` with
`a ≫ g = b ≫ g`, landing in `V`, are equal: `g` is a monomorphism over `V`.

## Main results

* `MMP.Mori.eq_of_comp_eq_of_mem_biregularLocus`: two morphisms with the same composite with `g`,
  landing over the biregular locus of `g`, are equal.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

/-- Two morphisms with the same composite with `g`, both landing over the biregular locus of `g`,
are equal. -/
theorem eq_of_comp_eq_of_mem_biregularLocus {W Y Z : Scheme.{u}} (g : Y ⟶ Z)
    {a b : W ⟶ Y} {h : W ⟶ Z} (ha : a ≫ g = h) (hb : b ≫ g = h)
    (hh : ∀ w, h w ∈ biregularLocus g) : a = b := by
  have : IsIso (g ∣_ biregularLocus g) := isBiregular_biregularLocus g
  have hr {c : W ⟶ Y} (hc : c ≫ g = h) :
      Set.range c ⊆ Set.range (g ⁻¹ᵁ biregularLocus g).ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    simpa [← hc] using hh w
  rw [← IsOpenImmersion.lift_fac _ a (hr ha), ← IsOpenImmersion.lift_fac _ b (hr hb)]
  congr 1
  rw [← cancel_mono (g ∣_ biregularLocus g ≫ (biregularLocus g).ι), morphismRestrict_ι,
    IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac_assoc, ha, hb]

end MMP.Mori
