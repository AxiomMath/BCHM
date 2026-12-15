module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr

/-!
# Points of a fibre product over a given pair of points

Let `f : Y ⟶ S` and `g : Z ⟶ S` be morphisms of schemes, and let `y ∈ Y`, `z ∈ Z` be points
with the same image `s ∈ S`. The points of the fibre product `Y ×_S Z` lying over `y` (under the
first projection) and over `z` (under the second projection) correspond bijectively to the prime
ideals of `κ(y) ⊗_{κ(s)} κ(z)`.

## Main definitions

* `pullbackFiberEquivPrimeSpectrumTensor`: for a triple `T = (y, z, s)` with `f y = s = g z`,
  the bijection between the points of `pullback f g` over `y` and `z` and
  `PrimeSpectrum T.tensor`.

## Implementation notes

A pair of points with a common image `s` is encoded as a
`AlgebraicGeometry.Scheme.Pullback.Triplet f g`, and the ring `κ(y) ⊗_{κ(s)} κ(z)` is
`AlgebraicGeometry.Scheme.Pullback.Triplet.tensor`, the pushout in commutative rings of the two
residue field maps `κ(s) ⟶ κ(y)` and `κ(s) ⟶ κ(z)`, i.e. their tensor product. The bijection is
the restriction of `AlgebraicGeometry.Scheme.Pullback.carrierEquiv` to one summand.

## References

* [Stacks Project, Tag 01JT](https://stacks.math.columbia.edu/tag/01JT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Scheme.Pullback

universe u

namespace MMP

/-- **Points of a fibre product.** Given `f : Y ⟶ S`, `g : Z ⟶ S` and a triple `T` of points
`y ∈ Y`, `z ∈ Z`, `s ∈ S` with `f y = s = g z`, the points of `Y ×_S Z` mapping to `y` and to `z`
correspond bijectively to the prime ideals of `κ(y) ⊗_{κ(s)} κ(z)`. -/
@[mmp "lem_tsr_lib_fibre_product_points"]
public noncomputable def pullbackFiberEquivPrimeSpectrumTensor {Y Z S : Scheme.{u}} {f : Y ⟶ S}
    {g : Z ⟶ S} (T : Triplet f g) :
    {t : ↑(pullback f g) // pullback.fst f g t = T.x ∧ pullback.snd f g t = T.y} ≃
      PrimeSpectrum T.tensor :=
  ((Equiv.subtypeEquivRight fun t => by
      constructor
      · rintro ⟨hx, hy⟩
        exact Triplet.ext hx hy
      · rintro rfl
        exact ⟨rfl, rfl⟩).trans
    (carrierEquiv.subtypeEquiv fun _ => Iff.rfl)).trans (Equiv.sigmaSubtype T)

end MMP

end
