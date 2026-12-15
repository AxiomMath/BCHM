module
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyLocal

/-!
# Restricting a divisor over a scheme to an open subset

Let `X` be an integral scheme with a morphism `sX : X ⟶ Spec k` to the spectrum of a field `k`.
Let `(Y, f, E)` be a divisor over `X`, a term of `ProperDivisorOver`: `Y` is a normal variety,
`f : Y ⟶ X` is proper and birational, and `E ⊆ Y` is a prime divisor. Let `U ⊆ X` be an open subset
meeting the center `f(E)`. Then `f⁻¹(U)`, with the restriction `f ∣_ U : f⁻¹(U) ⟶ U` and the prime
divisor `E ∩ f⁻¹(U)`, is a divisor over `U`.

## Main results

* `ProperDivisorOver.exists_restrictOpen`: `(f⁻¹(U), f ∣_ U, E ∩ f⁻¹(U))` is a divisor over `U`
  when `U` meets the center `f(E)`.

## Implementation notes

The prime divisor `E' = E ∩ f⁻¹(U)` of `f⁻¹(U)` is characterised by its closure in `Y` being `E`:
`OpenWeilRestriction.primeDivisorMap (f⁻¹(U)).ι E' = E`.

Instead of a term of `ProperDivisorOver` over `U`, `ProperDivisorOver.exists_restrictOpen` gives
the normality of `f⁻¹(U)` over `k`, the birationality and properness of `f ∣_ U`, and the existence
of `E'`: the data of a divisor over `U` with structure morphism `U.ι ≫ sX`.

The base `X` is only assumed integral, not normal.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], Paragraph 1.6.2
  and Definition 2.1
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips.ProperDivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]

/-- **Restricting a divisor over `X` to an open subset.** Let `(Y, f, E)` be a divisor over `X`
and `U ⊆ X` an open subset meeting the center `f(E)`. Then `f⁻¹(U)`, with structure morphism
`(f ∣_ U) ≫ U.ι ≫ sX`, is a normal variety, `f ∣_ U : f⁻¹(U) ⟶ U` is proper and birational, and
`E ∩ f⁻¹(U)` is a prime divisor `E'` of `f⁻¹(U)` whose closure in `Y` is `E`; so
`(f⁻¹(U), f ∣_ U, E')` is a divisor over `U`. -/
@[mmp "lem_bcv_log_discrepancy_open_divisor"]
public theorem exists_restrictOpen (D : ProperDivisorOver k sX) (U : X.Opens)
    (hU : ((D.center : Set X) ∩ U).Nonempty) :
    ∃ (hY : Mori.IsNormalVariety k ((D.f ∣_ U) ≫ U.ι ≫ sX))
      (hf : Mori.IsBirationalMorphism (D.f ∣_ U)) (_ : IsProper (D.f ∣_ U))
      (E' : Mori.PrimeDivisor (D.f ⁻¹ᵁ U).toScheme),
      OpenWeilRestriction.primeDivisorMap (D.f ⁻¹ᵁ U).ι E' = D.E := by
  have := D.isIntegral
  have := D.isLocallyNoetherian
  have := D.isNormal
  have hη : D.f D.E.genericPoint ∈ U := by
    obtain ⟨x, hx, hxU⟩ := hU
    rw [D.center_eq_toDivisorOver_center, Mori.DivisorOver.center_eq_closure_genericPoint,
      mem_closure_iff] at hx
    obtain ⟨y, hyU, rfl⟩ := hx U U.isOpen hxU
    exact hyU
  haveI : Nonempty U := ⟨⟨_, hη⟩⟩
  haveI : Nonempty (D.f ⁻¹ᵁ U) := ⟨⟨D.E.genericPoint, hη⟩⟩
  have hY : Mori.IsNormalVariety k ((D.f ∣_ U) ≫ U.ι ≫ sX) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    exact D.isNormalVariety.restrictOpen _
  have hf := Mori.isBirationalMorphism_morphismRestrict D.isBirationalMorphism U
  obtain ⟨E', hE'⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff (D.f ⁻¹ᵁ U).ι D.E).2
    (by rwa [Scheme.Opens.range_ι])
  haveI := D.isProper
  exact ⟨hY, hf, inferInstance, E', hE'⟩

end MMP.Flips.ProperDivisorOver
