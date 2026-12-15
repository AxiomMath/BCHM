module
public import MMP.AlgebraicGeometry.MMP.Basic

/-!
# The centre of a divisor restricted to an open subset

Taking the centre of a divisor over a variety commutes with restriction to an open subset. For a
divisor `(Y, f, E)` over a variety `X` (`Flips.ProperDivisorOver`) and an open subset `U ⊆ X`,
there are the proper morphism `f ∣_ U : f⁻¹(U) ⟶ U` and the prime divisor `E_U = E ∩ f⁻¹(U)` of
`f⁻¹(U)`. Whenever `(f⁻¹(U), f ∣_ U, E_U)` is a divisor over `U`, its centre is the trace of the
centre of `(Y, f, E)` on `U`: `Center_U(E_U) = Center_X(E) ∩ U`, since `f(E ∩ f⁻¹(U)) = f(E) ∩ U`.

## Main results

* `Flips.ProperDivisorOver.image_ι_center_restrict_eq_inter`:
  `Center_U(E_U) = Center_X(E) ∩ U`, the centre over `U` read as a subset of `X`.

## Implementation notes

The prime divisor `E_U` of `f⁻¹(U)` is given together with the equality of supports
`E_U = E ∩ f⁻¹(U)`, where `f⁻¹(U)` is regarded as a subset of `Y` through its open immersion.
The centre over `U` is a subset of `U`; the statement compares its image in `X` with
`Center_X(E) ∩ U`. Neither normality of `X` nor `Center_X(E) ∩ U ≠ ∅` is assumed; the latter
follows from the existence of the prime divisor `E_U`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips.ProperDivisorOver

/-- **The centre of a restricted divisor.** Let `(Y, f, E)` be a divisor over `X`, `U ⊆ X` open,
and `E'` the prime divisor `E ∩ f⁻¹(U)` of `f⁻¹(U)` (the prime divisor whose closure in `Y` is
`E`). If `(f⁻¹(U), f ∣_ U, E')` is a divisor over `U`, then its centre is
`Center_X(E) ∩ U`. -/
@[mmp "lem_bcv_log_discrepancy_open_centre"]
public theorem image_ι_center_restrict_eq_inter {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (D : ProperDivisorOver k sX) (U : X.Opens)
    (hY : Mori.IsNormalVariety k ((D.f ∣_ U) ≫ U.ι ≫ sX))
    (hf : Mori.IsBirationalMorphism (D.f ∣_ U)) (E' : Mori.PrimeDivisor (D.f ⁻¹ᵁ U).toScheme)
    (hE' : (E'.support : Set (D.f ⁻¹ᵁ U).toScheme) = (D.f ⁻¹ᵁ U).ι ⁻¹' D.E.support) :
    haveI := D.isProper
    U.ι '' ((⟨⟨_, D.f ∣_ U, hY, hf, E'⟩, inferInstance⟩ :
        ProperDivisorOver k (U.ι ≫ sX)).center : Set U) = (D.center : Set X) ∩ U := by
  have key : ∀ y, U.ι ((D.f ∣_ U) y) = D.f ((D.f ⁻¹ᵁ U).ι y) := fun y => by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι]
  rw [coe_center, coe_center]
  ext x
  constructor
  · rintro ⟨u, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨⟨(D.f ⁻¹ᵁ U).ι y, hE'.subset hy, (key y).symm⟩, ?_⟩
    rw [← U.range_ι]
    exact ⟨_, rfl⟩
  · rintro ⟨⟨y, hy, rfl⟩, hxU⟩
    exact ⟨(D.f ∣_ U) ⟨y, hxU⟩, ⟨⟨y, hxU⟩, hE'.superset hy, rfl⟩, key _⟩

end MMP.Flips.ProperDivisorOver
