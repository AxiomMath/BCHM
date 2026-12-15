module
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.DivisorOver

/-!
# The centre on a model maps onto the centre

Let `f : Y ⟶ X` be a proper dominant morphism of integral schemes over a field `k`, with `X`
separated, and let `F` be a divisor of `k(X)` with nonempty centre on `X` and on `Y`: `F = ord_D`
for a divisor `(X₁, f₁, D)` over `X`, and `F = ord_E ∘ f^*` for a divisor `(Y', g, E)` over `Y`.
Then `f(Center_Y(F)) = Center_X(F)`. Both valuation rings dominate the local ring of `X` at the
image of the generic point of the respective centre, so these two points agree by the valuative
criterion of separatedness; as `f` is closed, `f` maps the closure of the generic point of
`Center_Y(F)` onto the closure of its image.

## Main results

* `Flips.ProperDivisorOver.image_center_eq_of_comap_valuation_eq`:
  `f(Center_Y(F)) = Center_X(F)`.

## Implementation notes

A divisor of `k(X)` with nonempty centre on `X` is given by a divisor `D` over `X`
(`Flips.ProperDivisorOver`) with `D.valuation = F`, and its centre on `X` is `D.center`. Its
centre on `Y` is given by a divisor `E` over `Y`, for the `k`-structure `f ≫ s_X` of `Y`, whose
valuation of `k(Y)` restricts to `F` along `f^* : k(X) → k(Y)`. The centre of a valuation does not
depend on the divisor realizing it, so the statement is for any such `D` and `E`.

In [BCHM] the morphism `f` is birational and `X`, `Y` are normal varieties. The argument only uses
that `X` is integral and separated over `k`, that `Y` is integral and that `f` is proper and
dominant, and the statement is made under these hypotheses.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips.ProperDivisorOver

/-- **The centre on a model maps onto the centre.** Let `f : Y ⟶ X` be a proper dominant
morphism of integral `k`-schemes with `X` separated over `k`, and let `F` be a divisor of `k(X)`
with nonempty centre on `X` and on `Y`, realized by a divisor `D` over `X` with `ord_D = F` and a
divisor `E` over `Y` with `ord_E ∘ f^* = F`. Then `f(Center_Y(F)) = Center_X(F)`. -/
@[mmp "lem_bcv_divisor_lifts_centre_image"]
public theorem image_center_eq_of_comap_valuation_eq {k : Type u} [Field k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsIntegral Y] [IsSeparated sX] {f : Y ⟶ X}
    [IsDominant f] [IsProper f] (D : ProperDivisorOver k sX) (E : ProperDivisorOver k (f ≫ sX))
    (h : E.valuation.comap (functionFieldMap f) = D.valuation) :
    f '' (E.center : Set Y) = D.center := by
  haveI := E.isProper
  have hx : f (E.f E.E.genericPoint) = D.f D.E.genericPoint := by
    refine MMP.Positivity.DivisorOver.eq_of_dominates sX D.valuation (x := f (E.f E.E.genericPoint))
      (x' := D.f D.E.genericPoint) (fun a => ?_) (fun a ha => ?_)
      (MMP.Positivity.DivisorOver.valuation_algebraMap_le_one D.toDivisorOver _ rfl)
      (MMP.Positivity.DivisorOver.valuation_algebraMap_lt_one D.toDivisorOver _ rfl)
    · rw [← h]
      change E.valuation (functionFieldMap f _) ≤ 1
      rw [MMP.Mori.functionFieldMap_algebraMap_stalk]
      exact MMP.Positivity.DivisorOver.valuation_algebraMap_le_one E.toDivisorOver _ rfl _
    · rw [← h]
      change E.valuation (functionFieldMap f _) < 1
      rw [MMP.Mori.functionFieldMap_algebraMap_stalk]
      exact MMP.Positivity.DivisorOver.valuation_algebraMap_lt_one E.toDivisorOver _ rfl _
        ((IsLocalRing.mem_maximalIdeal _).2 fun hu =>
          (IsLocalRing.mem_maximalIdeal _).1 ha (isUnit_of_map_unit _ _ hu))
  have hE : (E.center : Set Y) = closure {E.f E.E.genericPoint} := by
    rw [center_eq_toDivisorOver_center]
    exact E.toDivisorOver.center_eq_closure_genericPoint
  have hD : (D.center : Set X) = closure {D.f D.E.genericPoint} := by
    rw [center_eq_toDivisorOver_center]
    exact D.toDivisorOver.center_eq_closure_genericPoint
  rw [hE, hD, ← hx]
  refine le_antisymm ?_ ?_
  · refine (image_closure_subset_closure_image f.continuous).trans ?_
    rw [Set.image_singleton]
  · refine closure_minimal ?_ (f.isClosedMap _ isClosed_closure)
    rw [Set.singleton_subset_iff]
    exact ⟨_, subset_closure rfl, rfl⟩

end MMP.Flips.ProperDivisorOver
