module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.DivisorOverRealization
public import MMP.RingTheory.Valuation.Comap

/-!
# A divisor with a centre on `X` has a centre on every proper birational model

Let `f : Y ⟶ X` be a proper birational morphism of varieties over a field `k`, and `v` a divisor
of `k(X)` with nonempty centre on `X`. Under the identification `f^* : k(X) ≃ k(Y)`, `v` is a
valuation `v_Y` of `k(Y)`, and `v_Y` has nonempty centre on `Y`: the valuation ring of `v`
dominates a local ring of `X`, so by the valuative criterion of properness it dominates a local
ring of `Y`, and a divisor dominating a local ring of `Y` is realized by a divisor over `Y`.

## Main results

* `Flips.HasNonemptyCenter.of_comap_functionFieldMap_eq`: if `v` has nonempty centre on `X` and
  `v_Y ∘ f^* = v`, then `v_Y` has nonempty centre on `Y`.

## Implementation notes

The statement in [BCHM] is for normal varieties over `ℂ`. Normality of `X` and `Y` plays no role,
so `X` and `Y` are varieties over an arbitrary field `k`, with `Y` a `k`-scheme through `f ≫ s_X`.
The divisor `v` regarded on `Y` is any valuation `v_Y` of `k(Y)` with `v_Y ∘ f^* = v`; since `f^*`
is bijective, there is exactly one.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

universe u

namespace MMP.Flips

open MMP.Mori

/-- The valuation `ord_E` of a divisor `(Y, f, E)` over `X` has nonempty centre on `X`. -/
private theorem hasNonemptyCenter_valuation_aux {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] (E : ProperDivisorOver k sX) :
    HasNonemptyCenter k sX E.valuation := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  refine ⟨⟨E.Y, E.f ≫ sX, E.isNormalVariety, E.E,
    functionFieldAlgEquiv sX E.f E.isBirationalMorphism.functionFieldMap_bijective, ?_⟩, E, rfl⟩
  rfl

/-- **A divisor with nonempty centre on `X` has nonempty centre on every proper birational
model.** Let `f : Y ⟶ X` be a proper birational morphism of varieties over `k` and `v` a divisor
of `k(X)` with nonempty centre on `X`. If `v_Y` is the same divisor regarded as a valuation of
`k(Y)`, i.e. `v_Y ∘ f^* = v`, then `v_Y` has nonempty centre on `Y`. -/
@[mmp "lem_bcv_divisor_lifts_centre"]
public theorem HasNonemptyCenter.of_comap_functionFieldMap_eq {k : Type u} [Field k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsIntegral Y]
    (hX : Mori.IsVariety k sX) {f : Y ⟶ X} [IsProper f] (hY : Mori.IsVariety k (f ≫ sX))
    (hf : IsBirationalMorphism f) {v : Valuation X.functionField ℤᵐ⁰}
    (hv : HasNonemptyCenter k sX v) {vY : Valuation Y.functionField ℤᵐ⁰}
    (hvY : haveI : IsDominant f := hf.isDominant
      vY.comap (functionFieldMap f) = v) :
    HasNonemptyCenter k (f ≫ sX) vY := by
  haveI : IsDominant f := hf.isDominant
  obtain ⟨-, D, rfl⟩ := hv
  obtain ⟨D₁, hD₁, -⟩ :=
    ProperDivisorOver.exists_comap_functionFieldMap_valuation_eq hX f hY hf D
  rw [← Valuation.comap_injective_of_surjective hf.functionFieldMap_bijective.2
    (hD₁.trans hvY.symm)]
  exact hasNonemptyCenter_valuation_aux D₁

end MMP.Flips
