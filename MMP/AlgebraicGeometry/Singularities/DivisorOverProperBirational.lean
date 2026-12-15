module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreLift

/-!
# Divisors over the base are divisors over a proper birational model

Let `σ : W ⟶ Y` be a proper birational morphism of varieties over a field `k`, and `F` a divisor
of `k(Y)` with nonempty centre on `Y`. Under the identification `σ^* : k(Y) ≃ k(W)`, `F` is a
valuation `F_W` of `k(W)`, and `F_W` has nonempty centre on `W`.

## Main results

* `HasNonemptyCenter.of_isProper_of_isBirationalMorphism`: if `F` has nonempty centre on `Y`
  and `F_W ∘ σ^* = F`, then `F_W` has nonempty centre on `W`.

## Implementation notes

[BCHM] works with normal varieties over `ℂ`. Normality plays no role, so `W` and `Y` are
varieties over an arbitrary field `k`, with `W` a `k`-scheme through `σ ≫ s_Y`. The divisor `F` of
`k(Y) = k(W)`, viewed on `W`, is any valuation `F_W` of `k(W)` with `F_W ∘ σ^* = F`; since `σ^*`
is bijective, there is exactly one. `HasNonemptyCenter.of_isProper_of_isBirationalMorphism` is a
restatement of `HasNonemptyCenter.of_comap_functionFieldMap_eq`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

universe u

namespace MMP.Flips

open MMP.Mori

/-- **Divisors over the base are divisors over a proper birational model.** Let `σ : W ⟶ Y` be a
proper birational morphism of varieties over `k` and `F` a divisor of `k(Y)` with nonempty centre
on `Y`. If `F_W` is the same divisor regarded as a valuation of `k(W)`, i.e. `F_W ∘ σ^* = F`,
then `F_W` has nonempty centre on `W`. -/
@[mmp "lem_msp_divisors_over_birational"]
public theorem HasNonemptyCenter.of_isProper_of_isBirationalMorphism {k : Type u} [Field k]
    {Y W : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsIntegral W]
    (hY : Mori.IsVariety k sY) {σ : W ⟶ Y} [IsProper σ] (hW : Mori.IsVariety k (σ ≫ sY))
    (hσ : IsBirationalMorphism σ) {F : Valuation Y.functionField ℤᵐ⁰}
    (hF : HasNonemptyCenter k sY F) {FW : Valuation W.functionField ℤᵐ⁰}
    (hFW : haveI : IsDominant σ := hσ.isDominant
      FW.comap (functionFieldMap σ) = F) :
    HasNonemptyCenter k (σ ≫ sY) FW := by
  exact HasNonemptyCenter.of_comap_functionFieldMap_eq hY hW hσ hF hFW

end MMP.Flips
