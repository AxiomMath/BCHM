module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Geometrically.BaseFieldExtensionPrimeImage
public import MMP.AlgebraicGeometry.Divisor.OrderFieldExtension

/-!
# Orders of vanishing under an algebraic extension of a perfect base field

Let `k` be a perfect field, `k ⊆ L` an algebraic extension, `Z` a normal integral scheme over `k`
such that `Z_L = Z ×_{Spec k} Spec L` is normal and integral, and `θ : Z_L ⟶ Z` the first
projection. For a prime divisor `Q` of `Z_L`, the closure `P` of `θ(ξ_Q)` is a prime divisor of
`Z`, and the order of vanishing along `Q` of the pull-back `θ^* φ` of a nonzero rational function
`φ` of `Z` equals the order of vanishing of `φ` along `P`.

The stalk map `𝒪_{Z,ξ_P} ⟶ 𝒪_{Z_L,ξ_Q}` is a flat local homomorphism of discrete valuation
rings, and its closed fibre is a localization of `κ(P) ⊗_k L`, which is reduced because `κ(P)`
is separable over the perfect field `k`. Hence a uniformizer of `𝒪_{Z,ξ_P}` stays a uniformizer
of `𝒪_{Z_L,ξ_Q}`: the extension is unramified.

## Main results

* `Mori.PrimeDivisor.ord_map_pullback_fst_genericPoint`: `ord_Q(θ^* φ) = ord_P(φ)`.

## Implementation notes

The prime divisor `P` is described by its generic point, `P.genericPoint = θ Q.genericPoint`, as
produced by `Mori.PrimeDivisor.exists_support_eq_closure_pullback_fst_genericPoint`. A rational
function `φ` of `Z` is regarded as one of `Z_L` through `rationalFunctionsEquivFunctionField`
and `functionFieldMap θ`; the projection `θ` is dominant since it is a base change of the
surjective `Spec L ⟶ Spec k`.

In [BCHM] `Z` is of finite type over `k`; this is used only to make `Z_L` locally Noetherian,
which is assumed directly instead. Perfectness of `k` cannot be dropped: over `k = 𝔽_p(s)` and
`L = k(s^{1/p})`, the prime `x^p - s` of `𝔸¹_k` pulls back to `p` times the prime `x - s^{1/p}`
of `𝔸¹_L`.

The reducedness of the closed fibre is
`AlgebraicGeometry.isReduced_quotient_stalkMap_pullback_fst`, and the comparison of orders along
a stalk map with reduced closed fibre is
`AlgebraicGeometry.Scheme.Hom.ord_functionFieldMap_of_isReduced`; flatness is not needed.

## References

* [BCHM] C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for
  varieties of log general type*.
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace MMP.Mori.PrimeDivisor

/-- Let `k` be a perfect field, `L` an algebraic extension of `k`, `Z` a normal integral
`k`-scheme with `Z_L = Z ×_{Spec k} Spec L` normal, integral and locally Noetherian, and
`θ : Z_L ⟶ Z` the projection. If `Q` is a prime divisor of `Z_L` and `P` the prime divisor of `Z`
with generic point `θ(ξ_Q)`, then `ord_Q(θ^* φ) = ord_P(φ)` for every nonzero rational function
`φ` of `Z`. -/
@[mmp "lem_bfd_field_extension_orders"]
public theorem ord_map_pullback_fst_genericPoint {k L : Type u} [Field k] [PerfectField k]
    [Field L] [Algebra k L] [Algebra.IsAlgebraic k L] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    [IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))]
    [IsLocallyNoetherian (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))]
    [IsNormal (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))]
    (Q : PrimeDivisor (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))))
    (P : PrimeDivisor Z)
    (hP : P.genericPoint =
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) Q.genericPoint)
    (φ : (RationalFunctions Z)ˣ) :
    Q.ord (Units.map
      ((rationalFunctionsEquivFunctionField
          (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))).symm.toRingHom.comp
        ((functionFieldMap (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))))).comp
          (rationalFunctionsEquivFunctionField Z).toRingHom)).toMonoidHom φ) = P.ord φ := by
  have key := Scheme.Hom.ord_functionFieldMap_of_isReduced _ Q P hP
    (isReduced_quotient_stalkMap_pullback_fst f Q.genericPoint)
    (rationalFunctionsEquivFunctionField Z φ)
  rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' Q,
    Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' P]
  simpa using key

end MMP.Mori.PrimeDivisor
