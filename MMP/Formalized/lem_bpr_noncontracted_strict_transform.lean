module
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# A prime divisor not contracted by a proper birational morphism is a strict transform

Let `f : Y ⟶ X` be a proper birational morphism of varieties over a field `k` with `X` normal,
and let `G` be a prime divisor of `Y` that is not contracted by `f`, that is, whose birational
transform `f_* G` is a prime divisor `P` of `X`. Then `G` is the strict transform `f⁻¹_* P` of
`P`, the birational transform of `P` under the inverse rational map `f⁻¹ : X ⤏ Y`.

## Main results

* `Flips.transformPrimeDivisor_inverse_eq_some_of_transformPrimeDivisor_eq_some`: if
  `f_* G = P`, then `f⁻¹_* P = G`.

## Implementation notes

In [BCHM] the statement is written for divisors: `f_* G ≠ 0` and `G = f⁻¹_*(f_* G)`. For a prime
divisor `G`, the push-forward `f_* G` is either `0` or a single prime divisor `P` with coefficient
one, and the divisor-level transforms are the linear extensions of the prime-divisor-level ones
(`Mori.RationalMap.transformDivisor_single_of_eq_some`), so the statement is given at the level of
prime divisors: `f_* G ≠ 0` is `transformPrimeDivisor f G = some P`, and `G = f⁻¹_* P` is
`transformPrimeDivisor f⁻¹ P = some G`.

In [BCHM], `X` and `Y` are normal varieties over `ℂ`; only the normality of `X` is used (a proper
birational morphism onto a normal variety is an isomorphism over the codimension-one points), and
any base field will do.

## References

* [C. Birkar, P. Cascini, C. Hacon and J. McKernan, *Existence of minimal models for varieties
  of log general type*][BCHM], §3.1
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **A prime divisor not contracted is a strict transform.** Let `f : Y ⟶ X` be a proper
birational morphism of varieties over `k` with `X` normal, and `G` a prime divisor of `Y` whose
birational transform `f_* G` is the prime divisor `P` of `X`. Then the birational transform
`f⁻¹_* P` of `P` under the inverse of `f` is `G`. -/
@[mmp "lem_bpr_noncontracted_strict_transform"]
public theorem transformPrimeDivisor_inverse_eq_some_of_transformPrimeDivisor_eq_some
    {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    (hX : IsNormalVariety k sX) {f : Y ⟶ X} (hY : Mori.IsVariety k (f ≫ sX)) [IsProper f]
    (hf : IsBirationalMorphism f) {G : Mori.PrimeDivisor Y} {P : Mori.PrimeDivisor X}
    (hG : RationalMap.transformPrimeDivisor (X := Y) f.toRationalMap G = some P) :
    RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) P = some G := by
  have : IsIntegral Y := hY.toIsIntegral
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  refine transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY hf ?_
  have h := genericPoint_eq_of_transformPrimeDivisor_eq_some hG f.toPartialMap rfl
    (show G.genericPoint ∈ (⊤ : Y.Opens) from trivial)
  rw [h]
  rfl

end MMP.Flips
