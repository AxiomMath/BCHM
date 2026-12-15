module
public import MMP.AlgebraicGeometry.MMP.Contraction.ProperBirationalContraction

/-!
# Projective birational morphisms are birational contractions

Let `π : X ⟶ U` be a projective morphism, with `X` a normal variety over a field `k`, and let
`p : W ⟶ X` be a projective birational morphism from a variety `W`. Regard `W` over `U` through
`π ∘ p`. Then `p`, viewed as a rational map, is a birational contraction over `U`: the composite
`π ∘ p` is projective, `p` is a modification and a map over `U`; being a morphism, it is defined
everywhere, hence a morphism in codimension one; and every prime divisor of `X` is the push-forward
of a prime divisor of `W` (its strict transform), so no prime divisor of `X` is `p⁻¹`-exceptional.

## Main results

* `RationalMap.isBirationalContractionOver_comp_toRationalMap`: a projective birational morphism
  `p : W ⟶ X` onto a normal variety projective over `U` is a birational contraction over `U`, with
  `W` over `U` through `π ∘ p`.

## Implementation notes

In [BCHM], `W`, `X` and `U` are normal varieties over `ℂ`. Only the normality of `X` is used
(through the existence of strict transforms of prime divisors of `X`), and any base field will do.
Of `U` only quasi-compactness and quasi-separatedness are assumed: they make the composite of the
projective morphisms `p` and `π` projective.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

/-- **A projective birational morphism is a birational contraction.** Let `π : X ⟶ U` be a
projective morphism, with `X` a normal variety over `k` and `U` quasi-compact and
quasi-separated, and let `p : W ⟶ X` be a projective birational morphism from a variety `W`.
Then `p` is a birational contraction over `U`, `W` being regarded over `U` through `π ∘ p`. -/
@[mmp "lem_bcv_poly_birational_morphism_contraction"]
public theorem isBirationalContractionOver_comp_toRationalMap
    {k : Type u} [Field k] {W X U : Scheme.{u}} {sW : W ⟶ Spec (.of k)}
    {sX : X ⟶ Spec (.of k)} (hW : Mori.IsVariety k sW) (hX : Mori.IsNormalVariety k sX)
    {p : W ⟶ X} (hps : p ≫ sX = sW) (hp : IsGrothendieckProjective p)
    (hpb : Mori.IsBirationalMorphism p) [CompactSpace U] [QuasiSeparatedSpace U]
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) :
    IsBirationalContractionOver (p ≫ π) π p.toRationalMap := by
  haveI : IsProper p := hp.isProper
  exact isBirationalContractionOver_toRationalMap hW hX hps hpb
    (AlgebraicGeometry.IsProjective.comp hp hπ) hπ rfl

end MMP.BCHM.RationalMap
