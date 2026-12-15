module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.Defs
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.Finite
public import MMP.AlgebraicGeometry.Morphisms.ProjectivePermanence
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective

/-!
# The root cover of a projective variety is a normal projective variety

Let `X` be a projective variety over a field `k` with structure morphism `sX : X ⟶ Spec k`, and
let `b : ℕ` and `a ∈ k(X)` be such that `L = k(X)[t]/(t^b - a)` is a field. The root cover
`π : X̃ ⟶ X`, the normalization of `X` in `L`, is finite (Stacks, Tag 035H), so `X̃` is a normal
projective variety over `k` with structure morphism `π ≫ sX`.

## Main results

* `isNormalVariety_and_isProjectiveVariety_normalization_adjoinRoot`: `X̃` is a normal
  projective variety over `k`.

## Implementation notes

As in `rootCoverAut`, `X̃` is Mathlib's relative normalization
`AlgebraicGeometry.Scheme.Hom.normalization` of `j : Spec L ⟶ Spec k(X) ⟶ X` and `π` is
`AlgebraicGeometry.Scheme.Hom.fromNormalization` applied to `j`; its structure morphism over `k`
is `π ≫ sX`. Ambro (*Shokurov's boundary property*, §2) states the result for a klt-trivial
fibration `f : (X, B) → Y` over `ℂ` with normalized data `(b, φ, D)` and `a = φ`. Only two
consequences of this setting are used: `X` is a projective variety, and `L` is a field, which is
the hypothesis that `t^b - a` is irreducible. Normality of `X` is not needed. Without
irreducibility `L` is not a domain and `X̃` is not integral, so the hypothesis cannot be dropped.

## References

* F. Ambro, *Shokurov's boundary property*, §2
* [Stacks Project, Tag 035H](https://stacks.math.columbia.edu/tag/035H)
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace MMP.Flips

/-- **The root cover of a projective variety is a normal projective variety.** Let `X` be a
projective variety over `k` with structure morphism `sX`, and let `b : ℕ` and `a ∈ k(X)` be
such that `t^b - a` is irreducible, so that `L = k(X)[t]/(t^b - a)` is a field. Then the
normalization `X̃` of `X` in `L` (the relative normalization of `Spec L ⟶ Spec k(X) ⟶ X`) is a
normal projective variety over `k`, with structure morphism `π ≫ sX` where `π : X̃ ⟶ X`. -/
@[mmp "lem_msp_root_cover_variety"]
public theorem isNormalVariety_and_isProjectiveVariety_normalization_adjoinRoot {k : Type u}
    [Field k] {X : Scheme.{u}} [IsIntegral X] (sX : X ⟶ Spec (.of k)) (hX : MMP.Mori.IsProjectiveVariety k sX)
    {b : ℕ} {a : X.functionField} (hirr : Irreducible (Polynomial.X ^ b - C a)) :
    MMP.Mori.IsNormalVariety k
        ((Spec.map (CommRingCat.ofHom
            (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b - C a)))) ≫
          X.fromSpecStalk (genericPoint X)).fromNormalization ≫ sX) ∧
      MMP.Mori.IsProjectiveVariety k
        ((Spec.map (CommRingCat.ofHom
            (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b - C a)))) ≫
          X.fromSpecStalk (genericPoint X)).fromNormalization ≫ sX) := by
  haveI : Fact (Irreducible (Polynomial.X ^ b - C a)) := ⟨hirr⟩
  haveI : AlgebraicGeometry.IsVariety k sX := hX.toIsVariety
  obtain ⟨hfin, -, hnorm, ι, hι⟩ := isFinite_surjective_isNormal_normalization_adjoinRoot sX
    (Polynomial.X ^ b - C a)
  haveI := hι.isVariety_source
  refine ⟨⟨hι.isVariety_source, hnorm⟩, ?_⟩
  exact Mori.IsProjectiveVariety.of_isProjective hX
    (MMP.isGrothendieckProjective_permanence.1 _ hfin) rfl

end MMP.Flips
