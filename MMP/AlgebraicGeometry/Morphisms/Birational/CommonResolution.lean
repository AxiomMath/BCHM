module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap

/-!
# Common resolutions of a birational map

Let `φ : X ⤏ Y` be a birational map of normal varieties over a field `k`. A *common resolution*
of `φ` is a triple `(W, p, q)` of a normal variety `W` and projective birational morphisms
`p : W ⟶ X`, `q : W ⟶ Y` of varieties over `k` such that `q = φ ∘ p` as rational maps.

## Main definitions

* `Mori.IsCommonResolution`: the pair of morphisms `p : W ⟶ X`, `q : W ⟶ Y` is a common
  resolution of `φ : X ⤏ Y`.

## Implementation notes

The varieties `X` and `Y` are given by their structure morphisms `sX : X ⟶ Spec k` and
`sY : Y ⟶ Spec k`. The variety `W` carries the structure morphism `p ≫ sX`, so `p` is a morphism
over `k` by construction, and `q` is required to satisfy `q ≫ sY = p ≫ sX`.

The equality `q = φ ∘ p` is expressed through an inverse of `p`: there is a rational map
`h : X ⤏ W` inverse to the birational morphism `p` such that `h` followed by `q` equals `φ`. Since
`p` is birational, hence dominant, the existence of a rational inverse `h` of `p` with `h` followed
by `q` equal to `φ` is equivalent to `q = φ ∘ p`. Expressing the equality through `h` avoids
composing rational maps: a composite `g ∘ f` of rational maps is defined only when `f` is dominant.

Projectivity is `IsGrothendieckProjective`, birationality of a morphism is
`Mori.IsBirationalMorphism`, and a normal variety is `Mori.IsNormalVariety`. The normality of `X`
and `Y` and the birationality of `φ` are not assumed in `Mori.IsCommonResolution`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- The morphisms `p : W ⟶ X` and `q : W ⟶ Y` form a *common resolution* of the rational map
`φ : X ⤏ Y` of varieties over `k` (with structure morphisms `sX`, `sY`): `W` is a normal variety
over `k`, `p` and `q` are projective birational morphisms over `k`, and `q = φ ∘ p`. -/
@[mmp "def_voc_common_resolution"]
public structure IsCommonResolution {k : Type u} [Field k] {X Y W : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) (φ : RationalMap X Y)
    (p : W ⟶ X) (q : W ⟶ Y) : Prop where
  /-- `W`, with structure morphism `p ≫ sX`, is a normal variety over `k`. -/
  isNormalVariety : IsNormalVariety k (p ≫ sX)
  /-- `p : W ⟶ X` is projective. -/
  isGrothendieckProjective_fst : IsGrothendieckProjective p
  /-- `p : W ⟶ X` is birational. -/
  isBirationalMorphism_fst : IsBirationalMorphism p
  /-- `q : W ⟶ Y` is projective. -/
  isGrothendieckProjective_snd : IsGrothendieckProjective q
  /-- `q : W ⟶ Y` is birational. -/
  isBirationalMorphism_snd : IsBirationalMorphism q
  /-- `q` is a morphism over `k`. -/
  comp_eq_comp : q ≫ sY = p ≫ sX
  /-- `q = φ ∘ p`: some inverse `h : X ⤏ W` of `p`, followed by `q`, is `φ`. -/
  exists_isInverse_compHom :
    ∃ h : RationalMap X W, RationalMap.IsInverse (X := W) p.toRationalMap h ∧ h.compHom q = φ

end MMP.Mori
