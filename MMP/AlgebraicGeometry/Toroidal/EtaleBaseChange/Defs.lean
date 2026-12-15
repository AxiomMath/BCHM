module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs

/-!
# Étale base change of a log smooth scheme

Let `(W, DW, f)` be a log smooth `B`-scheme over a base `B` with simple normal crossings boundary,
and let `π : B₁ ⟶ B` be an étale morphism with `B₁` affine and connected. The *étale base change*
of `(W, DW, f)` along `π` is the triple `(W₁, DW₁, f₁)` over `B₁`, whose boundary is the reduced
preimage of the boundary of `B`. Here `W₁ = W ×_B B₁`, the boundary `DW₁` is the reduced preimage
of `DW` under the first projection `g : W₁ ⟶ W`, and `f₁ : W₁ ⟶ B₁` is the second projection.

## Main definitions

* `IsEtaleBaseChange f DW π g f₁ DW₁`: the scheme `W₁` with the morphisms `g : W₁ ⟶ W`,
  `f₁ : W₁ ⟶ B₁` and the boundary `DW₁` is the base change of `(W, DW, f)` along `π`.

## Implementation notes

* The base change is described by a characteristic predicate on `(W₁, g, f₁, DW₁)`, so that it is
  determined up to isomorphism, in the manner of `CategoryTheory.IsPullback`: the square formed by
  `g`, `f₁`, `f` and `π` is a pullback square, and the boundary is `(DW.comap g).radical`, the
  reduced closed subscheme underlying the scheme-theoretic preimage `DW.comap g`. The canonical
  witness is `W₁ := pullback f π` with `g := pullback.fst f π` and `f₁ := pullback.snd f π`.
* The boundary of the new base `B₁` is determined by `π` and does not enter the predicate.
* Étaleness of `π`, affineness and connectedness of `B₁`, and log smoothness of `(W, DW, f)` are
  not needed to state the definition and are not part of the predicate.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace MMP

/-- `(W₁, DW₁, f₁)` with `g : W₁ ⟶ W` is the *étale base change* of `(W, DW, f)` along
`π : B₁ ⟶ B`: the square `g, f₁, f, π` is a pullback square, so `W₁ = W ×_B B₁` with projections
`g` and `f₁`, and `DW₁` is the reduced preimage `(DW.comap g).radical` of `DW`. -/
@[mmp "def_tzn1_or_etale_base_change"]
public structure IsEtaleBaseChange {B W B₁ W₁ : Scheme.{u}} (f : W ⟶ B)
    (DW : W.IdealSheafData) (π : B₁ ⟶ B) (g : W₁ ⟶ W) (f₁ : W₁ ⟶ B₁)
    (DW₁ : W₁.IdealSheafData) : Prop where
  /-- `W₁` is the fibre product `W ×_B B₁`, with projections `g` and `f₁`. -/
  isPullback : IsPullback g f₁ f π
  /-- The boundary `DW₁` is the reduced preimage of `DW` under `g`. -/
  boundary_eq : DW₁ = (DW.comap g).radical

end MMP
