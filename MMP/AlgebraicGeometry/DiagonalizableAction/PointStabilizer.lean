module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction

/-!
# Stabilizers of points under a group scheme action

Let `G` be a group scheme over a field `k` acting on a `k`-scheme `X`, and let `x` be a `k`-point
of `X`. The *stabilizer* of `x` is the subgroup `G_x = {t ∈ G(k) | t · x = x}` of the group `G(k)`
of `k`-points of `G`.

## Main definitions

* `pointStabilizer G X x`: for a group object `G` of `k`-schemes acting on the `k`-scheme `X` (a
  `CategoryTheory.ModObj G X`) and a `k`-point `x` of `X`, the subgroup of `G(k)` fixing `x`.

## Implementation notes

* The group `G` is an arbitrary group object of `Over (Spec k)`, of which a split torus `𝔾ₘⁿ` is a
  special case, and the action is a `CategoryTheory.ModObj G X`. The group `G(k)` is the set
  `𝟙_ ⟶ G` of `k`-points of `G`, with the group structure `CategoryTheory.Hom.group`, and it acts
  on the set `𝟙_ ⟶ X` of `k`-points of `X` by `CategoryTheory.Hom.mulAction`,
  `t • x = lift t x ≫ ModObj.smul`. The stabilizer is `MulAction.stabilizer` for this action.
* The point `x` is a `k`-point `Spec k → X` rather than a closed point of `X`. Over an
  algebraically closed field such as `ℂ` the closed points of a scheme of finite type over `k` are
  exactly its `k`-points.
* The subgroup `G_x` is the group of `k`-points of a closed subgroup scheme of `G`; this is a
  property of `G_x`, not part of its definition.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*,
  [arXiv:alg-geom/9707012](https://arxiv.org/abs/alg-geom/9707012)
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

attribute [local instance] Hom.group

universe u

namespace MMP

/-- The *stabilizer* of a `k`-point `x` of a `k`-scheme `X` under an action of the group
`k`-scheme `G`: the subgroup `G_x = {t ∈ G(k) | t · x = x}` of the group `G(k)` of `k`-points
of `G`. -/
@[mmp "def_tzn1_qt_stabilizer"]
public noncomputable abbrev pointStabilizer {k : Type u} [Field k] (G X : Over (Spec (.of k)))
    [GrpObj G] [ModObj G X] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ G) :=
  MulAction.stabilizer _ x

end MMP
