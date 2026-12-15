module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Toroidal.Defs
public import MMP.Analysis.Convex.Fan.WeaklySemistable.Defs

/-!
# Weakly semistable morphisms

Let `B` be a variety over a field `k` with structure morphism `sB : B ⟶ Spec k`, let `DB` be a
divisor on `B` such that `(B, DB)` is an snc pair (`IsSNCPair`), and let `f : X ⟶ B` be a morphism
from a normal variety `X`. Write `Mori.preimageDivisor f DB.supp` for the reduced divisor on `X`
whose components are the codimension-one components of the preimage of the support of `DB`. The
morphism `f` is *weakly semistable over `(B, DB)`* if it is toroidal with respect to
`(preimageDivisor f DB.supp, DB)` (`IsToroidal`) and every closed point of `X` has a toroidal chart
of `f` (`ToroidalChart`) with respect to `(preimageDivisor f DB.supp, DB)` whose cone is a weakly
semistable cone (`PointedCone.IsWeaklySemistable`).

## Main definitions

* `IsWeaklySemistable sB DB f`: `f` is weakly semistable over `(B, DB)`.

## Implementation notes

* In [AK00] the morphism `f` is also required to be toroidal; `IsWeaklySemistable` omits this
  condition, since a toroidal chart at every closed point whose cone is weakly semistable is in
  particular a toroidal chart at every closed point, so
  `IsToroidal sB DB f (preimageDivisor f DB.supp)` follows at once.
* The cone `c.σ` of a toroidal chart `c` lives in `ℝ ⊗[ℤ] c.N`, and its faces, hence its rays, are
  taken with respect to the evaluation pairing `LinearMap.id` of `Module.Dual ℤ c.N`, as in
  `ToroidalChart`.
* As for `IsToroidal`, the conditions that `(B, DB)` is an snc pair and that `X` is a normal
  variety are hypotheses of the results about weakly semistable morphisms, not part of
  `IsWeaklySemistable`.

## References

* [D. Abramovich and K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- `f : X ⟶ B` is *weakly semistable over `(B, DB)`* if every closed point of `X` has a toroidal
chart of `f` with respect to `(preimageDivisor f DB.supp, DB)` whose cone is a weakly semistable
cone (`PointedCone.IsWeaklySemistable`). In particular `f` is toroidal with respect to
`(preimageDivisor f DB.supp, DB)`. -/
@[expose, mmp "def_tsr_weakly_semistable"]
public def IsWeaklySemistable {k : Type u} [Field k] {X B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (DB : Divisor B) (f : X ⟶ B) : Prop :=
  ∀ x ∈ closedPoints X, ∃ c : ToroidalChart sB DB f (preimageDivisor f DB.supp) x,
    letI := c.addCommGroup
    PointedCone.IsWeaklySemistable
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) c.σ c.φ

end MMP
