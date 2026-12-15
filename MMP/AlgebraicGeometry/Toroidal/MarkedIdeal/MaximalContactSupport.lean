module
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContact
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Support
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderUpperSemicontinuous

/-!
# The support of a marked ideal lies in a maximal contact

Let `k` be a field, let `B` be a `k`-scheme with a divisor `D_B`, and let `W` be a scheme with a
morphism `f : W ⟶ B` and a boundary `D_W`. Let `(ℐ, a)` be a marked ideal on `W` with `a ≥ 1`, and
let `H` be a closed subscheme of `W` which is a maximal contact for `(ℐ, a)`
(`MarkedIdeal.IsMaximalContact`), so that the ideal sheaf `𝓘_H` of `H` is contained in the ideal
`𝒟^{(≤ a-1)}_{W/B}(ℐ)` (`logDerivativeIdeal`). Then the support `supp(ℐ, a)`
(`MarkedIdeal.logSupport`) is contained in `H`. This follows from the equality
`supp(ℐ, a) = V(𝒟^{(≤ a-1)}_{W/B}(ℐ))` (`setOf_le_logOrder_eq_support`).

## Main results

* `MarkedIdeal.IsMaximalContact.logSupport_subset_support`: if `H` is a maximal contact for
  `(ℐ, a)` with `a ≥ 1`, then `supp(ℐ, a) ⊆ H`.

## Implementation notes

* The subscheme `H` is given by its ideal sheaf, and the underlying closed subset of `H` is the
  zero locus `AlgebraicGeometry.Scheme.IdealSheafData.support`.
* The hypothesis `a ≥ 1` cannot be dropped: for `a = 0` the support is all of `W`, while the
  maximal contact condition only reads `𝓘_H ⊆ ℐ`.
* Log smoothness of `(W, D_W, f)` is not needed.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §3.7
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace MarkedIdeal

/-- If `H` is a maximal contact for the marked ideal `a = (ℐ, a)` with `a ≥ 1`, then `supp(ℐ, a)`
is contained in the closed subset `V(𝓘_H)`. -/
@[mmp "lem_tzn1_mk_maximal_contact_support"]
public theorem IsMaximalContact.logSupport_subset_support {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {a : MarkedIdeal W} {H : W.IdealSheafData}
    (hH : a.IsMaximalContact sB DB f DW H) (ha : 1 ≤ a.m) :
    a.logSupport f DW ⊆ (H.support : Set W) := by
  intro w hw
  have hw' : w ∈ {w : W | ((a.m : ℕ) : ℕ∞) ≤ logOrder f DW a.I w} := hw
  rw [setOf_le_logOrder_eq_support f DW a.I ha] at hw'
  exact Scheme.IdealSheafData.support_antitone hH.2 hw'

end MarkedIdeal

end MMP

end
