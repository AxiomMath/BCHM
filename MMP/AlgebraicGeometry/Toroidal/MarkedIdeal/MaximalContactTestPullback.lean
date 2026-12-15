module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContact
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.DerivativeIdeal
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.BaseChange

/-!
# Maximal contacts pull back along test morphisms

Let `(W, D_W, f)` be a log smooth `B`-scheme over an algebraically closed field `k` of
characteristic zero, `(ℐ, a)` a marked ideal on `W` and `H ⊆ W` a maximal contact for `(ℐ, a)`
(`MarkedIdeal.IsMaximalContact`). For a test morphism `g : W̃ ⟶ W` (`IsTestMorphism`), with `W̃`
over the base `B̃` with boundary `D_{W̃}`, the closed subscheme `H̃ = V(g^* 𝓘_H)` is a maximal
contact for the pulled back marked ideal `(g^* ℐ, a)`.

Locally `𝓘_H = h 𝒪_W` with `h` a relative parameter, so some log derivation `δ(h)` is a unit
along `H`, and `𝒟^{(≤ 1)}(h 𝒪_W)` is the unit ideal near `H`. Derivative ideals commute with
pullback along test morphisms, so `𝒟^{(≤ 1)}(g^* h 𝒪_{W̃})` is the unit ideal along `H̃`, and by
the Leibniz rule some `δ̃(g^* h)` is a unit there: `g^* h` is a relative parameter, and `H̃` is a
`B̃`-submanifold of codimension `1`. Finally
`𝓘_{H̃} = g^* 𝓘_H ⊆ g^* 𝒟^{(≤ a-1)}(ℐ) = 𝒟^{(≤ a-1)}(g^* ℐ)`.

## Main results

* `MarkedIdeal.IsMaximalContact.comap`: the pullback of a maximal contact along a test morphism
  is a maximal contact for the pulled back marked ideal.

## Implementation notes

* The pullback `g^* 𝓘` of an ideal sheaf is `AlgebraicGeometry.Scheme.IdealSheafData.comap`,
  and the pulled back marked ideal is `⟨𝔞.I.comap g, 𝔞.m⟩`.
* [ATW20] allows `H̃` to be empty. The empty subscheme, with ideal sheaf `⊤`, is a submanifold
  of every codimension, so no separate case is needed.
* [ATW20] assumes `a ≥ 1`. For `a = 0` the condition on ideals reads `𝓘_H ⊆ 𝒟^{(≤ 0)}(ℐ)`, which
  still pulls back, and the submanifold condition does not involve `a`; so no bound on the
  marking is assumed.
* [ATW20] works over `ℂ`; the base field is an arbitrary algebraically closed field of
  characteristic zero. Algebraic closure is used in the normalized base change case, whose
  charts are built by extracting roots of units; the smooth case needs only characteristic zero.

## References

* [ATW20] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and
  principalization of ideals*, arXiv:2003.03659, §5.2
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace MarkedIdeal

/-- **Maximal contacts pull back.** Let `(W, D_W, f)` be a log smooth `B`-scheme over an
algebraically closed field of characteristic zero and `H` a maximal contact for the marked
ideal `𝔞 = (ℐ, a)`. If `g : W̃ ⟶ W` is a test morphism, with `W̃` over the base `(B̃, D_{B̃})`
via `f̃` and with boundary `D_{W̃}`, then `V(g^* 𝓘_H)` is a maximal contact for `(g^* ℐ, a)`. -/
@[mmp "lem_tzn1_mk_functorial_maximal_contact"]
public theorem IsMaximalContact.comap {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B W B' W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {f' : W' ⟶ B'}
    {DW' : W'.IdealSheafData} {g : W' ⟶ W} {𝔞 : MarkedIdeal W} {H : W.IdealSheafData}
    (hH : 𝔞.IsMaximalContact sB DB f DW H) (hW : IsLogSmoothOver sB DB f DW)
    (hg : IsTestMorphism sB DB f DW sB' DB' f' DW' g) :
    IsMaximalContact sB' DB' f' DW' ⟨𝔞.I.comap g, 𝔞.m⟩ (H.comap g) := by
  obtain ⟨hsub, hle⟩ := hH
  cases hg with
  | of_smooth g =>
    refine ⟨hsub.comap_of_smooth g, ?_⟩
    show H.comap g ≤ logDerivativeIdeal (g ≫ f) (DW.comap g).radical (𝔞.m - 1) (𝔞.I.comap g)
    rw [hW.logDerivativeIdeal_comap_of_smooth g 𝔞.I (𝔞.m - 1)]
    exact (Scheme.IdealSheafData.map_gc g).monotone_l hle
  | of_isNormalizedBaseChange hβ h =>
    refine ⟨hsub.comap_of_isNormalizedBaseChange hW hβ h, ?_⟩
    show H.comap _ ≤ logDerivativeIdeal _ _ (𝔞.m - 1) (𝔞.I.comap _)
    rw [h.logDerivativeIdeal_comap hW hβ 𝔞.I (𝔞.m - 1)]
    exact (Scheme.IdealSheafData.map_gc _).monotone_l hle

end MarkedIdeal

end MMP
