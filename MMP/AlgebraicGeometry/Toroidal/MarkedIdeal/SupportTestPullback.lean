module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Support
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderBaseChange

/-!
# Supports of marked ideals pull back along test morphisms

Let `(W, D_W, f)` be a log smooth `B`-scheme over an SNC base `(B, D_B)` and `g : W̃ ⟶ W` a test
morphism (`IsTestMorphism`), with `W̃` a scheme over the base `(B̃, D_{B̃})` with structure
morphism `f̃` and boundary `D_{W̃}`. For a marked ideal `(ℐ, a)` on `W`, the support of the pulled
back marked ideal `(g^*ℐ, a)` is the preimage of the support of `(ℐ, a)`:
`supp(g^*ℐ, a) = g⁻¹(supp(ℐ, a))`.

Indeed `W̃` is again log smooth, and the relative logarithmic order is invariant under the
pullback, `logord_{g^*ℐ/B̃}(w̃) = logord_{ℐ/B}(g(w̃))`, both for smooth morphisms and for base
changes along base modifications.

## Main results

* `IsTestMorphism.logSupport_comap`: `supp(g^*ℐ, a) = g⁻¹(supp(ℐ, a))` for a test morphism `g`.

## Implementation notes

* The pullback `g^*ℐ = ℐ 𝒪_{W̃}` is `AlgebraicGeometry.Scheme.IdealSheafData.comap ℐ g`, and the
  pulled back marked ideal is `⟨ℐ.comap g, a⟩`.
* The references work over `ℂ`; the base field is an arbitrary algebraically closed field of
  characteristic `0`, the hypotheses under which the logarithmic order is known to be invariant
  under both kinds of test morphisms.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §5.1
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.2
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Supports pull back along test morphisms.** If `(W, D_W, f)` is a log smooth `B`-scheme over
an algebraically closed field of characteristic `0` and `g : W̃ ⟶ W` is a test morphism, `W̃`
lying over `(B̃, D_{B̃})` with structure morphism `f̃` and boundary `D_{W̃}`, then for every marked
ideal `(ℐ, a)` on `W`, `supp(g^*ℐ, a) = g⁻¹(supp(ℐ, a))`. -/
@[mmp "lem_tzn1_mk_functorial_support"]
public theorem IsTestMorphism.logSupport_comap {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k]
    {B W B' W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {f' : W' ⟶ B'}
    {DW' : W'.IdealSheafData} {g : W' ⟶ W}
    (hg : IsTestMorphism sB DB f DW sB' DB' f' DW' g) (hW : IsLogSmoothOver sB DB f DW)
    (𝔞 : MarkedIdeal W) :
    MarkedIdeal.logSupport f' DW' ⟨𝔞.I.comap g, 𝔞.m⟩ =
      g.base ⁻¹' 𝔞.logSupport f DW := by
  ext w'
  cases hg with
  | of_smooth g =>
    show (𝔞.m : ℕ∞) ≤ _ ↔ (𝔞.m : ℕ∞) ≤ _
    rw [hW.logOrder_comap_of_smooth g 𝔞.I w']
  | of_isNormalizedBaseChange hβ h =>
    show (𝔞.m : ℕ∞) ≤ _ ↔ (𝔞.m : ℕ∞) ≤ _
    rw [IsNormalizedBaseChange.logOrder_comap h hW hβ 𝔞.I w']

end MMP
