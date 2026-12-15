module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrder
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals

/-!
# Logarithmic order under strict smooth pullback

The relative logarithmic order of a log smooth `B`-scheme `(W, D_W, f)` (`IsLogSmoothOver`) is
invariant under pullback along a smooth morphism `g : W' ⟶ W`, where `W'` carries the log smooth
structure `(W', g⁻¹(D_W)_red, g ≫ f)` of `IsLogSmoothOver.comp_of_smooth`: for every ideal sheaf
`ℐ ⊆ 𝒪_W` and every point `w' ∈ W'`, `logord_{ℐ𝒪_{W'}/B}(w') = logord_{ℐ/B}(g(w'))`.

Invariance of the logarithmic order holds because derivative ideals commute with smooth pullback,
`𝒟^{(≤ a)}_{W'/B}(ℐ𝒪_{W'}) = 𝒟^{(≤ a)}_{W/B}(ℐ)𝒪_{W'}` for every `a`: the stalk of
`𝒟^{(≤ a)}_{W'/B}(ℐ𝒪_{W'})` at `w'` is the extension of the stalk of `𝒟^{(≤ a)}_{W/B}(ℐ)` at
`g(w')` along the local homomorphism `𝒪_{W,g(w')} → 𝒪_{W',w'}`, and an ideal extends to the unit
ideal along a local homomorphism exactly when it is the unit ideal.

## Main results

* `IsLogSmoothOver.logOrder_comap_of_smooth`: for `g` smooth,
  `logOrder (g ≫ f) (D_W.comap g).radical (ℐ.comap g) w' = logOrder f D_W ℐ (g w')`.

## Implementation notes

* The extension `ℐ𝒪_{W'}` of an ideal sheaf `ℐ` along `g` is its pullback `ℐ.comap g`, and the
  boundary `g⁻¹(D_W)_red` of `W'` is `(D_W.comap g).radical`, matching the log smooth structure of
  `IsLogSmoothOver.comp_of_smooth`.
* Abramovich–Temkin–Włodarczyk work over `ℂ`; in `IsLogSmoothOver.logOrder_comap_of_smooth` the
  base field `k` is any field of characteristic zero (`[CharZero k]`). Characteristic zero is
  needed for the description of logarithmic derivations in a toroidal chart, from which
  `𝒟^{(≤ a)}_{W'/B}(ℐ𝒪_{W'}) = 𝒟^{(≤ a)}_{W/B}(ℐ)𝒪_{W'}` follows.
* The ideal sheaf `ℐ` is arbitrary; it need not be coherent.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Logarithmic order under strict smooth pullback.** If `(W, D_W, f)` is a log smooth
`B`-scheme and `g : W' ⟶ W` is smooth, then for the log smooth structure
`(W', g⁻¹(D_W)_red, g ≫ f)` on `W'`, every ideal sheaf `ℐ` on `W` and every `w' ∈ W'`,
`logord_{ℐ𝒪_{W'}/B}(w') = logord_{ℐ/B}(g(w'))`. -/
@[mmp "lem_tzn1_or_log_order_smooth_pullback"]
public theorem IsLogSmoothOver.logOrder_comap_of_smooth {k : Type u} [Field k] [CharZero k]
    {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (h : IsLogSmoothOver sB DB f DW) (g : W' ⟶ W) [Smooth g]
    (I : W.IdealSheafData) (w' : W') :
    logOrder (g ≫ f) (DW.comap g).radical (I.comap g) w' = logOrder f DW I (g.base w') := by
  unfold logOrder
  refine iInf_congr fun a => ?_
  rw [h.logDerivativeIdeal_comap_of_smooth g I a]
  have hiff : IdealSheafData.stalk ((logDerivativeIdeal f DW a I).comap g) w' = ⊤ ↔
      IdealSheafData.stalk (logDerivativeIdeal f DW a I) (g.base w') = ⊤ := by
    rw [IdealSheafData.stalk_eq_top_iff_notMem_support, IdealSheafData.stalk_eq_top_iff_notMem_support,
      Scheme.IdealSheafData.support_comap]
    rfl
  exact iInf_congr_Prop hiff fun _ => rfl

end MMP
