module
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdeal
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs

/-!
# Pushforwards of centres from a `B`-submanifold

Let `(W, D_W, f)` be a log smooth scheme over an SNC base `(B, D_B)`, let `H ⊆ W` be a
`B`-submanifold with ideal sheaf `𝓘_H`, write `D_H = (D_W ∩ H)_red`, and let `(K_H, d)` be a
centre on `(H, D_H, f|_H)`. A *pushforward* of `(K_H, d)` to `W` is a centre `(K, d)` on `W`
(`IsToroidalCentre`) such that `𝓘_H ⊆ J_1(K, d)` and `J_e(K 𝒪_H, d) = J_e(K_H, d)` for all
`e ∈ ℤ`, where `J_e` is the ideal of sections of weight `e` (`weightedSectionIdeal`).

## Main definitions

* `IsCentrePushforward`: the centre `(K, d)` on `W` is a pushforward of `(K_H, d)` from the closed
  subscheme cut out by `H`.

## Implementation notes

* The closed subscheme `H` is given by its ideal sheaf `H : W.IdealSheafData`, with underlying
  scheme `H.subscheme` and closed immersion `H.subschemeι`; `K_H` is an ideal sheaf on
  `H.subscheme`, and `K 𝒪_H` is the scheme-theoretic preimage `K.comap H.subschemeι`.
* The conditions that `H` is a `B`-submanifold and that `(K_H, d)` is a centre on
  `(H, D_H, f|_H)` are not part of the definition, which only constrains `(K, d)`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative], §4
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace MMP

/-- The centre `(K, d)` on `(W, D_W, f)` is a *pushforward* of the pair `(K_H, d)` on the closed
subscheme cut out by `H`: `(K, d)` is a centre on `W`, the ideal sheaf `H` is contained in
`J_1(K, d)`, and `J_e(K 𝒪_H, d) = J_e(K_H, d)` for all `e ∈ ℤ`. -/
@[mmp "def_tzn1_cb_pushforward"]
public structure IsCentrePushforward {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData)
    (H : W.IdealSheafData) (KH : H.subscheme.IdealSheafData) (K : W.IdealSheafData) (d : ℕ) :
    Prop where
  /-- `(K, d)` is a centre on `(W, D_W, f)`. -/
  isToroidalCentre : IsToroidalCentre sB DB f DW K d
  /-- The ideal sheaf of `H` is contained in `J_1(K, d)`. -/
  le_weightedSectionIdeal_one : H ≤ weightedSectionIdeal K d 1
  /-- The restriction `K 𝒪_H` has the same ideals of sections as `K_H` in every weight. -/
  weightedSectionIdeal_comap (e : ℤ) :
    weightedSectionIdeal (K.comap H.subschemeι) d e = weightedSectionIdeal KH d e

end MMP

end
