module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Saturation.Balanced
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Saturation
public import MMP.AlgebraicGeometry.Resolution.MarkedIdeal.Basic

/-!
# The clean part of a balanced ideal sheaf

Let `(W, D_W, f)` be a log smooth `B`-scheme over an SNC base `(B, D_B)`, where `B` lies over a
field `k` by `s_B : B ⟶ Spec k`, and let `ℐ ⊆ 𝒪_W` be a balanced ideal sheaf (`IsBalanced`): its
monomial saturation `ℳ(ℐ)` (`monomialSaturation`) is an invertible monomial ideal. Since
`ℐ ⊆ ℳ(ℐ)` and `ℳ(ℐ)` is invertible, `ℳ(ℐ)⁻¹ℐ` is an ideal sheaf, the *clean part* `ℐ^cln` of
`ℐ`, and `ℐ = ℳ(ℐ) · ℐ^cln`.

## Main definitions

* `cleanPart`: the clean part `ℐ^cln = ℳ(ℐ)⁻¹ℐ`.

## Implementation notes

* For an invertible ideal sheaf `ℒ` containing `ℐ`, the product `ℒ⁻¹ℐ` is the ideal quotient
  `(ℐ : ℒ)`: on an affine open where `ℒ = (t)` with `t` a nonzerodivisor, both are
  `{g | t g ∈ ℐ}`. The clean part is therefore defined as the ideal quotient `(ℐ : ℳ(ℐ))`, using
  `Resolution.idealColon`, which needs no inverse of `ℳ(ℐ)` and makes sense for every ideal sheaf
  `ℐ`; balancedness is a hypothesis of the results about it.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- The *clean part* `ℐ^cln = ℳ(ℐ)⁻¹ℐ` of an ideal sheaf `ℐ` on a `B`-scheme `(W, D_W, f)`, `B`
lying over a field `k`: the ideal quotient `(ℐ : ℳ(ℐ))` of `ℐ` by its monomial saturation. For a
balanced `ℐ`, `ℳ(ℐ)` is invertible and contains `ℐ`, and this is `ℳ(ℐ)⁻¹ℐ`. -/
@[mmp "def_tzn1_or_clean_part"]
public noncomputable abbrev cleanPart {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (f : W ⟶ B) (DW I : W.IdealSheafData) : W.IdealSheafData :=
  Resolution.idealColon I (monomialSaturation sB f DW I)

end MMP
