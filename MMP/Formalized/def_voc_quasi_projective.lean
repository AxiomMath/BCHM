module

public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Projective

/-!
# Quasi-projective varieties

A variety `X` over a field `k` is *quasi-projective* if for some `N ≥ 0` there is an immersion
of `k`-schemes `X ⟶ ℙᴺ_k`, i.e. a closed immersion into an open subscheme of `ℙᴺ_k`.

## Main definitions

* `Mori.IsQuasiProjectiveVariety k f`: the variety `f : X ⟶ Spec k` is quasi-projective.

## Implementation notes

`Mori.IsQuasiProjectiveVariety` is `AlgebraicGeometry.IsQuasiProjectiveVariety`, which is
`AlgebraicGeometry.IsVariety k f ∧ AlgebraicGeometry.IsQuasiProjective f`
(`AlgebraicGeometry.isQuasiProjectiveVariety_iff`), where `IsQuasiProjective f` asks for a
`f`-relatively ample invertible sheaf. Over the affine base `Spec k`,
`AlgebraicGeometry.isQuasiProjective_iff_isHQuasiProjective_of_isAffine` identifies
`IsQuasiProjective f` with `AlgebraicGeometry.IsHQuasiProjective f`: there are `n` and a
quasi-compact immersion `i : X ⟶ ℙⁿ_k` over `Spec k`. Quasi-compactness of `i` is automatic since
`X` is of finite type over `k` and `ℙⁿ_k` is Noetherian, so `IsHQuasiProjective f` amounts to the
existence of an immersion `X ⟶ ℙⁿ_k`.

[BCHM10] works over `ℂ`; `Mori.IsQuasiProjectiveVariety` takes the field `k` as a parameter,
and a quasi-projective variety in [BCHM10] is an `f` with `Mori.IsQuasiProjectiveVariety ℂ f`.

## References

* [BCHM10, §3.1]
-/

universe u

open AlgebraicGeometry

namespace MMP.Mori

/-- A variety `f : X ⟶ Spec k` is *quasi-projective* if it admits an immersion into some
projective space `ℙᴺ_k` over `Spec k`; equivalently, `X` carries an ample invertible sheaf. -/
@[mmp "def_voc_quasi_projective"]
public abbrev IsQuasiProjectiveVariety (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : Prop :=
  AlgebraicGeometry.IsQuasiProjectiveVariety k f

end MMP.Mori
