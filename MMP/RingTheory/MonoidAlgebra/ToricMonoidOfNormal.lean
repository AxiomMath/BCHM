module
public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebra
public import MMP.Analysis.Convex.RationalCone.Saturation
public import MMP.Analysis.Convex.RationalCone.ToricMonoid
public import MMP.Analysis.Convex.RationalCone.SubmonoidDualCone
public import MMP.Analysis.Convex.RationalCone.SaturationEqToricMonoid
public import MMP.RingTheory.MonoidAlgebra.SaturatedOfNormal
public import MMP.AlgebraicGeometry.StalkValuationRing

/-!
# Normal monoid charts are toric

Let `M` be a lattice with dual lattice `N`, and let `S ⊆ M` be a finitely generated submonoid such
that every element of `M` is a difference of two elements of `S`. Write `σ_S = S^∨ ⊆ N_ℝ` for the
dual cone of `S`; it is a strictly convex rational polyhedral cone
(`AddSubmonoid.isRationalPolyhedral_dualConeBaseChange_and_salient`). If the affine scheme
`Spec k[S]` of the semigroup algebra is normal, then `S = P_{σ_S} = σ_S^∨ ∩ M`, so that `Spec k[S]`
is the affine toric variety of `σ_S`.

Indeed, normality of `Spec k[S]` forces `S` to be saturated, `S = sat(S)`, and `sat(S) = P_{σ_S}`
by `AddSubmonoid.nsmulSaturation_eq_toricMonoid`.

## Main results

* `AddSubmonoid.eq_toricMonoid_of_isNormal`: if `S ⊆ M` is finitely generated, `S - S = M` and
  `Spec k[S]` is normal, then `S = P_{σ_S}`.

## Implementation notes

The lattices are a finite free `ℤ`-module `M` and a group `N` perfectly paired with it by
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, as in `AddSubmonoid.nsmulSaturation_eq_toricMonoid`. The cone
`σ_S ⊆ 𝕜 ⊗[ℤ] N` is `dualConeBaseChange 𝕜 p (TensorProduct.mk ℤ 𝕜 M 1 '' S)`, with the real numbers
replaced by an arbitrary linearly ordered field `𝕜`. The semigroup algebra `k[S]` is
`supportedSubalgebra k S`; [CLS11] works over `ℂ`, and the statement holds over any field `k`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.3
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §2.1
-/

open TensorProduct AlgebraicGeometry

public section

namespace MMP

namespace AddSubmonoid

/-- If `S` is a finitely generated submonoid of a lattice `M` (perfectly paired with `N` by `p`)
such that every element of `M` is a difference of two elements of `S`, and the affine scheme
`Spec k[S]` is normal, then `S` is the monoid `P_{σ_S}` of lattice points of the dual of the cone
`σ_S = S^∨ ⊆ 𝕜 ⊗[ℤ] N`. -/
@[mmp "lem_tsr_res2_saturated_chart"]
public theorem eq_toricMonoid_of_isNormal {k 𝕜 M N : Type*} [Field k] [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {S : _root_.AddSubmonoid M}
    (hS : S.FG) (hSM : ∀ m : M, ∃ s ∈ S, ∃ s' ∈ S, m = s - s')
    [IsNormal (Spec (CommRingCat.of (supportedSubalgebra k S)))] :
    S = toricMonoid 𝕜 p
      (dualConeBaseChange 𝕜 p (TensorProduct.mk ℤ 𝕜 M 1 '' (S : Set M)) :
        Set (𝕜 ⊗[ℤ] N)) := by
  have h := nsmulSaturation_eq_self_of_isNormal (R := k) hSM
  rw [← nsmulSaturation_eq_toricMonoid (𝕜 := 𝕜) p hS, h]

end AddSubmonoid

end MMP

end
