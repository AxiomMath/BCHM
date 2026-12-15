module
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import MMP.Attr
public import MMP.Formalized.def_tzn1_toric_monoid

/-!
# The affine toric variety of a toric monoid

Let `Q` be a toric monoid (`IsToricAddMonoid`) and `k` a coefficient ring. The *affine toric
variety* of `Q` is `𝔸_Q = Spec k[Q]`, the spectrum of the monoid algebra, whose *monomials* are the
elements `χ^q` (`q ∈ Q`). Its *torus* is `T_Q = Spec k[Qᵍᵖ]`, mapped to `𝔸_Q` by the morphism
induced by `Q → Qᵍᵖ`; it is an open subscheme of `𝔸_Q`. The *toric boundary* `∂𝔸_Q` is the
reduced closed subscheme of `𝔸_Q` with support `𝔸_Q ∖ T_Q`.

## Main definitions

* `monoidToricBoundary`: the ideal sheaf on `Spec k[Q]` of the toric boundary `∂𝔸_Q`.

## Implementation notes

The scheme `𝔸_Q` is `Spec (CommRingCat.of (AddMonoidAlgebra k Q))` and the monomial `χ^q` is
`AddMonoidAlgebra.of' k Q q`. The group completion `Qᵍᵖ` is `Algebra.GrothendieckAddGroup Q`, the
torus is `Spec (CommRingCat.of (AddMonoidAlgebra k (Algebra.GrothendieckAddGroup Q)))`, and the
inclusion `T_Q → 𝔸_Q` is `Spec.map` of
`AddMonoidAlgebra.mapDomainRingHom k Algebra.GrothendieckAddGroup.of`.

A closed subscheme of `𝔸_Q` is recorded by its quasi-coherent ideal sheaf; the reduced closed
subscheme on a closed subset `Z` has ideal sheaf
`AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal Z`, so the scheme `∂𝔸_Q` is
`(monoidToricBoundary k Q).subscheme` with closed immersion `(monoidToricBoundary k Q).subschemeι`.

In [ATW_relative] `Q` is toric and `k = ℂ`; `monoidToricBoundary k Q` is defined for every
commutative monoid `Q` and every commutative ring `k`. For an arbitrary `Q` the image of the torus
need not be open, so the support is taken to be the closure of `𝔸_Q ∖ T_Q`. When `Q` is finitely
generated, in particular when `Q` is toric, the torus is the principal open set `D(χ^{q₀})` for
`q₀` the sum of a finite generating set, so `𝔸_Q ∖ T_Q` is already closed and the closure changes
nothing.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open AlgebraicGeometry

@[expose] public section

namespace MMP

universe u

/-- The *toric boundary* `∂𝔸_Q` of `𝔸_Q = Spec k[Q]`: the vanishing ideal sheaf of the closure
of the complement of the image of the torus `Spec k[Qᵍᵖ] → Spec k[Q]` induced by `Q → Qᵍᵖ`. For
finitely generated `Q` this complement is already closed. The scheme `∂𝔸_Q` is
`(monoidToricBoundary k Q).subscheme`. -/
@[mmp "def_tzn1_affine_toric"]
public noncomputable def monoidToricBoundary (k : Type u) [CommRing k] (Q : Type u)
    [AddCommMonoid Q] : (Spec (.of (AddMonoidAlgebra k Q))).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨closure (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ, isClosed_closure⟩

end MMP

end
