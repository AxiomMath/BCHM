module
public import MMP.Formalized.lem_tsr_toric_variety_normal

/-!
# Normality of schemes étale over a fibre product with an affine toric variety

A scheme admitting an étale morphism to the fibre product of a morphism out of an affine toric
variety of a salient rational polyhedral cone and a smooth morphism with a common codomain is
normal.

## Main results

* `MMP.PointedCone.IsRationalPolyhedral.isNormal_of_etale_pullback_affineToricVariety`: a scheme
  with an étale morphism to the fibre product of a morphism out of an affine toric variety and a
  smooth morphism is normal.
-/

open TensorProduct AlgebraicGeometry CategoryTheory Limits

public section

namespace MMP

universe u

/-- For a salient rational polyhedral cone `σ`, a morphism `f` from the affine toric variety of
`σ` to a scheme `S` and a smooth morphism `z : V ⟶ S`, every scheme `W` with an étale morphism to
`pullback f z` is normal. -/
@[mmp "lem_tsr_tor_chart_normal"]
public theorem PointedCone.IsRationalPolyhedral.isNormal_of_etale_pullback_affineToricVariety
    {k : Type u} [Field k] {𝕜 : Type*} {M : Type u} {N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) {S V W : Scheme.{u}}
    (f : affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ S) (z : V ⟶ S) [Smooth z]
    (g : W ⟶ pullback f z) [Etale g] :
    IsNormal W := by
  haveI : IsNormal (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k p hσ hσs
  haveI : Smooth (pullback.fst f z) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback f z).flip ‹_›
  haveI : IsNormal (pullback f z) := isNormal_of_smooth (pullback.fst f z)
  exact isNormal_of_etale g

end MMP

end
