module
public import MMP.Formalized.lem_tzn1_affine_toric_normal
public import Mathlib.AlgebraicGeometry.AffineSpace
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal

/-!
# Normality of the model of a toroidal chart

Let `k` be a field. For a commutative monoid `P` write `k[P]` for its monoid algebra over `k`, and
put `𝔸^r = Spec k[ℕ^r]` and `𝔸_Q = Spec k[Q]`. Let `V` be an open subscheme of a `k`-scheme with a
smooth morphism `u : V → 𝔸^r` (a base chart, `IsBaseChart`), let `Q` be a toric monoid, let
`θ : ℕ^r → Q` be a monoid homomorphism and let `m ≥ 0`. A toroidal chart (`ToroidalChartOverBase`)
with data `u`, `θ` and `m` is modelled on the scheme `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. The scheme `M` is
normal: the base change `V ×_{𝔸^r} 𝔸_Q → 𝔸_Q` of the smooth morphism `u` is smooth, hence `M → 𝔸_Q`
is smooth; the affine toric variety `𝔸_Q` is normal
(`isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra`); and a scheme smooth over a
normal scheme is normal.

## Main results

* `isNormal_affineSpace_pullback_of_smooth`: for a smooth morphism `g : X ⟶ Spec k[P]`, a
  homomorphism `θ : P → Q` into a toric monoid and a finite type `n`, the scheme
  `𝔸(n; X ×_{Spec k[P]} Spec k[Q])` is normal. Taking `X = V`, `g = u`, `P = ℕ^r` and `n = Fin m`
  gives the normality of the model `M` of a toroidal chart.

## Implementation notes

Normality of `M` uses only that `u : V → 𝔸^r` is smooth and that `Q` is toric, so
`isNormal_affineSpace_pullback_of_smooth` is stated for an arbitrary smooth morphism
`g : X ⟶ Spec k[P]` to the spectrum of any commutative monoid algebra, an arbitrary homomorphism
`θ : P →+ Q` and an arbitrary finite set of extra coordinates. The structure
`ToroidalChartOverBase` takes `𝔸_Q = Spec k[Q]`, takes the morphism `𝔸_Q → Spec k[P]` to be
`Spec.map` of `AddMonoidAlgebra.mapDomainRingHom k θ`, and realises the product with `𝔸^m` as the
relative affine space `𝔸(n; -)`. Normality of a scheme is `AlgebraicGeometry.IsNormal`: every stalk
is an integrally closed domain. The base field `k` is an arbitrary field; [AK00] works over `ℂ`.

## References

* [AK00] D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math.
  139 (2000), 241–273.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- Relative affine space over a normal scheme is normal. -/
private lemma isNormal_affineSpace_of_isNormal (n : Type u) [Finite n] (Y : Scheme.{u})
    [IsNormal Y] : IsNormal 𝔸(n; Y) :=
  isNormal_of_smooth (𝔸(n; Y) ↘ Y)

/-- **The model of a toroidal chart is normal.** If `g : X ⟶ Spec k[P]` is smooth, `Q` is a
toric monoid and `θ : P →+ Q`, then for every finite type `n` the scheme
`𝔸(n; X ×_{Spec k[P]} Spec k[Q])` is normal. For a base chart `u : V ⟶ 𝔸^r`, taking `P = ℕ^r` and
`n = Fin m` gives the normality of the model `V ×_{𝔸^r} 𝔸_Q × 𝔸^m` of a toroidal chart. -/
@[mmp "lem_tzn1_model_normal"]
public theorem isNormal_affineSpace_pullback_of_smooth {k : Type u} [Field k] {P Q : Type u}
    [AddCommMonoid P] [AddCommMonoid Q] [IsToricAddMonoid Q] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of (AddMonoidAlgebra k P))) [Smooth g] (θ : P →+ Q) (n : Type u) [Finite n] :
    IsNormal 𝔸(n; pullback g
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) := by
  obtain ⟨_, _, _⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  haveI : IsNormal (Spec (.of (AddMonoidAlgebra k Q))) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  haveI : Smooth (pullback.snd g
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback g _) ‹_›
  haveI : IsNormal (pullback g
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) :=
    isNormal_of_smooth (pullback.snd _ _)
  exact isNormal_affineSpace_of_isNormal n _

end MMP
