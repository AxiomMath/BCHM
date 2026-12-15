module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.Defs
public import StacksFrontier.RingTheory.Henselian.Henselization.Defs

/-!
# Toroidal automorphisms at a fixed point

Let `X` be a scheme, `D ⊆ X` a closed subscheme and `h` an endomorphism of `X` fixing a point
`x`. Then `h` induces a ring endomorphism `h^*` of the local ring `𝒪_{X,x}`, hence of its
henselization `𝒪^h_{X,x}`. Write `𝔪` for the maximal ideal of `𝒪^h_{X,x}` and `𝔞` for the sum of
the minimal primes of `𝓘_D 𝒪^h_{X,x}`, the branches of `D` at `x` (`IdealSheafData.branches`);
`𝔞 = 0` when `x ∉ D`. The map `h` is *toroidal at `x` with respect to `D`* if `h^*` maps every
branch of `D` at `x` to itself and the map induced by `h^*` on `𝔪 ⧸ (𝔪^2 + 𝔞)` is the identity.

## Main definitions

* `IsToroidalEndomorphismAt h D x hx`: the endomorphism `h` of `X`, which fixes `x` by `hx`, is
  toroidal at `x` with respect to `D`.

## Implementation notes

* The henselization is characterized by its universal property, so the condition quantifies over
  every henselization `Rh` of `𝒪_{X,x}` (`IsLocalRing.IsHenselization` with the residue field of
  `𝒪_{X,x}`) and every ring endomorphism `σ` of `Rh` with
  `σ ∘ (𝒪_{X,x} → Rh) = (𝒪_{X,x} → Rh) ∘ h^*`; this `σ` is the map `h^*` of henselizations given
  by the universal property.
* Since `h x = x` holds only propositionally, `h^* : 𝒪_{X,x} → 𝒪_{X,x}` is the stalk map
  `𝒪_{X, h x} → 𝒪_{X,x}` precomposed with the canonical isomorphism `𝒪_{X,x} ≅ 𝒪_{X,h x}`.
* Once `σ` fixes every branch, it preserves `𝔪` and `𝔪^2 + 𝔞`, and the map it induces on
  `𝔪 ⧸ (𝔪^2 + 𝔞)` is the identity exactly when `σ a - a ∈ 𝔪^2 + 𝔞` for every `a ∈ 𝔪`, which is
  how the condition is stated.
* Abramovich and Karu take `X` of finite type over `ℂ`, `D` reduced, `x` closed and `h` an
  automorphism with `h(D) = D`. None of this is needed to state the condition, so `X` is any
  scheme, `D` any closed subscheme, `x` any point and `h` any endomorphism fixing `x`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- An endomorphism `h` of a scheme `X` with `h x = x` is *toroidal at `x`* with respect to a
closed subscheme `D` of `X` if, for every henselization `Rh` of the stalk of `X` at `x` and every
ring endomorphism `σ` of `Rh` extending the stalk map of `h`, `σ` maps every branch of `D` at `x`
to itself and `σ a - a ∈ 𝔪^2 + 𝔞` for every `a ∈ 𝔪`, where `𝔪` is the maximal ideal of `Rh` and
`𝔞` is the sum of the branches of `D` at `x`. -/
@[mmp "def_tzn1_qt_toroidal_automorphism"]
public def IsToroidalEndomorphismAt {X : Scheme.{u}} (h : X ⟶ X) (D : X.IdealSheafData) (x : X)
    (hx : h x = x) : Prop :=
  ∀ (Rh : Type u) [CommRing Rh] [IsLocalRing Rh] [Algebra (X.presheaf.stalk x) Rh]
    [IsLocalRing.IsHenselization (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) Rh]
    (σ : Rh →+* Rh),
    σ.comp (algebraMap (X.presheaf.stalk x) Rh) =
      (algebraMap (X.presheaf.stalk x) Rh).comp
        ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ h.stalkMap x).hom →
    (∀ 𝔭 ∈ IdealSheafData.branches D x Rh, 𝔭.map σ = 𝔭) ∧
      ∀ a ∈ IsLocalRing.maximalIdeal Rh,
        σ a - a ∈ IsLocalRing.maximalIdeal Rh ^ 2 ⊔ sSup (IdealSheafData.branches D x Rh)

end MMP
