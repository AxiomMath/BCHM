module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesAlgebra

/-!
# The Euler derivation of a cobordant blow-up

Let `k` be a field, let `𝔾ₘ = Spec k[λ, λ⁻¹]` act on a `k`-scheme `X` by `a : 𝔾ₘ × X → X`, and let
`pr : 𝔾ₘ × X → X` be the projection. A section `x` of `𝒪_X` over an open `V` is *homogeneous of
degree* `e ∈ ℤ` if `a^*(x) = λ^e · pr^*(x)` on `a⁻¹(V) ∩ pr⁻¹(V)`. The *Euler derivation* of `X` is
the `k`-derivation `ξ` of `𝒪_X` which multiplies every homogeneous section of degree `e` by `e`.

Let `W` be a `k`-scheme, `K ⊆ 𝒪_W` a quasi-coherent ideal sheaf and `d` a natural number, and let
`σ : W' → W` be the cobordant blow-up of `W` along the centre `J = K^{1/d}`, with exceptional
coordinate `s` (`IsCobordantBlowup`). Let `J_e ⊆ 𝒪_W` (`e ∈ ℤ`) be the ideal of sections of weight
`e` of `J` (`weightedSectionIdeal`), and `A(J) = ⨁_e J_e s^{-e}` the Rees algebra of `J`
(`weightedReesAlgebra`). Over an affine open `U` of `W`, the element `g s^{-e}` (`g ∈ J_e(U)`) of
`A(J)(U)` is a homogeneous section of degree `e` of `σ⁻¹(U) ⊆ Spec A(J)(U)`, which the Euler
derivation of `W'` multiplies by `e`.

## Main definitions

* `IsEulerDerivation ξ`: the `k`-derivation `ξ` of `𝒪_X` is the Euler derivation of the action of
  `𝔾ₘ` on the `k`-scheme `X`.

## Implementation notes

* The scheme `X` is an object of `Over (Spec k)` with an action (`CategoryTheory.ModObj`) of
  `𝔾ₘ`, the group scheme of the Hopf algebra `k[T, T⁻¹]` with coordinate `λ = T`, as in
  `IsCobordantBlowup`; the cobordant blow-up is the case `X = W'` over `Spec k` through
  `W' → W → Spec k`. A `k`-derivation of `𝒪_X` is a derivation
  `(PresheafOfModulesOfCommRing.unit X.left.presheaf).Derivation X.hom.c`, relative to the
  structure morphism `X → Spec k`.
* The definition is a property of a derivation, as `IsCobordantBlowup` is a property of the data
  `(W', σ, s)`.
* The condition is imposed on every open `V` of `X`, not only, for a cobordant blow-up, on the
  opens `σ⁻¹(U)` with `U` an affine open of `W`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal
  compactification*][wlodarczyk2020]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Opposite

universe u

namespace MMP

/-- The `k`-derivation `ξ` of `𝒪_X` is the *Euler derivation* of the action `a : 𝔾ₘ × X → X`
(a `CategoryTheory.ModObj` instance) of `𝔾ₘ = Spec k[λ, λ⁻¹]` on the `k`-scheme `X`: it multiplies
by `e` every section `x` of `𝒪_X` over an open `V` which is homogeneous of degree `e`, i.e.
satisfies `a^*(x) = λ^e · pr^*(x)` on `a⁻¹(V) ∩ pr⁻¹(V)`, with `pr : 𝔾ₘ × X → X` the
projection. -/
@[mmp "def_tzn1_cb_euler"]
public def IsEulerDerivation {k : Type u} [Field k] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) X]
    (ξ : (PresheafOfModulesOfCommRing.unit X.left.presheaf).Derivation X.hom.c) : Prop :=
  ∀ (V : X.left.Opens) (e : ℤ) (x : Γ(X.left, V)),
    let a := (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := X)).left
    let pr := (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) X).left
    let χ := (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) X).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e))
    let O := a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V
    (a.app V x |_ O) = (χ |_ O) * (pr.app V x |_ O) →
      ξ.d (X := op V) x = (e : Γ(X.left, V)) * x

end MMP

end
