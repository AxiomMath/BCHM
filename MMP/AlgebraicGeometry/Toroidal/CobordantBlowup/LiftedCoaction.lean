module
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Mod
public import MMP.Attr

/-!
# The lifted torus action on the Rees algebra of a centre

Let `k` be a field, `W` a scheme that is log smooth over a base scheme `B`, and `T` a torus over
`k` acting on `W` by `act : T × W → W` (`IsLogAction`), with pullback of functions `act*`. Let `K`
be an ideal sheaf on `W` and `d` a positive integer such that `J = K^{1/d}` is a centre on `W`
(`IsToroidalCentre`) all of whose ideals of sections `J_e`, for `e ∈ ℤ` (`weightedSectionIdeal`),
are `T`-stable. Let `A(J) = ⨁_{e ∈ ℤ} J_e s^{-e} ⊆ 𝒪_W[s, s⁻¹]` be its Rees algebra
(`weightedReesAlgebra`), where `s` is a variable of degree `-1`, and let `λ` be the coordinate of
`𝔾ₘ = Spec k[λ, λ⁻¹]`. The *lifted action* of `T × 𝔾ₘ` on `Spec_W A(J)` is the action whose
coaction is the restriction to `A(J)` of the coaction on `𝒪_W[s, s⁻¹]` given by `act*` on `𝒪_W` and
by `s ↦ λ⁻¹ s`. It sends a homogeneous section `g s^{-e}`, with `g` a section of `J_e`, to
`act*(g) λ^e s^{-e}`.

## Main definitions

* `liftedCoaction G X U`: for an action `act : G ⊗ X ⟶ X` of a monoid object `G` on `X` and an open
  `U` of `X`, the coaction `Γ(X, U)[s, s⁻¹] → Γ(G × X, act⁻¹ U)[λ, λ⁻¹][s, s⁻¹]`,
  `∑ₙ fₙ sⁿ ↦ ∑ₙ act*(fₙ) λ⁻ⁿ sⁿ`, of `G × 𝔾ₘ` on `X × 𝔾ₘ = Spec_X 𝒪_X[s, s⁻¹]`.

## Implementation notes

* The acting object is any monoid object `G` of `Over S`, for a scheme `S`, acting on an object `X`
  of `Over S` (`CategoryTheory.ModObj`) by `act : G ⊗ X ⟶ X`, as in `IsLogAction`. The lifted
  action of `T × 𝔾ₘ` on `Spec_W A(J)` is the case where `G` is the torus `T` over `S = Spec k`, `X`
  is `W`, and `act` is the action of `T` on `W`.
* Laurent polynomials over a ring `R` are `LaurentPolynomial R`, with notation `R[T;T⁻¹]`, whose
  variable `T` is unrelated to the torus `T`. In `Γ(G × X, act⁻¹ U)[T;T⁻¹][T;T⁻¹]` the inner
  variable is `λ` and the outer one is `s`. For an open `V` of `G × X`, the ring
  `Γ(G × X, V)[λ, λ⁻¹]` is the ring of sections of `G × 𝔾ₘ × X` over `V × 𝔾ₘ`, so
  `liftedCoaction G X U` is the coaction of `G × 𝔾ₘ` written over `G × X`.
* The relative spectrum `Spec_W A(J)` is described, as in `weightedReesAlgebra`, by the sections
  `A(J)(U)` over the affine opens `U` of `W`; over such `U`, `Spec_W A(J)` is `Spec A(J)(U)`. The
  coaction of the lifted action on `Spec A(J)(U)` is the restriction of `liftedCoaction G X U` to
  `weightedReesAlgebra K d U`, so `liftedCoaction G X U` is defined on the ambient ring
  `Γ(X, U)[s, s⁻¹]` and does not depend on `K` or `d`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- For an action `act = ModObj.smul : G ⊗ X ⟶ X` of a monoid object `G` of `Over S` and an open
`U` of `X`, the coaction of `G × 𝔾ₘ` on `X × 𝔾ₘ` over `U`: the ring homomorphism
`Γ(X, U)[s, s⁻¹] → Γ(G × X, act⁻¹ U)[λ, λ⁻¹][s, s⁻¹]` (outer variable `s`, inner variable `λ`)
which is `act*` on coefficients and sends `s` to `λ⁻¹ s`, so that `g s^{-e} ↦ act*(g) λ^e s^{-e}`.
-/
@[mmp "def_tzn1_cb_lifted_action"]
public noncomputable def liftedCoaction {S : Scheme.{u}} (G : Over S) [MonObj G] (X : Over S)
    [ModObj G X] (U : X.left.Opens) :
    Γ(X.left, U)[T;T⁻¹] →+*
      Γ((G ⊗ X).left, (ModObj.smul (M := G) (X := X)).left ⁻¹ᵁ U)[T;T⁻¹][T;T⁻¹] :=
  eval₂ (C.comp (C.comp ((ModObj.smul (M := G) (X := X)).left.app U).hom))
    (Units.map (C : _ →+* _[T;T⁻¹][T;T⁻¹]).toMonoidHom (isUnit_T (-1)).unit * (isUnit_T 1).unit)

end MMP

end
