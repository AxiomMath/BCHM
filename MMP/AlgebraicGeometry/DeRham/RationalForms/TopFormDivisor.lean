module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator
public import MMP.AlgebraicGeometry.Divisor.Canonical.Basic

/-!
# Rational top forms with a prescribed divisor

Let `X` be a normal variety of dimension `n` over a field `k`, with function field `K = k(X)`,
generic point `η` and smooth locus `X_sm`, and let `Ω^n_K = ⋀ⁿ_K Ω_{K/k}`. For an open
`U ⊆ X_sm`, the map `ε_U : Ω^n_{X_sm/k}(U) → Ω^n_K` sends a section to its germ at `η`, followed
by the canonical map `⋀ⁿ Ω_{𝒪_{X,η}/k} → Ω^n_K`, using `𝒪_{X,η} = K`. A nonzero `θ ∈ Ω^n_K`
*has divisor* `D`, written `div(θ) = D`, if for every nonempty open `U ⊆ X_sm` the sets
`{φ θ : φ ∈ 𝒪_X(D)(U)}` and `ε_U(Ω^n_{X_sm/k}(U))` coincide.

## Main definitions

* `Mori.RationalTopForms.HasDivisor`: the rational top form `θ` has divisor `D`.

## Implementation notes

In Kollár–Mori, `X` is a complex variety. `Mori.RationalTopForms.HasDivisor` is stated over any
field `k`, for an integral, locally Noetherian, normal scheme `X` over `k`. The divisorial sheaf
`Mori.Divisor.divisorialSheaf` is defined on every integral, locally Noetherian, normal scheme. The
degree `n` is a parameter; Kollár–Mori treat the case `n = dim X`.

The sheaf `Ω^n_{X_sm/k}` is `Mori.canonicalSheaf`, a sheaf on the scheme `X_sm`, so an open
`U ⊆ X_sm` is an open of the scheme `X_sm`, and its image in `X` is `(smoothLocus sX).ι ''ᵁ U`. The
map `ε_U` is the germ at the point `y` of `X_sm` lying over `η`, followed by
`Positivity.formsGermFF`. The point `y` lies in every nonempty open of `X_sm`.
`Mori.RationalTopForms.HasDivisor` quantifies over the opens `U` and the points `y ∈ U` over `η`:
an empty `U` contains no point over `η`, and a nonempty `U` contains exactly one point over `η`.

A section `φ` of `𝒪_X(D)` over an open `W` of `X` is an element of `𝒦_X(W)`; for integral `X` and
`W ≠ ∅` restriction identifies `𝒦_X(X) ≅ k(X)` with `𝒦_X(W)`, and `φ θ` is the product of `θ`
with the image of `φ` in `k(X)`. For `W ≠ ∅`, `{φ θ : φ ∈ 𝒪_X(D)(W)}` is the set of `f • θ` for
`f ∈ k(X)` whose restriction to `W` lies in `Mori.Divisor.divisorialSubmodule`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*], Notation 0.4
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] {sX : X ⟶ Spec (.of k)} {n : ℕ}

/-- **The divisor of a rational top form.** A rational `n`-form `θ ∈ Ω^n_{k(X)/k}` on a normal
integral scheme `X` over `k` *has divisor* `D`, written `div(θ) = D`, if `θ ≠ 0` and for every
nonempty open `U` of the smooth locus `X_sm` the set `{φ θ : φ ∈ 𝒪_X(D)(U)}` equals the image
`ε_U(Ω^n_{X_sm/k}(U))`, where `ε_U` sends a section of `Ω^n_{X_sm/k}` over `U` to its germ at the
point `y` of `X_sm` lying over the generic point `η` of `X`, mapped to `Ω^n_{k(X)/k}`. -/
@[expose, mmp "def_tsr_form_divisor"]
public def RationalTopForms.HasDivisor (θ : RationalTopForms sX n) (D : Divisor X) : Prop :=
  θ ≠ 0 ∧
    ∀ (U : (smoothLocus sX).toScheme.Opens) (y : (smoothLocus sX).toScheme) (hy : y ∈ U),
      y.1 = genericPoint X →
      {σ : RationalTopForms sX n | ∃ f : X.functionField,
          (rationalFunctionsPresheaf X).map
              (homOfLE le_top : (smoothLocus sX).ι ''ᵁ U ⟶ ⊤).op
              ((rationalFunctionsPresheafTopEquiv X).symm
                ((rationalFunctionsEquivFunctionField X).symm f)) ∈
            D.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U) ∧
          σ = f • θ} =
        Set.range fun ω : Γ(canonicalSheaf sX n, U) =>
          (MMP.Positivity.formsGermFF sX (smoothLocus sX) n y
            (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
              ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf
              U y hy ω) : RationalTopForms sX n)

end MMP.Mori
