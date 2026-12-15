module
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr

/-!
# The gluing scheme of two maximal contact elements

Let `U` be a scheme, `ψ₁ ψ₂ : U ⟶ M` two morphisms and `Z ⊆ U` a closed subscheme on which `ψ₁`
and `ψ₂` agree. Then the diagonal of `Z` lifts to a morphism `Δ_Z : Z ⟶ U ×_{ψ₁, M, ψ₂} U`,
`z ↦ (z, z)`. Put `R_i := pr_i⁻¹(Z) ∖ Δ_Z(Z)` for `i = 1, 2`. The *gluing scheme* is the open
subscheme `W̄ := (U ×_{ψ₁, M, ψ₂} U) ∖ closure (R₁ ∪ R₂)`, with the two morphisms
`ψ := pr₁|_{W̄}` and `χ := pr₂|_{W̄}` to `U`.

In the toroidal setting of [ATW], `U` is an open subscheme of a log smooth scheme `(W, D_W)`,
`M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` is the model of a toroidal chart (`ToroidalChartOverBase`), the
`ψ_i` are étale morphisms over `V` pulling back the monomials `χ^q` and the coordinates `z_j`
(`j ≥ 2`) to the same functions and `D_W ∩ U` to the boundary of `M`, and `Z = V(x - y)` for
`x = ψ₁^* z₁` and `y = ψ₂^* z₁`; then `ψ₁|_Z = ψ₂|_Z`. The boundary of the gluing scheme is
`D_{W̄} := ψ⁻¹(D_W)`.

## Main definitions

* `gluingScheme ψ₁ ψ₂ I h`: the open subset `W̄` of `U ×_{ψ₁, M, ψ₂} U`.

## Implementation notes

* The construction only uses the morphisms `ψ₁, ψ₂ : U ⟶ M`, the closed subscheme `Z` and the
  equality `ψ₁|_Z = ψ₂|_Z`, so it is stated for arbitrary schemes `U`, `M`, an arbitrary closed
  subscheme `Z` of `U`, given by its ideal sheaf `I`, and with `ψ₁|_Z = ψ₂|_Z` as a hypothesis.
  The toroidal setting is the case `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`,
  `I = Scheme.IdealSheafData.ofIdealTop (Ideal.span {x - y})`, where the equality of the
  restrictions follows from the hypotheses on `ψ₁, ψ₂`.
* The scheme `W̄` is `(gluingScheme ψ₁ ψ₂ I h).toScheme`; the morphisms `ψ` and `χ` are
  `(gluingScheme ψ₁ ψ₂ I h).ι ≫ pullback.fst ψ₁ ψ₂` and
  `(gluingScheme ψ₁ ψ₂ I h).ι ≫ pullback.snd ψ₁ ψ₂`, and the boundary `D_{W̄}` is the
  scheme-theoretic preimage `Scheme.IdealSheafData.comap` of `D_W` under `ψ`.
* `Δ_Z` is `pullback.lift I.subschemeι I.subschemeι h`, and `pr_i⁻¹(Z)` is the preimage of the
  support `I.support` of the closed subscheme.

## References

* [ATW] D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal
  orbifolds*, arXiv:1709.03185
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- The *gluing scheme* of two morphisms `ψ₁ ψ₂ : U ⟶ M` agreeing on a closed subscheme
`Z ⊆ U` with ideal sheaf `I` (`h : ψ₁|_Z = ψ₂|_Z`): the open subset
`(U ×_{ψ₁, M, ψ₂} U) ∖ closure (R₁ ∪ R₂)` of the fibre product, where
`R_i = pr_i⁻¹(Z) ∖ Δ_Z(Z)` and `Δ_Z : Z ⟶ U ×_{ψ₁, M, ψ₂} U` is `z ↦ (z, z)`. -/
@[mmp "def_tzn1_mk_gluing_scheme"]
public noncomputable def gluingScheme {U M : Scheme.{u}} (ψ₁ ψ₂ : U ⟶ M) (I : U.IdealSheafData)
    (h : I.subschemeι ≫ ψ₁ = I.subschemeι ≫ ψ₂) : (pullback ψ₁ ψ₂).Opens :=
  ⟨(closure (((pullback.fst ψ₁ ψ₂).base ⁻¹' (I.support : Set U) \
      Set.range (pullback.lift I.subschemeι I.subschemeι h).base) ∪
    ((pullback.snd ψ₁ ψ₂).base ⁻¹' (I.support : Set U) \
      Set.range (pullback.lift I.subschemeι I.subschemeι h).base)))ᶜ,
    isClosed_closure.isOpen_compl⟩

end MMP
