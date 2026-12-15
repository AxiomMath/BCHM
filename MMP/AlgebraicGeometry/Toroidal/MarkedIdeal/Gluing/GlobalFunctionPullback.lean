module
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.GluingScheme

/-!
# Pullbacks of a global function to the gluing scheme agree

Let `ψ₁ ψ₂ : U ⟶ M` be two morphisms of schemes and `I` the ideal sheaf of a closed subscheme
`Z ⊆ U` on which they agree, with `h : ψ₁|_Z = ψ₂|_Z`. Let `W̄ = gluingScheme ψ₁ ψ₂ I h` be the
gluing scheme of [ATW17], an open subscheme of `U ×_{ψ₁, M, ψ₂} U`, with `ψ = pr₁|_{W̄}` and
`χ = pr₂|_{W̄}`. For a global function `z` on `M`, put `x := ψ₁^* z` and `y := ψ₂^* z`. Then
`ψ^* x = χ^* y`, because `ψ₁ ∘ pr₁ = ψ₂ ∘ pr₂` on `U ×_{ψ₁, M, ψ₂} U`.

## Main results

* `gluingScheme_appTop_fst_eq_appTop_snd`: `ψ^* (ψ₁^* z) = χ^* (ψ₂^* z)`.

## Implementation notes

* The result is stated for an arbitrary global function `z : Γ(M, ⊤)`. Pullback of global
  functions is `Scheme.Hom.appTop`, so `x` and `y` are `ψ₁.appTop z` and `ψ₂.appTop z`.

## References

* [ATW17] D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal
  orbifolds*, arXiv:1709.03185
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- On the gluing scheme `W̄ = gluingScheme ψ₁ ψ₂ I h`, with `ψ = pr₁|_{W̄}` and
`χ = pr₂|_{W̄}`, the pullbacks `x = ψ₁^* z` and `y = ψ₂^* z` of a global function `z` on `M`
satisfy `ψ^* x = χ^* y`. -/
@[mmp "lem_tzn1_mk_gluing_parameters"]
public theorem gluingScheme_appTop_fst_eq_appTop_snd {U M : Scheme.{u}} (ψ₁ ψ₂ : U ⟶ M)
    (I : U.IdealSheafData) (h : I.subschemeι ≫ ψ₁ = I.subschemeι ≫ ψ₂) (z : Γ(M, ⊤)) :
    ((gluingScheme ψ₁ ψ₂ I h).ι ≫ pullback.fst ψ₁ ψ₂).appTop (ψ₁.appTop z) =
      ((gluingScheme ψ₁ ψ₂ I h).ι ≫ pullback.snd ψ₁ ψ₂).appTop (ψ₂.appTop z) := by
  simp only [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
    pullback.condition]

end MMP
