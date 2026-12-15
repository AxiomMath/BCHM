module
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.FiniteType

/-!
# Finite generation of the section algebra descends along a finite base change of the base

Let `π̃ : X ⟶ Ũ` be a morphism from a locally Noetherian normal scheme, `ν : Ũ ⟶ U` a finite
morphism and `D` a divisor on `X` with real (or rational) coefficients. If the section algebra
`R(π̃, D) = ⨁_{m ≥ 0} π̃_* 𝒪_X(⌊mD⌋)` is finitely generated over `Ũ`, then
`R(π̃ ≫ ν, D)` is finitely generated over `U`. Indeed, for an affine open `V ⊆ U` the preimage
`ν⁻¹V` is affine, `Γ(Ũ, ν⁻¹V)` is a finitely generated `Γ(U, V)`-algebra, and the sections of
`R(π̃ ≫ ν, D)` over `V` are those of `R(π̃, D)` over `ν⁻¹V`, since `(π̃ ≫ ν)⁻¹V = π̃⁻¹(ν⁻¹V)`;
finite generation is transitive in towers.

## Main results

* `DivisorWithCoeffs.SectionAlgebraFiniteType.comp`: if `R(π̃, D)` is finitely generated over
  `Ũ` and `ν : Ũ ⟶ U` is affine and locally of finite type, then `R(π̃ ≫ ν, D)` is finitely
  generated over `U`.

## Implementation notes

[BCHM] states this for a quasi-projective variety `U`, a normal variety `X`, a finite morphism `ν`
from a normal variety `Ũ`, projective morphisms `π : X ⟶ U` and `π̃ : X ⟶ Ũ` with `ν ∘ π̃ = π`,
and an `ℝ`-divisor. Here `π` is taken to be the composite `π̃ ≫ ν`. Only the finiteness of `ν`
enters, and only through two of its consequences: `ν` is affine, and `ν` is locally of finite type
(both instances of `AlgebraicGeometry.IsFinite`), so that `Γ(Ũ, ν⁻¹V)` is a finitely generated
`Γ(U, V)`-algebra for affine `V`. Projectivity, normality of `Ũ` and the variety hypotheses are not
used. The coefficients lie in any ordered ring with a floor, as in
`DivisorWithCoeffs.SectionAlgebraFiniteType`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u v

namespace MMP.Mori.DivisorWithCoeffs

/-- **Finite generation descends along a finite morphism of bases.** Let `π̃ : X ⟶ Ũ` be a
morphism from a locally Noetherian normal scheme, `D` a divisor on `X`, and `ν : Ũ ⟶ U` an affine
morphism locally of finite type (for instance a finite morphism). If `R(π̃, D)` is finitely
generated over `Ũ`, then `R(π̃ ≫ ν, D)` is finitely generated over `U`. -/
@[mmp "lem_bmn_normal_base_fg"]
public theorem SectionAlgebraFiniteType.comp
    {R : Type v} [Ring R] [LinearOrder R] [IsOrderedRing R] [FloorRing R]
    {X Ũ U : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] {π' : X ⟶ Ũ}
    {D : DivisorWithCoeffs R X} (hD : D.SectionAlgebraFiniteType π')
    (ν : Ũ ⟶ U) [IsAffineHom ν] [LocallyOfFiniteType ν] :
    D.SectionAlgebraFiniteType (π' ≫ ν) := by
  intro V hV
  have hV' : IsAffineOpen (ν ⁻¹ᵁ V) := hV.preimage ν
  have h1 := hD _ hV'
  have h2 : (ν.app V).hom.FiniteType := by
    have := ν.finiteType_appLE hV hV' le_rfl
    simpa [Scheme.Hom.appLE] using this
  exact h1.comp h2

end MMP.Mori.DivisorWithCoeffs
