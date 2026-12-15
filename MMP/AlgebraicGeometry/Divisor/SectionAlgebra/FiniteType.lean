module

public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.RelativeSectionAlgebra

/-!
# Finite generation of the section algebra of a divisor over a base

Let `π : X ⟶ U` be a morphism from a locally Noetherian normal scheme and `D` a divisor on `X`
with real (or rational) coefficients. The section algebra `R(π, D) = ⨁_{m ≥ 0} π_* 𝒪_X(⌊mD⌋)`
is an `𝒪_U`-algebra, and it is *finitely generated* if for every affine open `V ⊆ U` the
`𝒪_U(V)`-algebra `R(π, D)(V)` is finitely generated.

## Main definitions

* `DivisorWithCoeffs.SectionAlgebraFiniteType`: the section algebra `R(π, D)` is a finitely
  generated `𝒪_U`-algebra.

## Implementation notes

* The sections `R(π, D)(V)` are `DivisorWithCoeffs.sectionAlgebra π D V`, a `Γ(X, π⁻¹V)`-subalgebra
  of `𝒦_X(π⁻¹V)[t]`. Its `𝒪_U(V)`-algebra structure is the restriction of scalars along
  `π.app V : Γ(U, V) ⟶ Γ(X, π⁻¹V)`, so finite generation over `𝒪_U(V)` is `RingHom.FiniteType` of
  the composite `Γ(U, V) → Γ(X, π⁻¹V) → R(π, D)(V)`.
* Projectivity of `π` is part of the setting of [BCHM], Theorem 1.2(3), but is not needed to
  state the condition, and is not assumed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem 1.2(3)
-/

noncomputable section

open AlgebraicGeometry Opposite

universe u v

namespace MMP.Mori.DivisorWithCoeffs

variable {R : Type v} [Ring R] [LinearOrder R] [IsOrderedRing R] [FloorRing R]
  {X U : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

/-- The section algebra `R(π, D) = ⨁_{m ≥ 0} π_* 𝒪_X(⌊mD⌋)` of a divisor `D` along
`π : X ⟶ U` is *finitely generated*: for every affine open `V ⊆ U`, the sections `R(π, D)(V)`
form a finitely generated `𝒪_U(V)`-algebra, the scalars acting through `π.app V`. -/
@[expose, mmp "def_voc_finitely_generated"]
public def SectionAlgebraFiniteType (π : X ⟶ U) (D : DivisorWithCoeffs R X) : Prop :=
  ∀ V : U.Opens, IsAffineOpen V →
    RingHom.FiniteType ((algebraMap Γ(X, π ⁻¹ᵁ V) (D.sectionAlgebra π V)).comp (π.app V).hom)

end MMP.Mori.DivisorWithCoeffs

end
