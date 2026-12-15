module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Resolution.MaximalContact.Derivative

/-!
# Absolute logarithmic derivations

Let `k` be a field, let `B` be a `k`-scheme with structure morphism `sB : B ⟶ Spec k`, and let `W`
be a `B`-scheme with structure morphism `f` and boundary `DW`. The sheaf `𝒟_W` of *absolute
logarithmic derivations* consists of the `k`-derivations `δ` of `𝒪_W` that map the ideal sheaf
`ℐ_DW` of the boundary into itself. No condition is imposed on the restriction of `δ` to `f⁻¹ 𝒪_B`.

## Main definitions

* `absoluteLogDerivations`: the sections `𝒟_W(V)` over an affine open `V ⊆ W`, as a
  `Γ(W, V)`-submodule of the `k`-derivations of `Γ(W, V)`.

## Implementation notes

* `W` is a `k`-scheme through `f ≫ sB`, and `Γ(W, V)` is a `k`-algebra through it. On an affine
  open `V`, a `k`-derivation of `𝒪_W` is the same as a `k`-derivation of the ring `Γ(W, V)`, since
  derivations extend uniquely to localizations. A quasi-coherent ideal sheaf is determined by its
  sections over affine opens, and the affine opens form a basis of the topology, so `𝒟_W` is given
  by its sections over affine opens.
* `𝒟_W(V)` is the module of logarithmic derivations along `DW` of the `k`-scheme `W` with
  structure morphism `f ≫ sB`, and the definition is an abbreviation for
  `Resolution.logDerivations`, and `Resolution.mem_logDerivations_iff` describes membership.
* The definition does not assume that `W` is log smooth over `B` (`IsLogSmoothOver`).
  The source [ATW_relative] works over `k = ℂ`; here `k` is an arbitrary field.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- The sections `𝒟_W(V)` of the sheaf of *absolute logarithmic derivations* of a `B`-scheme `W`
with structure morphism `f` and boundary `DW`, `B` lying over a field `k` by `sB`, over an
affine open `V ⊆ W`: the `k`-derivations `δ` of `Γ(W, V)` with `δ(ℐ_DW(V)) ⊆ ℐ_DW(V)`. -/
@[mmp "def_tzn1_or_absolute_derivations"]
public noncomputable abbrev absoluteLogDerivations {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (f : W ⟶ B) (DW : W.IdealSheafData) (V : W.affineOpens) :
    letI := MMP.Mori.sectionAlgebra (f ≫ sB) V.1
    Submodule Γ(W, V) (Derivation k Γ(W, V) Γ(W, V)) :=
  Resolution.logDerivations (f ≫ sB) DW V

end MMP
