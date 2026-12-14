module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.ProjectiveSpectrum.RelativeProjDegreeOne

/-!
# Sections of a quasi-coherent module over a principal open of a qcqs scheme

Let `X` be a quasi-compact and quasi-separated scheme, `F` a quasi-coherent `𝒪_X`-module and
`f ∈ Γ(X, 𝒪_X)`. The restriction map `Γ(X, F) → Γ(X_f, F)` to the principal open
`X_f = X.basicOpen f` exhibits `Γ(X_f, F)` as the localization `Γ(X, F)_f`, as
`Γ(X, 𝒪_X)`-modules.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isLocalizedModule_restrict_basicOpen_of_qcqs`: the
  restriction `Γ(X, F) → Γ(X_f, F)` is a localization away from `f`.

## Implementation notes

The `Γ(X, 𝒪_X)`-module structure on `Γ(X_f, F)` is the one obtained by restriction of scalars
along the restriction map `Γ(X, 𝒪_X) → Γ(X_f, 𝒪_X)`; the restriction of sections is linear for
it by `AlgebraicGeometry.Scheme.Modules.map_smul`. The statement that the induced map
`Γ(X, F)_f → Γ(X_f, F)` is an isomorphism of `Γ(X, 𝒪_X)_f`-modules is expressed by
`IsLocalizedModule.Away f`.

## References

* [Stacks Project, Tag 01P7](https://stacks.math.columbia.edu/tag/01P7)
-/

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Modules

/-- On a quasi-compact quasi-separated scheme `X`, for a quasi-coherent `𝒪_X`-module `F` and a
global function `f`, the restriction `Γ(X, F) → Γ(X_f, F)` is a localization away from `f`:
it induces an isomorphism `Γ(X, F)_f ≅ Γ(X_f, F)` of `Γ(X, 𝒪_X)_f`-modules. -/
@[mmp "lem_bsl_free_part_free_qcqs_sections"]
public theorem isLocalizedModule_restrict_basicOpen_of_qcqs {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (F : X.Modules) [F.IsQuasicoherent] (f : Γ(X, ⊤)) :
    letI : Module Γ(X, ⊤) Γ(F, X.basicOpen f) :=
      Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
    IsLocalizedModule.Away f
      ({ toFun := F.presheaf.map (homOfLE (X.basicOpen_le f)).op
         map_add' := map_add _
         map_smul' := fun r x => F.map_smul (homOfLE (X.basicOpen_le f)) r x } :
        Γ(F, ⊤) →ₗ[Γ(X, ⊤)] Γ(F, X.basicOpen f)) := by
  exact Stacks.AlgebraicGeometry.QcqsLocalization.isLocalizedModule_restrictₗ_of_qcqs F
    (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ) f rfl _

end AlgebraicGeometry.Scheme.Modules
