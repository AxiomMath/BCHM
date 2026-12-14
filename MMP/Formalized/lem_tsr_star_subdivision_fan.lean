module
public import Mathlib
public import MMP.Attr
public import MMP.Formalized.def_tsr_projective_subdivision
public import MMP.Formalized.def_tsr_star_subdivision
public import MMP.Formalized.lem_tsr_linearity_subdivision_fan
public import MMP.Formalized.lem_tsr_star_subdivision_projective

/-!
# Star subdivisions of projective subdivisions

If `S` is a projective subdivision of a salient rational polyhedral cone `σ ⊆ 𝕜 ⊗[ℤ] N` and
`v ∈ N` is a nonzero lattice point with `1 ⊗ₜ v ∈ σ`, then the star subdivision of `S` at
`1 ⊗ₜ v` is again a projective subdivision of `σ`.

## Main results

* `IsProjectiveSubdivision.starSubdivision`: if `S` is a projective subdivision of a salient
  rational polyhedral cone `σ` and `v ∈ N` is nonzero with `1 ⊗ₜ v ∈ σ`, then
  `starSubdivision S (1 ⊗ₜ v)` is a projective subdivision of `σ`.

## Implementation notes

The lattice `N` is a finite free `ℤ`-module paired perfectly with `M` by
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, and `N_ℝ` is generalized to the base change `𝕜 ⊗[ℤ] N` for a linearly
ordered field `𝕜`. A lattice point `v ∈ N` is regarded as the vector `1 ⊗ₜ v` of `𝕜 ⊗[ℤ] N`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
-/

open TensorProduct

public section

namespace MMP

/-- The star subdivision `starSubdivision S (1 ⊗ₜ v)` of a projective subdivision `S` of a salient
rational polyhedral cone `σ ⊆ 𝕜 ⊗[ℤ] N`, at a nonzero lattice point `v ∈ N` with `1 ⊗ₜ v ∈ σ`, is
a projective subdivision of `σ`. -/
@[mmp "lem_tsr_star_subdivision_fan"]
public theorem IsProjectiveSubdivision.starSubdivision
    {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ}
    [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {S : Set (_root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))} (hS : IsProjectiveSubdivision p σ S)
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {v : N} (hv : v ≠ 0) (hvσ : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ σ) :
    IsProjectiveSubdivision p σ (MMP.starSubdivision S ((1 : 𝕜) ⊗ₜ[ℤ] v)) := by
  obtain ⟨A, hA, -, rfl⟩ := hS.exists_eq_linearitySubdivision
  obtain ⟨A', hA', hA'sub, heq⟩ :=
    PointedCone.IsRationalPolyhedral.exists_starSubdivision_linearitySubdivision_eq p hσ hσs A hA
      hv hvσ
  obtain ⟨h1, h2⟩ :=
    PointedCone.IsRationalPolyhedral.isFan_linearitySubdivision_and_biUnion_eq p hσ hσs A' hA'
  rw [heq]
  exact ⟨h1, h2, A', hA', hA'sub, rfl⟩

end MMP

end
