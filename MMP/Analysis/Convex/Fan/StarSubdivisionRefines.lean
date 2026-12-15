module
public import Mathlib.Geometry.Convex.Cone.Pointed
public import MMP.Attr
public import MMP.Analysis.Convex.Fan.StarSubdivision

/-!
# Star subdivisions are refinements

Let `𝕜` be an ordered semiring, `V` a `𝕜`-module, `S` a set of pointed cones in `V` and `v : V`.
Every cone of the star subdivision `starSubdivision S v` is contained in some cone of `S`. A cone
of `starSubdivision S v` is either a cone of `S` not containing `v`, or the cone spanned by `v` and
a subset of a cone `τ ∈ S` with `v ∈ τ`; in the second case the spanned cone is contained in `τ`.

## Main results

* `exists_le_of_mem_starSubdivision`: every cone of `starSubdivision S v` is contained in some
  cone of `S`.

## Implementation notes

`exists_le_of_mem_starSubdivision` is stated for an arbitrary set `S` of pointed cones and an
arbitrary `v : V`. In the toric setting one takes `𝕜 = ℝ`, `V = ℝ ⊗[ℤ] N` for a lattice `N`, `S` a
fan in `V` and `v = 1 ⊗ₜ n` for a nonzero lattice point `n : N` in the support of `S`; then
`exists_le_of_mem_starSubdivision` says that `starSubdivision S v` refines `S`. The proof of
`exists_le_of_mem_starSubdivision` uses neither that `S` is a fan, nor that `n` is nonzero, nor
that `n` lies in the support of `S`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §11.1
-/

public section

namespace MMP

/-- Every cone of the star subdivision `starSubdivision S v` is contained in some cone of `S`. -/
@[mmp "lem_tsr_star_subdivision_refines"]
public theorem exists_le_of_mem_starSubdivision {𝕜 V : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [IsOrderedRing 𝕜] [AddCommMonoid V] [Module 𝕜 V] {S : Set (PointedCone 𝕜 V)} {v : V}
    {κ : PointedCone 𝕜 V} (hκ : κ ∈ starSubdivision S v) : ∃ τ ∈ S, κ ≤ τ := by
  rcases hκ with ⟨hκS, -⟩ | ⟨F, -, -, ⟨τ, hτ, hvτ, hFτ⟩, rfl⟩
  · exact ⟨κ, hκS, le_rfl⟩
  · refine ⟨τ, hτ, Submodule.span_le.mpr ?_⟩
    rintro x (rfl | hx)
    · exact hvτ
    · exact hFτ hx

end MMP

end
