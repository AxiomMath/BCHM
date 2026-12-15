module
public import MMP.Analysis.Convex.Fan.FanNestedFaces

/-!
# Vectors of a cone outside a face lie outside the span of the face

Let `S` be a fan of pointed cones in `𝕜 ⊗[R] N` and let `F, τ ∈ S` with `F ≤ τ`. If a vector
`v` lies in `τ` but not in `F`, then `v` does not lie in `Submodule.span 𝕜 F`. Indeed `F` is an
exposed face of `τ`, namely the set of `u ∈ τ` on which the pairing with some `m` vanishes; as
`v ∈ τ` and `v ∉ F`, the pairing of `v` with `m` is nonzero, while it vanishes on the span of `F`.

## Main results

* `IsFan.notMem_span_of_mem_of_notMem`: for cones `F ≤ τ` of a fan and `v ∈ τ`, `v ∉ F`, the
  vector `v` is not in `Submodule.span 𝕜 F`.

## Implementation notes

The vector `v` is an arbitrary element of `𝕜 ⊗[R] N`, not only a lattice point `1 ⊗ₜ n`; the
argument does not use integrality, and a lattice point is the special case `v = 1 ⊗ₜ n`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.3
-/

open TensorProduct

public section

namespace MMP

/-- If `F ≤ τ` are cones of a fan and `v ∈ τ` but `v ∉ F`, then `v` is not in the linear span
of `F`. -/
@[mmp "lem_tsr_res_star_apex_span"]
public theorem IsFan.notMem_span_of_mem_of_notMem {R 𝕜 M N : Type*} [CommRing R] [CommRing 𝕜]
    [PartialOrder 𝕜] [IsOrderedRing 𝕜] [Algebra R 𝕜] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {p : M →ₗ[R] N →ₗ[R] R}
    {S : Set (_root_.PointedCone 𝕜 (𝕜 ⊗[R] N))} (hS : IsFan p S)
    {F τ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)} (hF : F ∈ S) (hτ : τ ∈ S) (hFτ : F ≤ τ)
    {v : 𝕜 ⊗[R] N} (hvτ : v ∈ τ) (hvF : v ∉ F) :
    v ∉ Submodule.span 𝕜 (F : Set (𝕜 ⊗[R] N)) := by
  obtain ⟨m, -, hm⟩ := hS.isExposedFaceOf_of_le hF hτ hFτ
  intro hv
  have hle : Submodule.span 𝕜 (F : Set (𝕜 ⊗[R] N)) ≤
      LinearMap.ker ((pairingBaseChange 𝕜 p.flip).flip m) := by
    rw [Submodule.span_le]
    intro u hu
    have : u ∈ (τ : Set (𝕜 ⊗[R] N)) ∩ {u | pairingBaseChange 𝕜 p.flip u m = 0} := hm ▸ hu
    exact this.2
  have h0 : pairingBaseChange 𝕜 p.flip v m = 0 := hle hv
  exact hvF (show v ∈ (F : Set (𝕜 ⊗[R] N)) by rw [hm]; exact ⟨hvτ, h0⟩)

end MMP

end
