module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.ExposedFace
public import MMP.AlgebraicGeometry.Toric.Boundary.Defs
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
public import MMP.Analysis.Convex.RationalCone.ExposedFaceRationalPolyhedral
public import MMP.AlgebraicGeometry.Toric.FaceOpen
public import MMP.AlgebraicGeometry.Toric.Boundary.TorusComplement

/-!
# Face charts respect the toric boundary

Let `N` be a lattice with dual lattice `M`, let `σ` be a salient rational polyhedral cone in
`𝕜 ⊗[ℤ] N`, let `m` lie in the monoid `toricMonoid 𝕜 p σ` and let `τ = σ ∩ m^⊥` be the
corresponding face, again a cone. The identity of `N` induces a toric morphism `toricMorphism` from
`affineToricVariety k 𝕜 p τ` to `affineToricVariety k 𝕜 p σ`, an open immersion onto the basic open
set of `m`. The torus embedding of `σ` factors through this morphism and the torus embedding of
`τ`, and since the morphism is injective the preimage of the torus of `σ` is the torus of `τ`.
Taking complements, the preimage of the toric boundary of `σ` is the toric boundary of `τ`.

## Main results

* `PointedCone.IsRationalPolyhedral.preimage_toricMorphism_support_toricBoundary`: for a salient
  rational polyhedral cone `σ ⊆ 𝕜 ⊗[ℤ] N`, `m ∈ toricMonoid 𝕜 p σ` and the face `τ = σ ∩ m^⊥`, the
  preimage of the support of `toricBoundary k 𝕜 p σ` under the toric morphism induced by the
  identity of `N` is the support of `toricBoundary k 𝕜 p τ`.

## Implementation notes

The coefficient field `ℂ` is replaced by an arbitrary commutative ring `k` and `ℝ` by an arbitrary
linearly ordered field `𝕜`; the lattice is encoded by a perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`
with `N` finite and free. Since `toricBoundary` is defined for pointed cones, the face `τ` is a
pointed cone whose underlying set is `σ ∩ {u | pairingBaseChange 𝕜 p.flip u (1 ⊗ₜ m) = 0}`. The
morphism is `toricMorphism` for `φ = id`, `ψ = id`, whose adjointness holds by `rfl`. The toric
boundaries are taken as the supports of the ideal sheaves `toricBoundary`, and the preimage is
taken under the underlying continuous map of the morphism.

Salience of `σ` is needed: the description of the toric boundary as the complement of the torus
fails for a line, which is a ray of itself with vanishing orbit ideal.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.1
-/

open TensorProduct AlgebraicGeometry CategoryTheory

@[expose] public section

namespace MMP

private theorem torusEmbedding_comp_toricMorphism_id
    {k : Type*} [CommRing k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {T S : Set (𝕜 ⊗[ℤ] N)}
    (h : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜) T S) :
    Spec.map (CommRingCat.ofHom (supportedSubalgebra k (toricMonoid 𝕜 p T)).val.toRingHom) ≫
      toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ => rfl) h =
    Spec.map (CommRingCat.ofHom (supportedSubalgebra k (toricMonoid 𝕜 p S)).val.toRingHom) := by
  unfold toricMorphism
  rw [← Spec.map_comp]
  congr 2
  ext x
  simp [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_id]

private theorem isOpenImmersion_toricMorphism_id
    {k : Type*} [CommRing k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) {m : M}
    (hm : m ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) {T : Set (𝕜 ⊗[ℤ] N)}
    (hT : T = (σ : Set (𝕜 ⊗[ℤ] N)) ∩ {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0})
    (h : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜) T (σ : Set (𝕜 ⊗[ℤ] N))) :
    IsOpenImmersion (toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id
      (fun _ _ => rfl) h) := by
  subst hT
  exact (PointedCone.IsRationalPolyhedral.isOpenImmersion_toricMorphism_and_range_eq_basicOpen
    (k := k) p hσ hm).1

/-- **Face charts respect the boundary.** Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a salient rational polyhedral cone,
let `m ∈ toricMonoid 𝕜 p σ` and let `τ = σ ∩ m^⊥`. Then the preimage of the support of
`toricBoundary k 𝕜 p σ` under the toric morphism induced by the identity of `N` is the support of
`toricBoundary k 𝕜 p τ`. -/
@[mmp "lem_tsr_toric_face_boundary_preimage"]
public theorem PointedCone.IsRationalPolyhedral.preimage_toricMorphism_support_toricBoundary
    {k : Type*} [CommRing k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ τ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {m : M} (hm : m ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (hτ : (τ : Set (𝕜 ⊗[ℤ] N)) =
      (σ : Set (𝕜 ⊗[ℤ] N)) ∩ {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0}) :
    (toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ => rfl)
        (σ := (τ : Set (𝕜 ⊗[ℤ] N))) (σ' := (σ : Set (𝕜 ⊗[ℤ] N)))
        (fun u hu => by rw [LinearMap.baseChange_id]; exact (hτ.le hu).1)).base ⁻¹'
        ((toricBoundary k 𝕜 p σ).support : Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) =
      ((toricBoundary k 𝕜 p τ).support : Set (affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))) := by
  have hface : PointedCone.IsExposedFaceOf p τ σ := ⟨(1 : 𝕜) ⊗ₜ[ℤ] m, hm, hτ⟩
  obtain ⟨hτr, hτs⟩ := PointedCone.IsExposedFaceOf.isRationalPolyhedral_and_salient hface hσ hσs
  have hmaps : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜) (τ : Set (𝕜 ⊗[ℤ] N))
      (σ : Set (𝕜 ⊗[ℤ] N)) := fun u hu => by
    rw [LinearMap.baseChange_id]; exact (hτ.le hu).1
  have hopen := isOpenImmersion_toricMorphism_id (k := k) p hσ hm hτ hmaps
  set j := toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ => rfl)
    (σ := (τ : Set (𝕜 ⊗[ℤ] N))) (σ' := (σ : Set (𝕜 ⊗[ℤ] N))) hmaps with hj
  have hcomp := torusEmbedding_comp_toricMorphism_id (k := k) (𝕜 := 𝕜) p hmaps
  rw [← hj] at hcomp
  have hinj : Function.Injective j.base := j.isOpenEmbedding.injective
  rw [← PointedCone.IsRationalPolyhedral.compl_range_eq_toricBoundary_support (k := k) p hσ hσs,
    ← PointedCone.IsRationalPolyhedral.compl_range_eq_toricBoundary_support (k := k) p hτr hτs,
    Set.preimage_compl]
  congr 1
  rw [← hcomp, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  exact hinj.preimage_image _

end MMP

end
