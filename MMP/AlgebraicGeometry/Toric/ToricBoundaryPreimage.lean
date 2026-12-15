module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.Analysis.Convex.RationalCone.Defs
public import MMP.Analysis.Convex.RationalCone.Ray
public import MMP.AlgebraicGeometry.Toric.Boundary.Defs
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
public import MMP.AlgebraicGeometry.Toric.Boundary.TorusComplement
public import MMP.AlgebraicGeometry.Toric.TorusOpen

/-!
# The toric boundary is the preimage of the coordinate hyperplanes

Let `u_1, …, u_k` be a basis of a lattice `N'` with dual basis `u_1^*, …, u_k^*`, let `S` be a set
of indices and `τ' = cone(u_l : l ∈ S)`, and let `s_l = χ^{u_l^*}` on `X_{τ'}`. Let `σ ⊆ N_ℝ` be a
cone and `φ : N → N'` a homomorphism with `φ_ℝ(σ) ⊆ τ'` and `φ(v_ρ) ≠ 0` for every ray `ρ ∈ σ(1)`.
Then the preimage under the toric morphism `X_φ : X_σ → X_{τ'}` of the zero locus
`V(∏_{l ∈ S} s_l)` is the toric boundary `∂X_σ`, as sets.

Indeed `X_φ^*(∏_{l ∈ S} s_l) = χ^m` with `m = φ^*(∑_{l ∈ S} u_l^*) ∈ P_σ`, and for a ray `ρ` the
lattice point `φ(v_ρ) ∈ τ'` is a nonzero combination of the `u_l`, `l ∈ S`, with natural
coefficients, so `⟨m, v_ρ⟩ ≥ 1`. Hence `V(χ^m)` is the complement of the torus, which is `∂X_σ`.

## Main results

* `PointedCone.IsRationalPolyhedral.preimage_toricMorphism_zeroLocus_eq_toricBoundary_support`:
  the preimage of `V(∏_{l ∈ S} s_l)` under `X_φ` is the toric boundary `∂X_σ`.

## Implementation notes

The coefficient field `ℂ` is replaced by an arbitrary commutative ring `k` and `ℝ` by an arbitrary
linearly ordered field `𝕜`. The lattice `N` is encoded by a perfect pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` finite and free. The lattice `N'` is any module with a basis
`b : Module.Basis ι ℤ N'` and a pairing `p' : M' →ₗ[ℤ] N' →ₗ[ℤ] ℤ`, the dual basis being a family
`b' : ι → M'` with `p' (b' i) = b.coord i`, that is `p' (b' i) (b j) = δ_{ij}`; the cone `τ'` is
the cone on the `b l`, `l ∈ S`, for a finite set `S` of indices.

The dual map `φ^* : M' → M` is supplied as `ψ` together with its adjointness, as in
`toricMorphism`. The function `∏_{l ∈ S} s_l` on `X_{τ'}` is an element `s` of `k[P_{τ'}]`
whose image in `k[M']` is `∏_{l ∈ S} χ^{b' l}`; since `k[P_{τ'}] → k[M']` is injective, `s` is
unique. The primitive generator `v_ρ` of a ray is recorded by its defining property, as in
`PointedCone.IsRationalPolyhedral.isOpenImmersion_and_range_eq_basicOpen`. The underlying set
of `∂X_σ` is the support of the ideal sheaf `toricBoundary k 𝕜 p σ`.

Salience of `σ` is needed: for a line `σ` mapped to `0`, there are no primitive ray generators,
`m = 0` and the preimage is empty when `S` is nonempty, whereas `∂X_σ` is all of `X_σ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.2
-/

open TensorProduct AlgebraicGeometry

@[expose] public section

namespace MMP

universe u

/-- For a point `w` of the cone on the `b l`, `l ∈ S`, the pairing with `b' j` is nonnegative and
vanishes for `j ∉ S`. -/
private lemma pairing_hull_basis {𝕜 N' M' ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M'] [AddCommGroup N']
    (p' : M' →ₗ[ℤ] N' →ₗ[ℤ] ℤ) (b : Module.Basis ι ℤ N') (b' : ι → M')
    (hb : ∀ i, p' (b' i) = b.coord i) (S : Finset ι) {w : 𝕜 ⊗[ℤ] N'}
    (hw : w ∈ _root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] b l) '' (S : Set ι))) (j : ι) :
    0 ≤ pairingBaseChange 𝕜 p'.flip w ((1 : 𝕜) ⊗ₜ[ℤ] b' j) ∧
      (j ∉ S → pairingBaseChange 𝕜 p'.flip w ((1 : 𝕜) ⊗ₜ[ℤ] b' j) = 0) := by
  classical
  have key : ∀ (l : N') (x : M'), pairingBaseChange 𝕜 p'.flip ((1 : 𝕜) ⊗ₜ[ℤ] l)
      ((1 : 𝕜) ⊗ₜ[ℤ] x) = ((p' x l : ℤ) : 𝕜) := by
    intro l x
    simp
  refine Submodule.span_induction
    (p := fun w _ => 0 ≤ pairingBaseChange 𝕜 p'.flip w ((1 : 𝕜) ⊗ₜ[ℤ] b' j) ∧
      (j ∉ S → pairingBaseChange 𝕜 p'.flip w ((1 : 𝕜) ⊗ₜ[ℤ] b' j) = 0)) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨l, hl, rfl⟩
    rw [key, hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    have hl' : l ∈ S := hl
    by_cases hlj : l = j
    · subst hlj
      simp [hl']
    · simp [hlj]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, LinearMap.add_apply]
    exact ⟨add_nonneg ha.1 hb.1, fun h => by rw [ha.2 h, hb.2 h, add_zero]⟩
  · rintro ⟨c, hc⟩ y _ hy
    show 0 ≤ pairingBaseChange 𝕜 p'.flip (c • y) _ ∧ (j ∉ S →
      pairingBaseChange 𝕜 p'.flip (c • y) _ = 0)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg hc hy.1, fun h => by rw [hy.2 h, mul_zero]⟩

/-- **The toric boundary is the preimage of the coordinate hyperplanes.** Let `b` be a basis of
`N'` with dual family `b'`, let `τ' = cone(b l : l ∈ S)` and let `s ∈ k[P_{τ'}]` be the function
`∏_{l ∈ S} χ^{b' l}`. For a salient rational polyhedral cone `σ ⊆ 𝕜 ⊗[ℤ] N` and a homomorphism
`φ : N → N'` with `φ_𝕜(σ) ⊆ τ'` and `φ(v_ρ) ≠ 0` for every primitive ray generator `v_ρ` of `σ`,
the preimage of `V(s)` under the toric morphism `X_φ : X_σ → X_{τ'}` is the toric boundary
`∂X_σ`, as sets. -/
@[mmp "lem_tsr_ak_boundary_preimage"]
public theorem PointedCone.IsRationalPolyhedral.preimage_toricMorphism_zeroLocus_eq_toricBoundary_support
    {k : Type*} [CommRing k] {𝕜 N N' ι : Type*} {M M' : Type u} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] [AddCommGroup M'] [AddCommGroup N']
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] (p' : M' →ₗ[ℤ] N' →ₗ[ℤ] ℤ)
    (b : Module.Basis ι ℤ N') (b' : ι → M') (hb : ∀ i, p' (b' i) = b.coord i)
    (S : Finset ι) {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (φ : N →ₗ[ℤ] N') (ψ : M' →ₗ[ℤ] M) (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u))
    (hσ' : Set.MapsTo (φ.baseChange 𝕜) (σ : Set (𝕜 ⊗[ℤ] N))
      (_root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] b l) '' (S : Set ι)) :
        Set (𝕜 ⊗[ℤ] N')))
    (hray : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → φ v ≠ 0)
    (s : supportedSubalgebra k (toricMonoid 𝕜 p'
      (_root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] b l) '' (S : Set ι)) :
        Set (𝕜 ⊗[ℤ] N'))))
    (hs : (s : AddMonoidAlgebra k M') = ∏ l ∈ S, AddMonoidAlgebra.of' k M' (b' l)) :
    (toricMorphism k 𝕜 φ ψ hφψ hσ').base ⁻¹'
        (PrimeSpectrum.zeroLocus {s} :
          Set (PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p'
            (_root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] b l) '' (S : Set ι)) :
              Set (𝕜 ⊗[ℤ] N')))))) =
      ((toricBoundary k 𝕜 p σ).support : Set (affineToricVariety k 𝕜 p σ)) := by
  classical
  set m : M := ψ (∑ l ∈ S, b' l) with hm_def
  have h1 : ∀ (m' : M') (u : 𝕜 ⊗[ℤ] N), pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] ψ m') =
      pairingBaseChange 𝕜 p'.flip (φ.baseChange 𝕜 u) ((1 : 𝕜) ⊗ₜ[ℤ] m') := by
    intro m' u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a n => simp [hφψ]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  have hsum : ∀ w, pairingBaseChange 𝕜 p'.flip w ((1 : 𝕜) ⊗ₜ[ℤ] (∑ l ∈ S, b' l)) =
      ∑ l ∈ S, pairingBaseChange 𝕜 p'.flip w ((1 : 𝕜) ⊗ₜ[ℤ] b' l) := by
    intro w
    rw [TensorProduct.tmul_sum, map_sum]
  have hmP : m ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) := by
    intro u hu
    change 0 ≤ pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] ψ (∑ l ∈ S, b' l))
    rw [h1, hsum]
    exact Finset.sum_nonneg fun l _ => (pairing_hull_basis p' b b' hb S (hσ' hu) l).1
  have hmem : AddMonoidAlgebra.of' k M m ∈
      supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) := by
    rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
    exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
      (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hmP)
  have hray' : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p m v := by
    intro ρ v hρ h2 h3
    have hv : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ (σ : Set (𝕜 ⊗[ℤ] N)) := by
      obtain ⟨m0, _, he⟩ := hρ.1
      have : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ (ρ : Set (𝕜 ⊗[ℤ] N)) := by
        rw [h3]
        exact Submodule.subset_span rfl
      rw [he] at this
      exact this.1
    have hw := hσ' hv
    have hφv : φ.baseChange 𝕜 ((1 : 𝕜) ⊗ₜ[ℤ] v) = (1 : 𝕜) ⊗ₜ[ℤ] φ v := by simp
    rw [hφv] at hw
    have hc : ∀ j, pairingBaseChange 𝕜 p'.flip ((1 : 𝕜) ⊗ₜ[ℤ] φ v) ((1 : 𝕜) ⊗ₜ[ℤ] b' j) =
        ((b.coord j (φ v) : ℤ) : 𝕜) := by
      intro j
      simp [hb]
    have hnn : ∀ j, 0 ≤ b.coord j (φ v) := by
      intro j
      have := (pairing_hull_basis p' b b' hb S hw j).1
      rw [hc] at this
      exact_mod_cast this
    have hzero : ∀ j, j ∉ S → b.coord j (φ v) = 0 := by
      intro j hj
      have := (pairing_hull_basis p' b b' hb S hw j).2 hj
      rw [hc] at this
      exact_mod_cast this
    have hne : ∃ j, b.coord j (φ v) ≠ 0 := by
      by_contra hcon
      have hcon' : ∀ j, b.coord j (φ v) = 0 := fun j => by_contra fun h => hcon ⟨j, h⟩
      apply hray ρ v hρ h2 h3
      apply b.repr.injective
      ext j
      simpa using hcon' j
    obtain ⟨j, hj⟩ := hne
    have hjS : j ∈ S := by
      by_contra hjS
      exact hj (hzero j hjS)
    have hpm : p m v = ∑ l ∈ S, b.coord l (φ v) := by
      rw [hm_def, hφψ, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun l _ => by rw [hb]
    rw [hpm]
    have hj1 : 1 ≤ b.coord j (φ v) := lt_of_le_of_ne (hnn j) (Ne.symm hj)
    exact hj1.trans (Finset.single_le_sum (f := fun l => b.coord l (φ v))
      (fun l _ => hnn l) hjS)
  have hopen := (PointedCone.IsRationalPolyhedral.isOpenImmersion_and_range_eq_basicOpen
    (k := k) p hσ hσs hmP hray').2
  have hcompl := PointedCone.IsRationalPolyhedral.compl_range_eq_toricBoundary_support
    (k := k) p hσ hσs
  have hpull : (toricMorphism k 𝕜 φ ψ hφψ hσ').base ⁻¹'
      (PrimeSpectrum.zeroLocus {s} : Set (PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p'
        (_root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] b l) '' (S : Set ι)) :
          Set (𝕜 ⊗[ℤ] N')))))) =
      PrimeSpectrum.zeroLocus {(⟨AddMonoidAlgebra.of' k M m, hmem⟩ :
        supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))} := by
    unfold toricMorphism
    refine (PrimeSpectrum.preimage_comap_zeroLocus _ _).trans ?_
    rw [Set.image_singleton]
    congr 2
    apply Subtype.ext
    show AddMonoidAlgebra.mapDomainAlgHom k k ψ.toAddMonoidHom (s : AddMonoidAlgebra k M') = _
    rw [hs, map_prod]
    show _ = AddMonoidAlgebra.of' k M m
    have e : ∀ l, AddMonoidAlgebra.mapDomainAlgHom k k ψ.toAddMonoidHom
        (AddMonoidAlgebra.of' k M' (b' l)) = AddMonoidAlgebra.single (ψ (b' l)) 1 := by
      intro l
      simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single]
    simp only [e]
    rw [AddMonoidAlgebra.prod_single, AddMonoidAlgebra.of'_apply, hm_def, map_sum]
    simp
  rw [hpull, ← hcompl, hopen, PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
  exact (compl_compl _).symm

end MMP

end
