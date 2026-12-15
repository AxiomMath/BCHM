module
public import MMP.AlgebraicGeometry.Toric.Divisor.Defs
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.Analysis.Convex.RationalCone.InteriorLatticePoint
public import MMP.AlgebraicGeometry.Toric.TorusOpen
public import MMP.AlgebraicGeometry.Toric.Divisor.PrimeContainsToricDivisor
public import MMP.AlgebraicGeometry.Toric.OrbitIdealPrime

/-!
# Prime divisors outside the torus are toric divisors

Let `N` be a lattice with dual lattice `M`, let `σ ⊆ N_ℝ` be a strictly convex rational
polyhedral cone, let `X_σ = Spec ℂ[P_σ]` be its affine toric variety
(`affineToricVariety`), where `P_σ = toricMonoid 𝕜 p σ`, and let `ι_σ : T_N → X_σ` be the morphism
from the torus `T_N = Spec ℂ[M]` induced by the inclusion `ℂ[P_σ] ⊆ ℂ[M]`. For a ray `ρ` of `σ`
(`PointedCone.IsRayOf`), write `D_ρ` for the toric divisor `toricDivisor`. Every prime divisor `E`
of `X_σ` disjoint from `ι_σ(T_N)` is one of the toric divisors `D_ρ`.

Indeed, the generic point of `E` is a height-one prime `𝔮` of `ℂ[P_σ]`. Choosing `m₀ ∈ P_σ` with
`⟨m₀, v_ρ⟩ ≥ 1` for the generator `v_ρ` of every ray `ρ`, the image of `ι_σ` is `D(χ^{m₀})`, so
`χ^{m₀} ∈ 𝔮`. Hence `𝔮` contains an orbit ideal `𝔭_{σ,ρ}`, which is a nonzero prime; as `𝔮` has
height one, `𝔮 = 𝔭_{σ,ρ}` and `E = V(𝔭_{σ,ρ}) = D_ρ`.

## Main results

* `PointedCone.IsRationalPolyhedral.exists_isRayOf_idealSheaf_eq_toricDivisor`: a prime divisor
  of `X_σ` whose support is disjoint from the image of `Spec k[M] → X_σ` has ideal sheaf
  `toricDivisor k 𝕜 p σ ρ` for some ray `ρ` of `σ`.

## Implementation notes

The coefficient field `ℂ` is replaced by an arbitrary domain `k` and `ℝ` by an arbitrary linearly
ordered field `𝕜`; the lattices are encoded by a perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N`
free of finite rank. A prime divisor is a `Mori.PrimeDivisor`, recorded by the ideal sheaf of its
integral closed subscheme, so `E = D_ρ` is the equality of ideal sheaves
`E.idealSheaf = toricDivisor k 𝕜 p σ ρ`; a prime divisor is determined by its ideal sheaf.
The condition `E ∩ ι_σ(T_N) = ∅` is the disjointness of the support of `E.idealSheaf` and the
set-theoretic range of `ι_σ`. The ring `k` and the lattice `M` lie in one universe, which is the
universe of the scheme `X_σ`.

The domain hypothesis on `k` is needed: for `k = ℂ × ℂ` the scheme `X_σ` has two components,
and each component of `D_ρ` is a prime divisor disjoint from the torus but different from `D_ρ`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.2, §4.1
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.1
-/

open TensorProduct AlgebraicGeometry

@[expose] public section

namespace MMP

universe u

private theorem isAddTorsionFree_of_isPerfPair {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] :
    IsAddTorsionFree M := by
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  refine ⟨fun n hn a b _ h => ?_⟩
  have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
  exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this

private theorem isDomain_supportedSubalgebra_of_isPerfPair (k : Type*) {M N : Type*} [CommRing k]
    [IsDomain k] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] (P : AddSubmonoid M) :
    IsDomain (supportedSubalgebra k P) := by
  classical
  let b := Module.Free.chooseBasis ℤ (N →ₗ[ℤ] ℤ)
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((b.repr.toLinearMap ∘ₗ p).toAddMonoidHom.toAddHom)
    (b.repr.injective.comp (LinearMap.IsPerfPair.bijective_left p).1) inferInstance
  infer_instance

private theorem closureSingleton_lt {R : Type*} [CommRing R] {x y : PrimeSpectrum R} (h : x < y) :
    TopologicalSpace.IrreducibleCloseds.closureSingleton y <
      TopologicalSpace.IrreducibleCloseds.closureSingleton x := by
  refine lt_of_le_of_ne ?_ ?_
  · exact specializes_iff_closure_subset.1 ((PrimeSpectrum.le_iff_specializes _ _).1 h.le)
  · intro heq
    have h1 : closure {y} = closure {x} :=
      congrArg (fun Z : TopologicalSpace.IrreducibleCloseds (PrimeSpectrum R) =>
        (Z : Set (PrimeSpectrum R))) heq
    have h2 : y ⤳ x := specializes_iff_closure_subset.2 (h1 ▸ subset_rfl)
    exact h.not_ge ((PrimeSpectrum.le_iff_specializes _ _).2 h2)

/-- An ideal sheaf with reduced subscheme equals its radical. -/
private theorem idealSheaf_eq_radical {X : Scheme.{u}} (I : X.IdealSheafData)
    [IsReduced I.subscheme] : I = I.radical := by
  refine le_antisymm I.le_radical ?_
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.radical_ideal, ← Scheme.IdealSheafData.ker_subschemeι_app]
  intro x ⟨n, hn⟩
  rw [RingHom.mem_ker] at hn ⊢
  have : IsReduced Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U.1) := inferInstance
  exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow]; exact hn⟩

/-- The support of a prime divisor is the closure of its generic point. -/
private theorem coe_support_eq_closure {X : Scheme.{u}} (E : PrimeDivisor X) :
    (E.idealSheaf.support : Set X) = closure {E.genericPoint} := by
  haveI : IsIntegral E.idealSheaf.subscheme := E.integral
  have hc : IsClosed (Set.range E.idealSheaf.subschemeι) := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact E.idealSheaf.support.isClosed
  rw [← Scheme.IdealSheafData.range_subschemeι]
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    have : genericPoint E.idealSheaf.subscheme ⤳ y :=
      (genericPoint_spec _).specializes (Set.mem_univ _)
    exact (specializes_iff_mem_closure).1 (this.map E.idealSheaf.subschemeι.continuous)
  · exact closure_minimal (Set.singleton_subset_iff.2 ⟨genericPoint _, rfl⟩) hc

/-- **Prime divisors outside the torus are toric divisors.** Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a salient
rational polyhedral cone and `k` a domain. Every prime divisor `E` of `affineToricVariety k 𝕜 p σ`
whose support is disjoint from the image of the morphism `Spec k[M] → affineToricVariety k 𝕜 p σ`
induced by the inclusion `supportedSubalgebra k (toricMonoid 𝕜 p σ) ⊆ k[M]` is a toric divisor:
its ideal sheaf is `toricDivisor k 𝕜 p σ ρ` for some ray `ρ` of `σ`. -/
@[mmp "lem_tsr_toric_divisor_complete"]
public theorem PointedCone.IsRationalPolyhedral.exists_isRayOf_idealSheaf_eq_toricDivisor
    {k : Type u} [CommRing k] [IsDomain k] {𝕜 : Type*} {M : Type u} {N : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (hE : Disjoint (E.idealSheaf.support : Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
      (Set.range (Spec.map (CommRingCat.ofHom
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom)).base)) :
    ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
      E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) := by
  classical
  haveI : IsAddTorsionFree M := isAddTorsionFree_of_isPerfPair p
  haveI : IsDomain (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra_of_isPerfPair k p _
  obtain ⟨m₀, hm₀, hm⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator p hσ hσs
  have hray : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p m₀ v :=
    fun ρ v hρ _ h => hm ρ hρ v h
  have hrange := (PointedCone.IsRationalPolyhedral.isOpenImmersion_and_range_eq_basicOpen
      (k := k) p hσ hσs hm₀ hray).2
  set χ : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    ⟨AddMonoidAlgebra.of' k M m₀, by
      classical
      rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
      exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
        (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm₀)⟩ with hχ
  haveI : AlgebraicGeometry.IsIntegral E.idealSheaf.subscheme := E.integral
  have hsupp := coe_support_eq_closure E
  set q : PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    E.genericPoint with hq
  have hqmem : E.genericPoint ∈
      (E.idealSheaf.support : Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) := by
    rw [hsupp]; exact subset_closure rfl
  have hχq : χ ∈ q.asIdeal := by
    have h1 := Set.disjoint_left.1 hE hqmem
    rw [hrange] at h1
    by_contra hc
    exact h1 ((PrimeSpectrum.mem_basicOpen χ q).2 hc)
  haveI : q.asIdeal.IsPrime := q.isPrime
  obtain ⟨ρ, hρ, hle⟩ := PointedCone.IsRationalPolyhedral.exists_isRayOf_orbitIdeal_le
    (k := k) p hσ hσs (q := q.asIdeal) ⟨χ, hχq, rfl⟩
  refine ⟨ρ, hρ, ?_⟩
  have hF : (ρ : Set (𝕜 ⊗[ℤ] N)) ⊆ (σ : Set (𝕜 ⊗[ℤ] N)) := by
    obtain ⟨m, _, hm'⟩ := hρ.1
    rw [hm']
    exact Set.inter_subset_left
  haveI hprime := isPrime_orbitIdeal k 𝕜 p hF
  set P : PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    ⟨orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)), hprime⟩ with hP
  have hPq : P ≤ q := hle
  have hχne : χ ≠ 0 := by
    intro h
    have := congrArg (fun x : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) =>
      (x : AddMonoidAlgebra k M)) h
    simp [hχ, AddMonoidAlgebra.of'_apply] at this
  have hχP : χ ∈ P.asIdeal := by
    obtain ⟨v, hv1, hv2⟩ := (PointedCone.IsRayOf.existsUnique_primitive_generator
      (p := p) hσ hσs hρ).exists
    have h1 := hray ρ v hρ hv1 hv2
    refine Ideal.subset_span ⟨m₀, ⟨hm₀, (1 : 𝕜) ⊗ₜ[ℤ] v, ?_, ?_⟩, rfl⟩
    · rw [hv2]; exact Submodule.subset_span rfl
    · have : pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] v) ((1 : 𝕜) ⊗ₜ[ℤ] m₀) =
          ((p m₀ v : ℤ) : 𝕜) := by simp
      rw [this]
      have : (0 : ℤ) < p m₀ v := by omega
      exact_mod_cast this.ne'
  set B : PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    ⟨⊥, inferInstance⟩ with hB
  have hbotP : B < P := by
    refine lt_of_le_of_ne (fun x _ => by simp [hB] at *; simp_all) ?_
    intro h
    rw [← h] at hχP
    exact hχne hχP
  have hqP : q = P := by
    by_contra hne
    have h3 := Order.coheight_add_one_le
      (closureSingleton_lt (lt_of_le_of_ne hPq (Ne.symm hne)))
    have h4 := Order.coheight_add_one_le (closureSingleton_lt hbotP)
    have h5 := E.codimension_closureSingleton_genericPoint
    unfold codimension at h5
    have h7 : Order.coheight (TopologicalSpace.IrreducibleCloseds.closureSingleton q) = 1 := h5
    rw [h7] at h3
    have h8 : (2 : ℕ∞) ≤ 1 := calc
      (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ Order.coheight (TopologicalSpace.IrreducibleCloseds.closureSingleton B) + 1 + 1 := by
        gcongr
        exact zero_le
      _ ≤ Order.coheight (TopologicalSpace.IrreducibleCloseds.closureSingleton P) + 1 := by
        gcongr
      _ ≤ 1 := h3
    exact absurd h8 (by norm_num)
  have hI : E.idealSheaf = E.idealSheaf.radical := idealSheaf_eq_radical E.idealSheaf
  rw [hI, ← Scheme.IdealSheafData.vanishingIdeal_support]
  unfold toricDivisor
  congr 1
  apply TopologicalSpace.Closeds.ext
  change (E.idealSheaf.support : Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) =
    PrimeSpectrum.zeroLocus
    (orbitIdeal k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) :
      Set (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))
  rw [hsupp]
  have : closure ({E.genericPoint} : Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) =
      closure ({P} : Set (PrimeSpectrum
        (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))) := by
    rw [show E.genericPoint = P from hqP]
    rfl
  rw [this, PrimeSpectrum.closure_singleton]

end MMP

end
