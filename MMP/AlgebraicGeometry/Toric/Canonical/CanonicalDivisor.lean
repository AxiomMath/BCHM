module
public import MMP.AlgebraicGeometry.Divisor.Canonical.HasDivisorIsCanonical
public import MMP.AlgebraicGeometry.Toric.Canonical.LogFormDivisor
public import MMP.AlgebraicGeometry.Toric.Dimension
public import MMP.AlgebraicGeometry.Toric.IsVariety

/-!
# The canonical divisor of an affine toric variety

Let `N` be a lattice of rank `n` with dual lattice `M`, and let `σ ⊆ N_ℝ` be a strictly convex
rational polyhedral cone, with affine toric variety `X_σ = Spec ℂ[P_σ]` and toric divisors `D_ρ`,
`ρ ∈ σ(1)`. Then `-∑_{ρ ∈ σ(1)} D_ρ` is a canonical divisor of `X_σ`. Indeed `X_σ` is a normal
variety of dimension `n` with function field `ℂ(M)`; for a basis `m₁, …, mₙ` of `M` the
logarithmic volume form `θ = dχ^{m₁}/χ^{m₁} ∧ ⋯ ∧ dχ^{mₙ}/χ^{mₙ}` has divisor `-∑_ρ D_ρ`, and the
divisor of a nonzero rational top form is canonical.

## Main results

* `PointedCone.IsRationalPolyhedral.isCanonicalDivisor_neg_sum_toricDivisor`: the divisor whose
  coefficient at a prime divisor `E` of `X_σ` is minus the number of rays `ρ` of `σ` with
  `D_ρ = E` is a canonical divisor of `X_σ`, for the dimension `rank N`.

## Implementation notes

The coefficient field `ℂ` is replaced by an arbitrary field `k`, and `ℝ` by a linearly ordered
field `𝕜`; the lattice `N` is free of finite rank over `ℤ`, and `M` is identified with its dual
through the perfect pairing `p`. The field `k` and the group `M` lie in one universe, so that
`X_σ` and `Spec k` are schemes in the same universe; the structure morphism `X_σ ⟶ Spec k` is
`Spec.map` of the algebra map `k → k[P_σ]`.

The divisor `-∑_{ρ ∈ σ(1)} D_ρ` is described by its coefficients: at a prime divisor `E` its
coefficient is `-∑_ρ 1`, the sum running over the rays `ρ` of `σ` whose toric divisor
`D_ρ = toricDivisor k 𝕜 p σ ρ` is the ideal sheaf of `E`. The statement asserts that a divisor
with these coefficients exists and is canonical.

A canonical divisor is defined on locally Noetherian normal schemes, so the normality and local
Noetherianity of `X_σ` are instance arguments; both hold for the affine toric variety of a cone
over a field. Strict convexity of `σ` is needed: if `σ` contains a line, `X_σ` has dimension less
than `rank N`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], Theorem 8.2.3
-/

open TensorProduct AlgebraicGeometry

public section

namespace MMP

universe u

section Aux

variable {k : Type u} [Field k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {M : Type u} {N : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
  [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
  {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}

include p in
private theorem free_of_isPerfPair_aux : Module.Free ℤ M ∧ Module.Finite ℤ M :=
  ⟨Module.Free.of_equiv
      (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm,
    Module.Finite.equiv
      (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm⟩

include p in
private theorem isAddTorsionFree_aux : IsAddTorsionFree M := by
  haveI : Module.Free ℤ M := (free_of_isPerfPair_aux p).1
  refine ⟨fun n hn a b _ h => ?_⟩
  have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
  exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this

/-- A divisor on `X_σ` with prescribed coefficients `-#{ρ ∈ σ(1) | D_ρ = E}` exists. -/
private theorem exists_divisor_neg_sum_aux (hσ : PointedCone.IsRationalPolyhedral σ) :
    ∃ D : Mori.Divisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      ∀ E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
        D E = -∑ᶠ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
          (_ : PointedCone.IsRayOf p ρ σ ∧
            E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))),
          (1 : ℤ) := by
  classical
  have hR := PointedCone.IsRationalPolyhedral.finite_setOf_isRayOf hσ p
  let c : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) → ℤ := fun E =>
    -∑ᶠ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
      (_ : PointedCone.IsRayOf p ρ σ ∧
        E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))),
      (1 : ℤ)
  have hfin : (Function.support c).Finite := by
    refine (hR.biUnion fun ρ _ => ?_ : (⋃ ρ ∈ {ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N) |
        PointedCone.IsRayOf p ρ σ}, {E : Mori.PrimeDivisor
          (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) |
          E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))}).Finite
        ).subset ?_
    · refine Set.Subsingleton.finite ?_
      intro E hE E' hE'
      have h : E.idealSheaf = E'.idealSheaf := hE.trans hE'.symm
      cases E
      cases E'
      cases h
      rfl
    · intro E hE
      by_contra hn
      apply hE
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop, not_exists, not_and] at hn
      show c E = 0
      have : (∑ᶠ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
          (_ : PointedCone.IsRayOf p ρ σ ∧
            E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))),
          (1 : ℤ)) = 0 :=
        finsum_eq_zero_of_forall_eq_zero fun ρ => by
          rw [finsum_eq_dif, dif_neg]
          exact fun h => hn ρ h.1 h.2
      simp only [c, this, neg_zero]
  exact ⟨Finsupp.ofSupportFinite c hfin, fun E => by rw [Finsupp.ofSupportFinite_coe]⟩

/-- The function field of `X_σ` is a `k[M]`-algebra extending `k[P_σ] → k(X_σ)`. -/
private theorem exists_algebra_functionField_aux (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    [IsIntegral (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))] :
    ∃ _ : Algebra (AddMonoidAlgebra k M)
        (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField,
      ∀ f : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
        algebraMap (AddMonoidAlgebra k M)
            (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField
            (f : AddMonoidAlgebra k M) =
          ((affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).presheaf.germ ⊤
              (genericPoint (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
              (TopologicalSpace.Opens.mem_top _)).hom
            ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
              (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom f) := by
  classical
  obtain ⟨hfree, hfinite⟩ := free_of_isPerfPair_aux p
  haveI := hfree
  haveI := hfinite
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  haveI : IsDomain (AddMonoidAlgebra k M) := inferInstance
  haveI : IsDomain (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra _
  set R := supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) with hR
  let toFF : R →+* (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField :=
    ((affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).presheaf.germ ⊤
      (genericPoint (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
      (TopologicalSpace.Opens.mem_top _)).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  letI : Algebra R (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField :=
    toFF.toAlgebra
  haveI : IsFractionRing R (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField := by
    haveI : IsDomain (CommRingCat.of R) := ‹IsDomain R›
    exact AlgebraicGeometry.functionField_isFractionRing_of_affine (CommRingCat.of R)
  haveI := PointedCone.IsRationalPolyhedral.isFractionRing_supportedSubalgebra_toricMonoid p hσ
    hσs k (FractionRing (AddMonoidAlgebra k M))
  let e : FractionRing (AddMonoidAlgebra k M) ≃ₐ[R]
      (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField :=
    IsLocalization.algEquiv (nonZeroDivisors R) _ _
  refine ⟨((RingHomClass.toRingHom e).comp (algebraMap (AddMonoidAlgebra k M)
    (FractionRing (AddMonoidAlgebra k M)))).toAlgebra, fun f => ?_⟩
  exact e.commutes f

end Aux

/-- **The canonical divisor of an affine toric variety.** Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a strictly
convex rational polyhedral cone, where `N` is a lattice with dual `M` under the perfect pairing
`p`, and let `k` be a field. Then `-∑_{ρ ∈ σ(1)} D_ρ` is a canonical divisor of the affine toric
variety `X_σ = Spec k[P_σ]` of dimension `rank N`: there is a divisor whose coefficient at every
prime divisor `E` is minus the number of rays `ρ` of `σ` with `D_ρ = E`, and it is canonical. -/
@[mmp "lem_tsr_toric_canonical"]
public theorem PointedCone.IsRationalPolyhedral.isCanonicalDivisor_neg_sum_toricDivisor
    {k : Type u} [Field k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M : Type u} {N : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    [IsNormal (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [IsLocallyNoetherian (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))] :
    ∃ D : Mori.Divisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      (∀ E : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
        D.coeff E = -∑ᶠ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
          (_ : PointedCone.IsRayOf p ρ σ ∧
            E.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))),
          (1 : ℤ)) ∧
      D.IsCanonicalDivisor
        (Spec.map (CommRingCat.ofHom
          (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))))
        (Module.finrank ℤ N) := by
  classical
  obtain ⟨hfree, hfinite⟩ := free_of_isPerfPair_aux p
  haveI := hfree
  haveI := hfinite
  haveI : IsAddTorsionFree M := isAddTorsionFree_aux p
  haveI hvar := isVariety_affineToricVariety (k := k) p hσ
  haveI : IsIntegral (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) := hvar.toIsIntegral
  obtain ⟨inst, halg⟩ := exists_algebra_functionField_aux p hσ hσs (k := k)
  obtain ⟨D, hD⟩ := exists_divisor_neg_sum_aux p hσ (k := k)
  refine ⟨D, hD, ?_⟩
  let bN := Module.Free.chooseBasis ℤ N
  let b0 : Module.Basis (Module.Free.ChooseBasisIndex ℤ N) ℤ M :=
    bN.dualBasis.map p.toPerfPair.symm
  let b : Module.Basis (Fin (Module.finrank ℤ N)) ℤ M :=
    b0.reindex (Fintype.equivFinOfCardEq (Module.finrank_eq_card_chooseBasisIndex ℤ N).symm)
  exact (PointedCone.IsRationalPolyhedral.hasDivisor_logForm p hσ hσs halg b D hD).isCanonicalDivisor
    (PointedCone.IsRationalPolyhedral.topologicalKrullDim_affineToricVariety k p hσ hσs)

end MMP

end
