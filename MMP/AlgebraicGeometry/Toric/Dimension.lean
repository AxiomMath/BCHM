module
public import MMP.Analysis.Convex.RationalCone.Gordan
public import MMP.RingTheory.MonoidAlgebra.LatticeLaurentPolynomial
public import MMP.RingTheory.KrullDimension.FiniteTypeTrdeg
public import MMP.AlgebraicGeometry.Toric.FunctionField

/-!
# Dimension of an affine toric variety

Let `N` be a lattice of rank `n` with dual lattice `M`, write `N_ℝ = ℝ ⊗[ℤ] N`, let `σ ⊆ N_ℝ` be a
strictly convex rational polyhedral cone with dual cone `σ^∨ ⊆ ℝ ⊗[ℤ] M`, and let `P_σ = σ^∨ ∩ M`
be the monoid of its lattice points. Then the affine toric variety `X_σ = Spec ℂ[P_σ]` has
dimension `n`. Indeed `ℂ[P_σ]` is a finitely generated domain whose fraction field is the field of
fractions `ℂ(M)` of the group algebra `ℂ[M]`, and a basis of `M` identifies `ℂ(M)` with the
rational function field `ℂ(x₁, …, xₙ)`, of transcendence degree `n`; the dimension of a finite type
domain over a field is the transcendence degree of its fraction field.

## Main results

* `PointedCone.IsRationalPolyhedral.topologicalKrullDim_affineToricVariety`: for a strictly convex
  rational polyhedral cone `σ`, `dim X_σ = rank N`.

## Implementation notes

The coefficient field `ℂ` is generalized to any field `k`, and `N_ℝ` to the base change
`𝕜 ⊗[ℤ] N` for a linearly ordered field `𝕜`; the lattices are a finite free `ℤ`-module `N` and a
module `M` paired with it perfectly by `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`. The dimension of the scheme
`X_σ` is the Krull dimension `topologicalKrullDim` of its underlying space, and the rank of `N`
is `Module.finrank ℤ N`.

Strict convexity cannot be dropped: if `σ` contains a line, `P_σ` lies in a proper saturated
subgroup of `M` and `X_σ` has smaller dimension.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §1.3
-/

open TensorProduct

public section

namespace MMP

/-- The transcendence degree over `k` of a fraction field of the group algebra `k[M]` of a free
abelian group `M` with finite basis `b` is the cardinality of the basis. -/
private lemma toENat_trdeg_of_isFractionRing_addMonoidAlgebra {k M ι : Type*} [Field k]
    [AddCommGroup M] [Fintype ι] (b : Module.Basis ι ℤ M) (K : Type*) [Field K]
    [Algebra (AddMonoidAlgebra k M) K] [IsFractionRing (AddMonoidAlgebra k M) K] [Algebra k K]
    [IsScalarTower k (AddMonoidAlgebra k M) K] :
    (Algebra.trdeg k K).toENat = Fintype.card ι := by
  classical
  obtain ⟨hloc, -, hdom, -⟩ :=
    isLocalization_away_prod_X_and_isIntegrallyClosed_addMonoidAlgebra (k := k) b
  letI : Algebra (MvPolynomial ι k) (AddMonoidAlgebra k M) :=
    (MvPolynomial.aeval (R := k) fun i ↦ AddMonoidAlgebra.of' k M (b i)).toRingHom.toAlgebra
  have hloc' : IsLocalization.Away (∏ i, MvPolynomial.X i : MvPolynomial ι k)
      (AddMonoidAlgebra k M) := hloc
  haveI : IsDomain (AddMonoidAlgebra k M) := hdom
  haveI : IsScalarTower k (MvPolynomial ι k) (AddMonoidAlgebra k M) :=
    IsScalarTower.of_algebraMap_eq fun x =>
      ((MvPolynomial.aeval (R := k) fun i ↦ AddMonoidAlgebra.of' k M (b i)).commutes x).symm
  letI : Algebra (MvPolynomial ι k) K :=
    ((algebraMap (AddMonoidAlgebra k M) K).comp
      (algebraMap (MvPolynomial ι k) (AddMonoidAlgebra k M))).toAlgebra
  haveI : IsScalarTower (MvPolynomial ι k) (AddMonoidAlgebra k M) K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k (MvPolynomial ι k) K :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k (AddMonoidAlgebra k M) K,
        IsScalarTower.algebraMap_apply k (MvPolynomial ι k) (AddMonoidAlgebra k M) x]
      rfl
  have hs : (∏ i, MvPolynomial.X i : MvPolynomial ι k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => MvPolynomial.X_ne_zero i
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hs
  have hinj1 : Function.Injective (algebraMap (MvPolynomial ι k) (AddMonoidAlgebra k M)) :=
    IsLocalization.injective (AddMonoidAlgebra k M)
      (M := Submonoid.powers (∏ i, MvPolynomial.X i : MvPolynomial ι k)) hle
  have hinj2 : Function.Injective (algebraMap (AddMonoidAlgebra k M) K) :=
    IsFractionRing.injective (AddMonoidAlgebra k M) K
  haveI : FaithfulSMul (MvPolynomial ι k) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (hinj2.comp hinj1)
  haveI : FaithfulSMul (AddMonoidAlgebra k M) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj2
  haveI : Algebra.IsAlgebraic (MvPolynomial ι k) (AddMonoidAlgebra k M) :=
    IsLocalization.isAlgebraic (AddMonoidAlgebra k M)
      (Submonoid.powers (∏ i, MvPolynomial.X i : MvPolynomial ι k))
  haveI : Algebra.IsAlgebraic (AddMonoidAlgebra k M) K :=
    IsLocalization.isAlgebraic K (nonZeroDivisors (AddMonoidAlgebra k M))
  haveI : Algebra.IsAlgebraic (MvPolynomial ι k) K :=
    Algebra.IsAlgebraic.trans (MvPolynomial ι k) (AddMonoidAlgebra k M) K
  have h := lift_trdeg_add_eq k (MvPolynomial ι k) K
  rw [trdeg_eq_zero (R := MvPolynomial ι k) (A := K), MvPolynomial.trdeg_of_isDomain] at h
  have h2 := congrArg Cardinal.toENat h
  simpa using h2.symm

/-- The semigroup algebra of a finitely generated submonoid is a finitely generated algebra. -/
private lemma finiteType_supportedSubalgebra {k M : Type*} [CommRing k] [AddCommGroup M]
    (P : AddSubmonoid M) (hfg : P.FG) : Algebra.FiniteType k (supportedSubalgebra k P) := by
  classical
  obtain ⟨G, hG, hGfin⟩ := (AddSubmonoid.fg_iff P).mp hfg
  rw [← Subalgebra.fg_iff_finiteType]
  refine ⟨hGfin.toFinset.image (fun m => AddMonoidAlgebra.of' k M m), ?_⟩
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro f hf
    simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image] at hf
    obtain ⟨m, hmG, rfl⟩ := hf
    have hmP : m ∈ P := hG ▸ AddSubmonoid.subset_closure hmG
    rw [AddMonoidAlgebra.of'_apply]
    show _ ∈ AddMonoidAlgebra.supported k k (P : Set M)
    rw [AddMonoidAlgebra.supported_eq_span_single]
    exact Submodule.subset_span ⟨m, hmP, rfl⟩
  · intro f hf
    have hf' : f ∈ AddMonoidAlgebra.supported k k (P : Set M) := hf
    rw [AddMonoidAlgebra.supported_eq_span_single] at hf'
    have hle : Submodule.span k ((fun m => AddMonoidAlgebra.single m (1 : k)) '' (P : Set M)) ≤
        (Algebra.adjoin k (↑(hGfin.toFinset.image
          (fun m => AddMonoidAlgebra.of' k M m)) : Set (AddMonoidAlgebra k M))).toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      rw [← hG] at hm
      induction hm using AddSubmonoid.closure_induction with
      | mem x hx =>
        refine Algebra.subset_adjoin ?_
        simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image]
        exact ⟨x, hx, rfl⟩
      | zero =>
        have : (AddMonoidAlgebra.single (0 : M) (1 : k)) = 1 := rfl
        simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule, this]
        exact Subalgebra.one_mem _
      | add x y hx hy ihx ihy =>
        have : (AddMonoidAlgebra.single (x + y) (1 : k)) =
            AddMonoidAlgebra.single x 1 * AddMonoidAlgebra.single y 1 := by
          rw [AddMonoidAlgebra.single_mul_single, mul_one]
        simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule] at ihx ihy ⊢
        rw [this]
        exact Subalgebra.mul_mem _ ihx ihy
    exact hle hf'

/-- **Dimension of an affine toric variety.** For a strictly convex rational polyhedral cone
`σ ⊆ N_ℝ` and a field `k`, the affine toric variety `X_σ = Spec k[P_σ]` has dimension
`rank N`. -/
@[mmp "lem_tsr_toric_variety_dimension"]
public theorem PointedCone.IsRationalPolyhedral.topologicalKrullDim_affineToricVariety
    (k : Type*) [Field k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) :
    topologicalKrullDim (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) =
      (Module.finrank ℤ N : WithBot ℕ∞) := by
  classical
  let bN := Module.Free.chooseBasis ℤ N
  let b : Module.Basis (Module.Free.ChooseBasisIndex ℤ N) ℤ M :=
    bN.dualBasis.map p.toPerfPair.symm
  haveI : Module.Finite ℤ M := Module.Finite.of_basis b
  haveI : IsDomain (AddMonoidAlgebra k M) :=
    (isLocalization_away_prod_X_and_isIntegrallyClosed_addMonoidAlgebra (k := k) b).2.2.1
  have hfg := fg_toricMonoid p hσ
  haveI : Algebra.FiniteType k
      (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    finiteType_supportedSubalgebra _ hfg
  haveI : IsDomain (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    inferInstance
  haveI := PointedCone.IsRationalPolyhedral.isFractionRing_supportedSubalgebra_toricMonoid p hσ hσs
    k (FractionRing (AddMonoidAlgebra k M))
  have h1 := (ringKrullDim_eq_trdeg_of_finiteType.{_, _, _, 0} k
    (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (FractionRing (AddMonoidAlgebra k M))).1
  have h2 := toENat_trdeg_of_isFractionRing_addMonoidAlgebra (k := k) b
    (FractionRing (AddMonoidAlgebra k M))
  rw [← Module.finrank_eq_card_chooseBasisIndex] at h2
  change topologicalKrullDim (PrimeSpectrum _) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, h1, h2]
  rfl

end MMP

end
