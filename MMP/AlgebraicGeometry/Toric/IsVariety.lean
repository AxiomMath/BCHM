module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.Analysis.Convex.RationalCone.Gordan
public import MMP.RingTheory.MonoidAlgebra.LatticeLaurentPolynomial
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebra

/-!
# Affine toric varieties are varieties

Let `A` be a linearly ordered field, `M` a finitely generated torsion-free abelian group,
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` a pairing and `σ ⊆ A ⊗[ℤ] N` a rational polyhedral cone, with toric
monoid `P_σ = toricMonoid A p σ`. For a field `k`, the affine toric variety
`X_σ = Spec k[P_σ]` is a variety over `k`: it is affine, hence separated; it is of finite type
because the monoid `P_σ` is finitely generated (`fg_toricMonoid`), so `k[P_σ]` is generated
by finitely many characters; and it is integral because `k[P_σ]` is a subring of the domain
`k[M]`. Taking `M` the dual of a lattice `N`, `A = ℝ` and `k = ℂ` recovers the statement that
the affine toric variety of a rational polyhedral cone is a complex variety.

## Main results

* `isVariety_affineToricVariety`: for a field `k`, a finitely generated torsion-free abelian
  group `M`, a pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` and a rational polyhedral cone `σ ⊆ A ⊗[ℤ] N`,
  the scheme `affineToricVariety k A p σ`, with its structure morphism to `Spec k`, is a
  variety over `k`.

## Implementation notes

The structure morphism `X_σ → Spec k` is `Spec.map` of the algebra map `k → k[P_σ]`. The
statement holds over any field `k`, and for an arbitrary linearly ordered field `A` in place of
`ℝ`. Strict convexity of `σ` is not needed. Torsion-freeness of `M` is needed: a torsion
element `m ∈ M` pairs to `0` with every `u ∈ N`, so lies in `P_σ`, and `χ^m - 1` is then a zero
divisor of `k[P_σ]` whenever `m ≠ 0`. The field `k` and the group `M` live in one universe, so
that `X_σ` and `Spec k` are schemes in the same universe.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], Theorem 1.2.18
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §1.3
-/

open TensorProduct AlgebraicGeometry

namespace MMP

universe u

/-- The monoid algebra `k[P]` of a finitely generated submonoid `P` of `M` is a finitely
generated `k`-algebra. -/
public theorem finiteType_supportedSubalgebra {k : Type*} [CommRing k] {M : Type*}
    [AddCommGroup M] {P : AddSubmonoid M} (hfg : P.FG) :
    Algebra.FiniteType k (supportedSubalgebra k P) := by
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

/-- **Affine toric varieties are varieties.** For a field `k`, a finitely generated torsion-free
abelian group `M`, a pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` and a rational polyhedral cone
`σ ⊆ A ⊗[ℤ] N`, the affine toric variety `X_σ = Spec k[P_σ]`, with structure morphism induced
by `k → k[P_σ]`, is a variety over `k`. -/
@[mmp "lem_tsr_toric_variety_is_variety"]
public theorem isVariety_affineToricVariety {k : Type u} [Field k] {A : Type*} [Field A]
    [LinearOrder A] [IsStrictOrderedRing A] {M : Type u} [AddCommGroup M] [Module.Finite ℤ M]
    [IsAddTorsionFree M] {N : Type*} [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    {σ : _root_.PointedCone A (A ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ) :
    Mori.IsVariety k (Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k (toricMonoid A p (σ : Set (A ⊗[ℤ] N)))))) :
      affineToricVariety k A p (σ : Set (A ⊗[ℤ] N)) ⟶ Spec (.of k)) := by
  classical
  set P := toricMonoid A p (σ : Set (A ⊗[ℤ] N))
  haveI := finiteType_supportedSubalgebra (k := k) (fg_toricMonoid p hσ)
  haveI : IsDomain (AddMonoidAlgebra k M) := by
    haveI : Module.IsTorsionFree ℤ M := Module.isTorsionFree_int_iff_hasUniqueDiv.2
      ⟨fun _ hn _ _ => IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hn (.all _ _)⟩
    haveI : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
    exact (isLocalization_away_prod_X_and_isIntegrallyClosed_addMonoidAlgebra
      (k := k) (Module.Free.chooseBasis ℤ M)).2.2.1
  haveI : IsDomain (supportedSubalgebra k P) := inferInstance
  have h2 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap k (supportedSubalgebra k P)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact (Mori.isVariety_iff k _).mpr ⟨inferInstance, inferInstance, h2, inferInstance⟩

end MMP
