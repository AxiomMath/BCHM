module
public import MMP.Analysis.Convex.RationalCone.Saturation
public import MMP.AlgebraicGeometry.Normalization.IntegrallyClosedOfNormalSpec
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebraDomain
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebraFractionRing

/-!
# Normal semigroup algebras have saturated monoids

Let `M` be a free abelian group (for instance a lattice), `R` an integral domain and `S ⊆ M` a
submonoid with `S - S = M`. Write `R[M]` for the group algebra of `M` over `R`, with basis the
characters `χ^m` for `m ∈ M`, and `R[S] ⊆ R[M]` for the subalgebra spanned by the `χ^s` with
`s ∈ S`. The saturation of `S` is `sat(S) = {m ∈ M : k • m ∈ S for some k ≥ 1}`. If `Spec R[S]` is
a normal scheme, then `sat(S) = S`.

Normality makes `R[S]` integrally closed in its fraction field, which is the fraction field `R(M)`
of `R[M]` since `S - S = M`. For `m ∈ sat(S)` with `k • m ∈ S`, the character `χ^m` is a root of
`T^k - χ^{k • m}`, hence integral over `R[S]`, hence lies in `R[S]`, so `m ∈ S`.

## Main results

* `AddSubmonoid.nsmulSaturation_eq_self_of_isNormal`: if `Spec R[S]` is normal and `S - S = M`,
  then `sat(S) = S`.

## Implementation notes

The source [CLS11] works over `ℂ`, with `M` a lattice and `S` finitely generated. The result
`nsmulSaturation_eq_self_of_isNormal` assumes neither finite generation of `S` nor finite rank of
`M`, and allows `R` to be any integral domain. The condition `S - S = M` is written
`∀ m, ∃ s ∈ S, ∃ s' ∈ S, m = s - s'`, and normality of `Spec R[S]` is `AlgebraicGeometry.IsNormal`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.3
-/

@[expose] public section

namespace MMP

namespace AddSubmonoid

open AlgebraicGeometry

/-- **Normal semigroup algebras have saturated monoids.** Let `R` be an integral domain, `M` a
free abelian group and `S ⊆ M` a submonoid with `S - S = M`. If `Spec R[S]` is normal, then `S`
equals its saturation `sat(S) = {m ∈ M : k • m ∈ S for some k ≥ 1}`. -/
@[mmp "lem_tsr_res2_normal_chart_saturated"]
public theorem nsmulSaturation_eq_self_of_isNormal {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module.Free ℤ M] {S : _root_.AddSubmonoid M}
    (hSM : ∀ m : M, ∃ s ∈ S, ∃ s' ∈ S, m = s - s')
    [IsNormal (Spec (.of (supportedSubalgebra R S)))] :
    nsmulSaturation S = S := by
  classical
  refine le_antisymm ?_ (fun m hm => ⟨1, one_ne_zero, by simpa using hm⟩)
  rintro m ⟨k, hk, hkm⟩
  haveI : IsDomain (supportedSubalgebra R S) := isDomain_supportedSubalgebra S
  haveI : IsIntegrallyClosed (supportedSubalgebra R S) := isIntegrallyClosed_of_isNormal_spec _
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  haveI : IsDomain (AddMonoidAlgebra R M) := inferInstance
  haveI := isFractionRing_supportedSubalgebra (R := R) hSM
  have hint : IsIntegral (supportedSubalgebra R S) (algebraMap (AddMonoidAlgebra R M)
      (FractionRing (AddMonoidAlgebra R M)) (AddMonoidAlgebra.single m (1 : R))) := by
    refine IsIntegral.of_pow (Nat.pos_of_ne_zero hk) ?_
    have : (algebraMap (AddMonoidAlgebra R M) (FractionRing (AddMonoidAlgebra R M))
        (AddMonoidAlgebra.single m (1 : R))) ^ k =
        algebraMap (supportedSubalgebra R S) (FractionRing (AddMonoidAlgebra R M))
          ⟨AddMonoidAlgebra.single (k • m) (1 : R), by
            have h : AddMonoidAlgebra.single (k • m) (1 : R) ∈
                AddMonoidAlgebra.supported R R (S : Set M) := by
              rw [AddMonoidAlgebra.supported_eq_span_single]
              exact Submodule.subset_span ⟨_, hkm, rfl⟩
            exact h⟩ := by
      rw [← map_pow, AddMonoidAlgebra.single_pow]
      simp only [one_pow]
      rfl
    rw [this]
    exact isIntegral_algebraMap
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hf' : f.1 = AddMonoidAlgebra.single m (1 : R) :=
    IsFractionRing.injective (AddMonoidAlgebra R M) (FractionRing (AddMonoidAlgebra R M)) hf
  have hmem : f.1 ∈ AddMonoidAlgebra.supported R R (S : Set M) := f.2
  rw [hf', AddMonoidAlgebra.mem_supported] at hmem
  apply hmem
  show m ∈ ((Finsupp.single m (1 : R)).support : Set M)
  simp

end AddSubmonoid

end MMP

end
