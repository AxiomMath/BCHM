module

public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Divisor.AmpleSectionDivisor
public import MMP.AlgebraicGeometry.MMP.Abundance.NumericalDimensionOnePencil

/-!
# Effective Cartier divisors through a closed set avoiding finitely many points

Let `U` be a normal quasi-projective variety over a field `k`, `T ⊆ U` a closed subset and `S ⊆ U`
a nonempty finite set of points disjoint from `T`. There is an effective Cartier divisor `H` on `U`
with `T ⊆ Supp H` and `S ∩ Supp H = ∅`.

For an ample invertible sheaf `L` on `U`, some power `L^{⊗ n}` has a nonzero global section `s`
whose nonvanishing locus `U_s` contains `S` and is disjoint from `T`. The divisor of zeros of `s`
is an effective Cartier divisor `H` with `Supp H = U ∖ U_s`, so `T ⊆ Supp H` and `S ∩ Supp H = ∅`.

## Main results

* `IsQuasiProjectiveVariety.exists_isCartier_isEffective_subset_supp`: on a normal quasi-projective
  variety `U`, for a closed `T ⊆ U` and a nonempty finite `S ⊆ U` disjoint from `T`, there is an
  effective Cartier divisor `H` with `T ⊆ Supp H` and `S ∩ Supp H = ∅`.

## Implementation notes

`IsQuasiProjectiveVariety.exists_isCartier_isEffective_subset_supp` takes `[IsLocallyNoetherian U]`
as an instance argument, although `U` is locally Noetherian as a scheme of finite type over `k`,
because the Cartier condition `Divisor.IsCartier` needs local Noetherianity in order to be stated.

The nonemptiness of `S` cannot be dropped: for `S = ∅` and `T = U` no divisor `H` has
`T ⊆ Supp H`, because the generic point of `U` never lies in the support of a divisor.

## References

* [Stacks Project, Tag 09NV](https://stacks.math.columbia.edu/tag/09NV)
* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
-/

open CategoryTheory AlgebraicGeometry Opposite RingedSpaceModuleAdjunction Stacks.Ample

universe u

namespace MMP.Mori

/-- **An effective Cartier divisor through a closed set, avoiding finitely many points.** On a
normal quasi-projective variety `U` over `k`, for a closed `T ⊆ U` and a nonempty finite `S ⊆ U`
disjoint from `T`, there is an effective Cartier divisor `H` with `T ⊆ Supp H` and
`S ∩ Supp H = ∅`. -/
@[mmp "lem_bpr_ample_section_divisor"]
public theorem IsQuasiProjectiveVariety.exists_isCartier_isEffective_subset_supp {k : Type u}
    [Field k] {U : Scheme.{u}} {f : U ⟶ Spec (.of k)} (hU : IsQuasiProjectiveVariety k f)
    [IsLocallyNoetherian U] [IsNormal U] {T : Set U} (hT : IsClosed T) {S : Set U}
    (hS : S.Finite) (hSne : S.Nonempty) (hST : Disjoint S T) :
    ∃ H : Divisor U, H.IsCartier ∧ H.IsEffective ∧ T ⊆ H.supp ∧ Disjoint S H.supp := by
  obtain ⟨hvar, hqp⟩ := (isQuasiProjectiveVariety_iff k f).1 hU
  have : AlgebraicGeometry.IsIntegral U := hvar.toIsIntegral
  have : QuasiCompact f := hvar.toQuasiCompact
  have : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace f
  have := isInvertibleModule_unit (Spec (.of k))
  obtain ⟨L, hLinv, hL⟩ := exists_isAmple_of_isQuasiProjective f (unitModule _)
    (isAmple_unitModule_of_isAffine _) hqp
  obtain ⟨n, -, s, -, hSs, hsT⟩ :=
    Stacks.AmpleFiniteAffineNonvanishing.exists_affine_nonvanishingOpen_containing_finite L hL hS
      ⟨Tᶜ, hT.isOpen_compl⟩ fun x hx => Set.disjoint_left.1 hST hx
  rw [Stacks.AmpleTheory.coe_powNonvanishingOpen] at hSs hsT
  have : SheafOfModules.IsInvertible U.sheaf.obj U.ringCatSheaf.property
      (tensorPowModule U L (n : ℤ)) :=
    InvertibleSheafGeneral.isInvertible_of_isInvertibleModule _
  have hne0 : s ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hSne
    simpa using hSs hx
  have hevaltop : (Stacks.SheafOfModules.sectionsOfTop
      (tensorPowModule U L (n : ℤ)) s).eval (op ⊤) = s :=
    Stacks.SheafOfModules.sectionsOfTop_eval_top _ s
  have hreg : IsRegularSection U.sheaf.obj U.ringCatSheaf.property
      (Stacks.SheafOfModules.sectionsOfTop (tensorPowModule U L (n : ℤ)) s) :=
    isRegularSection_of_eval_top_ne_zero _ _ (by rwa [hevaltop])
  have hZc := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection U _ _).2 hreg
  obtain ⟨M, -, hMc, ⟨eM⟩, -⟩ :=
    MMP.Threefold.Resolution.exists_divisor_of_isEffectiveCartierDivisor _ hZc
  let e : tensorPowModule U L (n : ℤ) ≅ M.divisorialSheaf :=
    invertibleSheafIsoZeroSchemeOfIsRegularSection _ _ hreg ≪≫ eM.symm
  let t' : Γ(M.divisorialSheaf, ⊤) := (e.hom.app ⊤).hom s
  have hnv : nonvanishingLocus M.divisorialSheaf t' =
      nonvanishingLocus (tensorPowModule U L (n : ℤ)) s :=
    Stacks.CokernelSupport.nonvanishingLocus_iso_app e s
  let t : M.divisorialSubmodule ⊤ := t'
  have ht : t ≠ 0 := by
    intro h0
    have h0' : t' = 0 := h0
    obtain ⟨x, hx⟩ := hSne
    have hx' := hSs hx
    rw [← hnv, h0', nonvanishingLocus_zero] at hx'
    exact hx'
  have hsupp : nonvanishingLocus (tensorPowModule U L (n : ℤ)) s =
      ((M.zeroDivisor t ht).supp : Set U)ᶜ :=
    hnv.symm.trans (Divisor.nonvanishingLocus_eq_compl_supp_zeroDivisor hMc t ht)
  refine ⟨M.zeroDivisor t ht, ?_, DivisorWithCoeffs.isEffective_iff_nonneg.2
    (M.zeroDivisor_nonneg t ht), fun x hx => ?_, Set.disjoint_left.2 fun x hx hxH => ?_⟩
  · rw [Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add hMc
  · by_contra hxH
    have : x ∈ nonvanishingLocus (tensorPowModule U L (n : ℤ)) s := by
      rw [hsupp]; exact hxH
    exact hsT this hx
  · have := hSs hx
    rw [hsupp] at this
    exact this hxH

end MMP.Mori
