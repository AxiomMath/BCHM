module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Positivity.Ample.CartierThroughClosedAvoidingPoints

/-!
# An ample Cartier divisor avoiding a point

Let `U` be a normal quasi-projective variety over a field `k` and `ξ ∈ U` a point. Then there is
a Cartier divisor `M` on `U`, ample over `Spec k`, with `ξ ∉ Supp M`.

`U` carries an ample invertible sheaf `L`, and some power `L^{⊗ n}` has a global section `s` not
vanishing at `ξ`. The divisor of zeros `M` of `s` is an effective Cartier divisor with
`𝒪_U(M) ≅ L^{⊗ n}`, which is ample, and `Supp M` is the vanishing locus of `s`, which misses `ξ`.

## Main results

* `Mori.IsQuasiProjectiveVariety.exists_isRelativelyAmpleCartier_notMem_supp`: the ample Cartier
  divisor `M` with `ξ ∉ Supp M`.

## Implementation notes

[BCHM] states the existence of an ample Cartier divisor avoiding a given point for a normal
projective variety over `ℂ`. The construction of `M` from a section of `L^{⊗ n}` only uses an
ample invertible sheaf on `U`, so here `U` is a normal quasi-projective variety over an arbitrary
field; a projective variety is quasi-projective. Ampleness is `Flips.IsRelativelyAmpleCartier`
along the structure morphism `U ⟶ Spec k`. The instances `IsLocallyNoetherian U`, `IsNormal U`
and `CompactSpace U` follow from `U` being a normal variety; they are assumed because
`Flips.IsRelativelyAmpleCartier` is stated under them.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Opposite RingedSpaceModuleAdjunction Stacks.Ample

namespace MMP.Mori

/-- **An ample Cartier divisor avoiding a point.** On a normal quasi-projective variety
`f : U ⟶ Spec k` there is, for every point `ξ ∈ U`, a Cartier divisor `M` that is ample over
`Spec k` with `ξ ∉ Supp M`. -/
@[mmp "lem_bcv_model_ample_cartier_avoiding_point"]
public theorem IsQuasiProjectiveVariety.exists_isRelativelyAmpleCartier_notMem_supp
    {k : Type u} [Field k] {U : Scheme.{u}} {f : U ⟶ Spec (.of k)}
    (hU : IsQuasiProjectiveVariety k f) [IsLocallyNoetherian U] [IsNormal U] [CompactSpace U]
    (ξ : U) :
    ∃ M : Divisor U, Flips.IsRelativelyAmpleCartier f M ∧ ξ ∉ M.supp := by
  classical
  obtain ⟨hvar, hqp⟩ := (isQuasiProjectiveVariety_iff k f).1 hU
  have : AlgebraicGeometry.IsIntegral U := hvar.toIsIntegral
  have hqc : QuasiCompact f := hvar.toQuasiCompact
  have := isInvertibleModule_unit (Spec (.of k))
  obtain ⟨L, hLinv, hL⟩ := exists_isAmple_of_isQuasiProjective f (unitModule _)
    (isAmple_unitModule_of_isAffine _) hqp
  obtain ⟨n, hn, s, -, hSs, -⟩ :=
    Stacks.AmpleFiniteAffineNonvanishing.exists_affine_nonvanishingOpen_containing_finite L hL
      (Set.finite_singleton ξ) ⊤ (fun _ _ => trivial)
  rw [Stacks.AmpleTheory.coe_powNonvanishingOpen] at hSs
  have : SheafOfModules.IsInvertible U.sheaf.obj U.ringCatSheaf.property
      (tensorPowModule U L (n : ℤ)) :=
    InvertibleSheafGeneral.isInvertible_of_isInvertibleModule _
  have hne0 : s ≠ 0 := by
    rintro rfl
    simpa using hSs (Set.mem_singleton ξ)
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
    have hx' := hSs (Set.mem_singleton ξ)
    rw [← hnv, h0', nonvanishingLocus_zero] at hx'
    exact hx'
  have hsupp : nonvanishingLocus (tensorPowModule U L (n : ℤ)) s =
      ((M.zeroDivisor t ht).supp : Set U)ᶜ :=
    hnv.symm.trans (Divisor.nonvanishingLocus_eq_compl_supp_zeroDivisor hMc t ht)
  have hlin : (M.zeroDivisor t ht).LinearlyEquivalent M :=
    ⟨_, by rw [Divisor.zeroDivisor_eq]; abel⟩
  have hHc : (M.zeroDivisor t ht).IsCartier := by
    rw [Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add hMc
  haveI := hHc.isInvertibleModule_divisorialSheaf
  have hHL : Stacks.Ample.IsAmple U (M.zeroDivisor t ht).divisorialSheaf :=
    (Stacks.RelativeVeryAmple.isAmple_congr _ _ (hlin.divisorialSheafIso ≪≫ e.symm)).2
      (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple _ n hn hL)
  refine ⟨M.zeroDivisor t ht, ⟨hHc, fun V hV => ?_⟩, fun hxH => ?_⟩
  · have hc : IsCompact (f ⁻¹' (V : Set (Spec (.of k)))) :=
      QuasiCompact.isCompact_preimage (f := f) V V.isOpen hV.isCompact
    haveI : IsIso (⊤ : U.Opens).ι := by
      rw [← Scheme.topIso_hom]; infer_instance
    exact Stacks.RelativeAmpleComposition.isAmple_restrict_of_le (le_top) _
      (Stacks.AmpleBridge.isAmple_pullbackModule_of_isIso _ _ hHL)
      (isCompact_iff_compactSpace.1 hc)
  · have := hSs (Set.mem_singleton ξ)
    rw [hsupp] at this
    exact this hxH

end MMP.Mori

end
