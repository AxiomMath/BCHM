module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Positivity.BigRestrictOpenBase
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Positivity.AmpleOpenImmersion

/-!
# Relative pseudo-effectivity from an open subset of the base

Let `π̄ : X̄ ⟶ Ū` be a projective morphism from a normal variety `X̄` to a variety `Ū` over a
field `k`, let `U ⊆ Ū` be an open subset, and let `π = π̄|_U : X = π̄⁻¹(U) ⟶ U` be the
restriction. If `D̄` is an `ℝ`-divisor on `X̄` whose restriction `D̄|_X` is pseudo-effective
over `U`, then `D̄` is pseudo-effective over `Ū`.

## Main results

* `Mori.RDivisor.IsPseudoEffectiveOver.of_restrictOpen`: pseudo-effectivity of `D̄|_X` over `U`
  implies pseudo-effectivity of `D̄` over `Ū`.

## Implementation notes

The open subscheme `X = π̄⁻¹(U)` is `πbar ⁻¹ᵁ U`, the restricted morphism is `πbar ∣_ U`, and
`D̄|_X` is `Mori.DivisorWithCoeffs.restrictOpen`. Pseudo-effectivity over the base is stated for
irreducible quasi-compact schemes, so `X` is assumed irreducible (in particular nonempty, so that
`U` is nonempty) and quasi-compact; both hold for a nonempty open subset of the noetherian
irreducible space `X̄`. Normality of `Ū` is not needed: `Ū` is only required to be a variety, which
fixes its dimension. That `X̄` is a variety follows from `π̄` being projective and `X̄` being
irreducible and normal.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

/-- The restriction to `π̄⁻¹(U)` of a Cartier divisor ample over the base is ample over `U`. -/
private theorem isRelativelyAmpleCartier_restrictOpen {Xbar Ubar : Scheme.{u}}
    [IsIntegral Xbar] [IsLocallyNoetherian Xbar] [IsNormal Xbar] [CompactSpace Xbar]
    (πbar : Xbar ⟶ Ubar) (U : Ubar.Opens)
    [CompactSpace (πbar ⁻¹ᵁ U)] [Nonempty (πbar ⁻¹ᵁ U)] {L : Divisor Xbar}
    (hL : MMP.Flips.IsRelativelyAmpleCartier πbar L) :
    MMP.Flips.IsRelativelyAmpleCartier (πbar ∣_ U) (L.restrictOpen (πbar ⁻¹ᵁ U)) := by
  obtain ⟨hLc, hamp⟩ := hL
  haveI := hLc.isInvertibleModule_divisorialSheaf
  haveI : IsDominant (πbar ⁻¹ᵁ U).ι :=
    Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  have hc := Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen hLc (πbar ⁻¹ᵁ U)
  refine ⟨hc, ?_⟩
  haveI := hc.isInvertibleModule_divisorialSheaf
  intro V hV
  exact (πbar ⁻¹ᵁ U).ι.isAmple_restrict_of_isAmple_restrict_image ((πbar ∣_ U) ⁻¹ᵁ V) _
    (image_morphismRestrict_preimage πbar U V) _ _
    ((Divisor.divisorialSheafRestrictOpenIso L (πbar ⁻¹ᵁ U)) ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback (πbar ⁻¹ᵁ U).ι).app _)
    (hamp (U.ι ''ᵁ V) (hV.image_of_isOpenImmersion U.ι))

/-- The restriction to `π̄⁻¹(U)` of an `ℝ`-divisor ample over the base is ample over `U`. -/
private theorem isRelativelyAmple_restrictOpen {Xbar Ubar : Scheme.{u}}
    [IsIntegral Xbar] [IsLocallyNoetherian Xbar] [IsNormal Xbar] [CompactSpace Xbar]
    (πbar : Xbar ⟶ Ubar) (U : Ubar.Opens)
    [CompactSpace (πbar ⁻¹ᵁ U)] [Nonempty (πbar ⁻¹ᵁ U)] {A : RDivisor Xbar}
    (hA : MMP.Flips.IsRelativelyAmple πbar A) :
    MMP.Flips.IsRelativelyAmple (πbar ∣_ U) (DivisorWithCoeffs.restrictOpen (πbar ⁻¹ᵁ U) A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  refine ⟨m, r, fun j => (L j).restrictOpen (πbar ⁻¹ᵁ U), hm, hr,
    fun j => isRelativelyAmpleCartier_restrictOpen πbar U (hL j), ?_⟩
  refine DivisorWithCoeffs.ext' fun P => ?_
  simp only [DivisorWithCoeffs.coeff_restrictOpen, Divisor.coeff_toRDivisor,
    MMP.Flips.coeff_sum_smul_toRDivisor]

/-- Let `π̄ : X̄ ⟶ Ū` be projective, with `X̄` normal and `Ū` a variety over `k`, and let
`U ⊆ Ū` be open. If the restriction of `D̄` to `π̄⁻¹(U)` is pseudo-effective over `U` along
`π̄ ∣_ U`, then `D̄` is pseudo-effective over `Ū` along `π̄`. -/
@[mmp "lem_bqp_restrict_pseff"]
public theorem IsPseudoEffectiveOver.of_restrictOpen {k : Type u} [Field k]
    {Xbar Ubar : Scheme.{u}} [IsLocallyNoetherian Xbar] [IsNormal Xbar] [IrreducibleSpace Xbar]
    [CompactSpace Xbar] {sUbar : Ubar ⟶ Spec (.of k)} (hUbar : IsVariety k sUbar)
    {πbar : Xbar ⟶ Ubar} (hπ : IsGrothendieckProjective πbar) (U : Ubar.Opens)
    [IrreducibleSpace (πbar ⁻¹ᵁ U)] [CompactSpace (πbar ⁻¹ᵁ U)] {D : RDivisor Xbar}
    (hD : IsPseudoEffectiveOver (πbar ∣_ U) (DivisorWithCoeffs.restrictOpen (πbar ⁻¹ᵁ U) D)) :
    D.IsPseudoEffectiveOver πbar := by
  classical
  obtain ⟨-, hD'⟩ := hD
  refine ⟨hπ, fun A hA ε hε => ?_⟩
  haveI : IsReduced Xbar := isReduced_of_isReduced_stalk Xbar
  haveI : IsIntegral Xbar := isIntegral_of_irreducibleSpace_of_isReduced Xbar
  haveI : Nonempty (πbar ⁻¹ᵁ U) := IrreducibleSpace.toNonempty
  haveI : LocallyOfFiniteType sUbar := hUbar.toLocallyOfFiniteType
  haveI : IsIntegral Ubar := hUbar.toIsIntegral
  have hAU := isRelativelyAmple_restrictOpen πbar U hA
  have h := hD' _ hAU ε hε
  have hsum : DivisorWithCoeffs.restrictOpen (πbar ⁻¹ᵁ U) D +
      ε • DivisorWithCoeffs.restrictOpen (πbar ⁻¹ᵁ U) A =
      DivisorWithCoeffs.restrictOpen (πbar ⁻¹ᵁ U) (D + ε • A) := by
    refine DivisorWithCoeffs.ext' fun P => ?_
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      DivisorWithCoeffs.coeff_restrictOpen]
  rw [hsum] at h
  exact (isBigOver_restrictOpen_iff (sU := sUbar) hπ U (D + ε • A)).1 h

end RDivisor

end MMP.Mori
