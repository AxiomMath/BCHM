module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.Blowup.Charts
public import MMP.AlgebraicGeometry.Resolution.CurveOnSurface.PointBlowupComposites

/-!
Helpers of card `lem_tzn1_qt_torific_quotient_charts_blowup_charts`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_torific_quotient_charts_blowup_charts` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_torific_quotient_charts_blowup_charts

universe u

open CategoryTheory AlgebraicGeometry





/-- The localization `R_{a}` of `R = Γ(X, U)` at `a ∈ I(U)` carries the chart ring `R[I(U)/a]`:
transport of `affineBlowupAlgebra` along the `R`-algebra isomorphism between two localizations. -/
theorem exists_chartRingEquiv {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
    (b : I.ideal U) :
    haveI := U.2.isLocalization_basicOpen (b : Γ(X, U))
    ∃ e : Γ(blowUp I, (blowUpChartOpen I U b).1) ≃+*
        affineBlowupAlgebra (I.ideal U) (b : Γ(X, U)) Γ(X, X.basicOpen (b : Γ(X, U))),
      ∀ r : Γ(X, U), (e ((blowUpChartMap I U b).hom r) : Γ(X, X.basicOpen (b : Γ(X, U)))) =
        algebraMap Γ(X, U) Γ(X, X.basicOpen (b : Γ(X, U))) r := by
  haveI := U.2.isLocalization_basicOpen (b : Γ(X, U))
  let f : Localization.Away (b : Γ(X, U)) ≃ₐ[Γ(X, U)] Γ(X, X.basicOpen (b : Γ(X, U))) :=
    IsLocalization.algEquiv (Submonoid.powers (b : Γ(X, U))) _ _
  have hf : ∀ (y : Γ(X, U)) (m : Submonoid.powers (b : Γ(X, U))),
      f (IsLocalization.mk' (Localization.Away (b : Γ(X, U))) y m) =
        IsLocalization.mk' Γ(X, X.basicOpen (b : Γ(X, U))) y m := by
    intro y m
    rw [IsLocalization.eq_mk'_iff_mul_eq]
    have : algebraMap Γ(X, U) Γ(X, X.basicOpen (b : Γ(X, U))) m =
        f (algebraMap Γ(X, U) (Localization.Away (b : Γ(X, U))) m) := (f.commutes m).symm
    rw [this, ← map_mul, IsLocalization.mk'_spec, f.commutes]
  have hmap : (affineBlowupAlgebra (I.ideal U) (b : Γ(X, U)) (Localization.Away (b : Γ(X, U)))).map
      (f : Localization.Away (b : Γ(X, U)) →ₐ[Γ(X, U)] Γ(X, X.basicOpen (b : Γ(X, U)))) =
      affineBlowupAlgebra (I.ideal U) (b : Γ(X, U)) Γ(X, X.basicOpen (b : Γ(X, U))) := by
    unfold affineBlowupAlgebra
    rw [AlgHom.map_adjoin]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, hf y _⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, (hf y _)⟩
  let e1 : affineBlowupAlgebra (I.ideal U) (b : Γ(X, U)) (Localization.Away (b : Γ(X, U))) ≃ₐ[Γ(X, U)]
      affineBlowupAlgebra (I.ideal U) (b : Γ(X, U)) Γ(X, X.basicOpen (b : Γ(X, U))) :=
    (AlgEquiv.subalgebraMap f _).trans (Subalgebra.equivOfEq _ _ hmap)
  refine ⟨(blowUpChartRingIso I U b).commRingCatIsoToRingEquiv.trans e1.toRingEquiv, fun r ↦ ?_⟩
  have h1 := blowUpChartRingIso_hom_blowUpChartMap I U b r
  change ((e1 ((blowUpChartRingIso I U b).hom.hom ((blowUpChartMap I U b).hom r)) :
    affineBlowupAlgebra _ _ _) : Γ(X, X.basicOpen (b : Γ(X, U)))) = _
  rw [h1]
  exact f.commutes r

end Helpers_lem_tzn1_qt_torific_quotient_charts_blowup_charts
