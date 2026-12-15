module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.AbsoluteDefs
public import MMP.AlgebraicGeometry.MMP.Induction.Nonvanishing
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverSpec
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# Relative non-vanishing implies absolute non-vanishing

For every `d : ℕ`, the statement `Nonvanishing d` (non-vanishing for projective morphisms in
dimension `d`) implies `AbsoluteNonvanishing d` (non-vanishing for projective varieties over `ℂ`
in dimension `d`). A projective variety `Y` over `ℂ` is projective over `Spec ℂ` via the structure
morphism `Y ⟶ Spec ℂ`, and `ℝ`-linear equivalence of divisors on `Y` relative to `Spec ℂ`
coincides with absolute `ℝ`-linear equivalence of divisors on `Y`.

## Main results

* `BCHM.Nonvanishing.absoluteNonvanishing`: `Nonvanishing d → AbsoluteNonvanishing d`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- If `Nonvanishing d` holds, then `AbsoluteNonvanishing d` holds. -/
@[mmp "lem_bnv_absolute_of_thm_d"]
public theorem Nonvanishing.absoluteNonvanishing {d : ℕ} (h : Nonvanishing d) :
    AbsoluteNonvanishing d := by
  intro Y sY _ _ _ _ _ hY K Δ hklt hbig hpe
  have hGP : IsGrothendieckProjective sY := (isProjectiveVariety_iff_isProjective ℂ sY).mp hY
  have hU : Mori.IsProjectiveVariety ℂ (𝟙 (Spec (.of ℂ))) := by
    rw [Mori.isProjectiveVariety_iff]
    refine ⟨{ }, ?_⟩
    exact isProjectiveMorphism_of_isProjective _ (Stacks.Ample.unitModule (Spec (.of ℂ)))
      (Stacks.Ample.isAmple_unitModule_of_isAffine (Spec (.of ℂ)))
      (Stacks.FiniteMorphismProjective.isProjective_of_isFinite_of_isAffine (𝟙 (Spec (.of ℂ))))
  haveI : IsNormal (Spec (.of ℂ)) := isNormal_spec_of_isIntegrallyClosed ℂ
  obtain ⟨G, hG, hlin⟩ := h (Spec (.of ℂ)) (𝟙 _) hU Y sY sY hGP (Category.comp_id _) K Δ hklt hbig hpe
  exact ⟨G, hG, (RDivisor.rLinearlyEquivalentOver_spec_iff sY _ _).1 hlin⟩

end MMP.BCHM
