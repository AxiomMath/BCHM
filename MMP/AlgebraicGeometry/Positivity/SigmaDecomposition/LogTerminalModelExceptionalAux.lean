module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Divisor.ExceptionalPushforward
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Resolution.SncPreservingLogResolution
public import MMP.AlgebraicGeometry.Resolution.Surface.ExceptionalLocus
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary

/-!
Helpers of card `lem_bnv_ltm_exceptional_n_sigma`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bnv_ltm_exceptional_n_sigma` is a card.
-/

@[expose] public section

namespace Helpers_lem_bnv_ltm_exceptional_n_sigma

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips




section Helpers


/-- A divisor with a pull-back is an `ℝ`-Cartier combination. -/
theorem isCartierCombination_of_isRCartierPullback_aux {X Y : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X}
    {D : RDivisor X} {G : RDivisor Y} (h : IsRCartierPullback f D G) : IsCartierCombination D := by
  obtain ⟨m, r, L, L', hL, hD, -, -⟩ := h
  exact ⟨m, r, L, hL, by rw [hD]; simp only [toRDivisor_eq_mapCoeffs]⟩






/-- The pull-back of an `ℝ`-Cartier divisor is an `ℝ`-Cartier combination. -/
theorem isCartierCombination_of_isRCartierPullback_right_aux {X Y : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X}
    {D : RDivisor X} {G : RDivisor Y} (h : IsRCartierPullback f D G) : IsCartierCombination G := by
  obtain ⟨m, r, L, L', hL, -, hpb, hG⟩ := h
  exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hL j), hG⟩





end Helpers

end Helpers_lem_bnv_ltm_exceptional_n_sigma
