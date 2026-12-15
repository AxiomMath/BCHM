module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.MMP.Compactification.KltCompactificationExistsAux

/-!
Helpers of card `lem_bmn_qp_ltm`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bmn_qp_ltm` is a card.
-/

@[expose] public section

namespace Helpers_lem_bmn_qp_ltm

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips




section IsoHelpers

variable {X X' : Scheme.{0}}

/-- The pull-back of an `ℝ`-Cartier combination along an isomorphism has the transported
coefficients. -/
theorem isRCartierPullback_of_coeff_iso
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    (e : X ⟶ X') [IsIso e] {D' : RDivisor X'} (hD' : IsCartierCombination D') {D : RDivisor X}
    (hDD' : ∀ P, D'.coeff (OpenWeilRestriction.primeDivisorMap e P) = D.coeff P) :
    IsRCartierPullback e D' D := by
  obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback e hD'
  have hGD : G = D := by
    refine Finsupp.ext fun P => ?_
    have h1 : e P.genericPoint = (OpenWeilRestriction.primeDivisorMap e P).genericPoint :=
      (OpenWeilRestriction.genericPoint_primeDivisorMap e P).symm
    have := MMP.Fourfold.coeff_eq_of_isRCartierPullback (f := e) P
      (OpenWeilRestriction.primeDivisorMap e P) h1 hG
    exact this.trans (hDD' P)
  exact hGD ▸ hG




end IsoHelpers

end Helpers_lem_bmn_qp_ltm
