module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Flip.PlFlipFromRestrictedAlgebra
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.MMP.MinimalModel.DiscrepancyComparisonCommonBase

/-!
Helpers of card `thm_bqp_a_of_c`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `thm_bqp_a_of_c` is a card.
-/

@[expose] public section

namespace Helpers_thm_bqp_a_of_c

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips




section Aux

/-- A `ℚ`-Cartier `ℚ`-divisor which is `f`-ample as an `ℝ`-divisor has an `f`-ample Cartier
multiple. -/
theorem hasRelativelyAmpleMultiple_of_isRelativelyAmple_aux {X Y : Scheme.{0}}
    [IsIntegral X] [CompactSpace X] [IsLocallyNoetherian X] [IsNormal X]
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX)
    (hY : IsNormalVariety ℂ sY) {f : X ⟶ Y} [IsProper f] (hf : f ≫ sY = sX) {D : QDivisor X}
    (hD : D.IsQCartier) (h : MMP.Flips.IsRelativelyAmple f (QDivisor.toRDivisor D)) :
    D.HasRelativelyAmpleMultiple f := by
  have : QuasiCompact sX := hX.1.toQuasiCompact
  have : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  have : IsNormal Y := hY.2
  obtain ⟨m, hm, D', hD', hC⟩ := hD.exists_pos
  obtain ⟨n, r, Ls, hn, hr, hLs, hsum⟩ := h
  have hR : MMP.Flips.IsRelativelyAmple f (Divisor.toRDivisor D') := by
    refine ⟨n, fun j => (m : ℝ) * r j, Ls, hn, fun j => mul_pos (by exact_mod_cast hm) (hr j),
      hLs, ?_⟩
    rw [← QDivisor.toRDivisor_toQDivisor, hD', map_zsmul, hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
  obtain ⟨hC', hamp⟩ := (MMP.Flips.relativelyAmple_basics sX sY hX hY f hf).2.2.2.2.1 D' hC hR
  refine ⟨m, hm, D', hC, hD', fun y => ?_⟩
  obtain ⟨V, hV, hyV, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show y ∈ (⊤ : Y.Opens) from trivial)
  exact ⟨V, hV, hyV, hamp V hV⟩


end Aux

end Helpers_thm_bqp_a_of_c
