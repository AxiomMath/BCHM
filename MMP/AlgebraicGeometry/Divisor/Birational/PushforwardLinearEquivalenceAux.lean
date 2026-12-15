module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Birational.Transform
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Intersection.QCartierCurveProjection

/-!
Helpers of card `lem_bcv_model_pushforward_linear_equivalence`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_model_pushforward_linear_equivalence` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_model_pushforward_linear_equivalence

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori





/-- The push-forward along a proper birational morphism of a Cartier divisor `L` whose divisorial
sheaf is a pull-back `π^* 𝒩` is a Cartier divisor whose divisorial sheaf is again `π_Y^* 𝒩`. -/
theorem exists_cartier_eq_transformDivisor
    {k : Type u} [Field k] {W Y U : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]
    (hY : IsNormalVariety k sY) {q : W ⟶ Y} [IsProper q] (hW : IsNormalVariety k (q ≫ sY))
    (hq : IsBirationalMorphism q) {πY : Y ⟶ U} {L : Divisor W} (hL : L.IsCartier)
    (𝒩 : U.Modules) (h𝒩 : Stacks.Ample.IsInvertibleModule U 𝒩)
    (e : L.divisorialSheaf ≅ (Scheme.Modules.pullback (q ≫ πY)).obj 𝒩) :
    ∃ G : Divisor Y, G.IsCartier ∧
      Nonempty (G.divisorialSheaf ≅ (Scheme.Modules.pullback πY).obj 𝒩) ∧
      RationalMap.transformDivisor (X := W) q.toRationalMap L = G := by
  have : IsIntegral Y := hY.1.toIsIntegral
  have : IsIntegral W := hW.1.toIsIntegral
  have : IsDominant q := hq.isDominant
  haveI : Stacks.Ample.IsInvertibleModule Y ((Scheme.Modules.pullback πY).obj 𝒩) :=
    Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj πY 𝒩
  obtain ⟨M, hMc, ⟨eM⟩⟩ :=
    exists_isCartier_divisorialSheaf_iso ((Scheme.Modules.pullback πY).obj 𝒩)
  obtain ⟨M', hM'⟩ := hMc.exists_isPullback
    (MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant q M)
  have e1 : L.divisorialSheaf ≅ M'.divisorialSheaf :=
    e ≪≫ ((Scheme.Modules.pullbackComp q πY).app 𝒩).symm ≪≫
      (Scheme.Modules.pullback q).mapIso eM.symm ≪≫
      (hM'.divisorialSheafIso (hBc := hMc)).symm
  obtain ⟨χ, hχ⟩ := MMP.Flips.linearlyEquivalent_of_divisorialSheaf_iso e1
  obtain ⟨ψ, hψ, hψχ⟩ := MMP.Fourfold.exists_pullbackRationalFunction_eq hq χ
  have hG := hM'.add hMc (Divisor.isCartier_principalDivisor ψ)
    (MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant q _)
    (Divisor.isPullback_principalDivisor ψ hψ)
  rw [hψχ] at hG
  have hL' : L = M' + principalDivisor χ := by rw [← hχ]; abel
  rw [← hL'] at hG
  refine ⟨M + principalDivisor ψ, hMc.add (Divisor.isCartier_principalDivisor ψ), ?_,
    MMP.Positivity.transformDivisor_of_isPullback_divisor hY hW hq
      (hMc.add (Divisor.isCartier_principalDivisor ψ)) hG⟩
  exact ⟨Divisor.LinearlyEquivalent.divisorialSheafIso ⟨ψ, by simp⟩ ≪≫ eM⟩

end Helpers_lem_bcv_model_pushforward_linear_equivalence
