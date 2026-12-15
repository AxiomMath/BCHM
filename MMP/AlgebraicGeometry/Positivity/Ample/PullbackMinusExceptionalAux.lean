module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Morphisms.ValuativeCentre
public import MMP.AlgebraicGeometry.Intersection.PairingSeparation
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics

/-!
Helpers of card `lem_bpr_pullback_ample_minus_exceptional`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bpr_pullback_ample_minus_exceptional` is a card.
-/

@[expose] public section

namespace Helpers_lem_bpr_pullback_ample_minus_exceptional

open CategoryTheory AlgebraicGeometry
open MMP.Mori Filter




section Helpers

variable {X Y : Scheme.{0}}

/-- On an integral scheme, the divisorial sheaf of a Cartier divisor is the sheaf of a Cartier
divisor in the sense of local equations. -/
theorem exists_sheaf_iso_divisorialSheaf [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {D : Divisor X} (hD : D.IsCartier) :
    ∃ C : X.CartierDivisor,
      Nonempty (D.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C) := by
  haveI := hD.isInvertibleModule_divisorialSheaf
  exact MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf D.divisorialSheaf

variable [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

/-- The comparison of sheaves is additive. -/
theorem nonempty_divisorialSheaf_add_iso {W₁ W₂ : Divisor X} (h₁ : W₁.IsCartier)
    (h₂ : W₂.IsCartier) {C₁ C₂ : X.CartierDivisor}
    (e₁ : W₁.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C₁)
    (e₂ : W₂.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C₂) :
    Nonempty ((W₁ + W₂).divisorialSheaf ≅ MMP.CartierDivisor.sheaf (C₁ + C₂)) :=
  ⟨(h₁.divisorialSheafTensorIso h₂).symm ≪≫ MonoidalCategory.tensorIso e₁ e₂ ≪≫
    MMP.CartierDivisorSheaf.sheafMulIso C₁ C₂⟩

/-- The comparison of sheaves is compatible with positive multiples. -/
theorem nonempty_divisorialSheaf_nsmul_iso {W : Divisor X} (hW : W.IsCartier)
    {C : X.CartierDivisor} (e : W.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C)
    (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((n • W).divisorialSheaf ≅ MMP.CartierDivisor.sheaf (n • C)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [one_nsmul, one_nsmul]
    exact ⟨e⟩
  | succ n hn ih =>
    obtain ⟨ie⟩ := ih
    rw [succ_nsmul, succ_nsmul]
    exact nonempty_divisorialSheaf_add_iso (hW.nsmul n) hW ie e



end Helpers

/-- The Cartier case: `𝒪_Z(H + cB)` is `(f ≫ g)`-ample for all large integers `c`. -/
theorem isRelativelyAmple_add_zsmul_of_cartier {Z Y S : Scheme.{0}} [IsNoetherian S]
    {f : Z ⟶ Y} {g : Y ⟶ S} (hf : IsProjective f) (hg : IsProjective g)
    {H : Z.CartierDivisor} (hH : MMP.Mori.IsRelativelyAmple f (MMP.CartierDivisor.sheaf H))
    {A : Y.CartierDivisor} (hA : MMP.Mori.IsRelativelyAmple g (MMP.CartierDivisor.sheaf A))
    {B : Z.CartierDivisor}
    (hB : Nonempty (MMP.CartierDivisor.sheaf B ≅
      (Scheme.Modules.pullback f).obj (MMP.CartierDivisor.sheaf A))) :
    ∀ᶠ c : ℤ in atTop,
      MMP.Mori.IsRelativelyAmple (f ≫ g) (MMP.CartierDivisor.sheaf (H + c • B)) := by
  have hfqc : QuasiCompact f := by haveI := hf.isProper; infer_instance
  have hgqc : QuasiCompact g := by haveI := hg.isProper; infer_instance
  have hL : Stacks.RelativeAmple.IsRelativelyAmple f (MMP.CartierDivisor.sheaf H) :=
    (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_iff_exists_affine_isAmple_cover f _
      hfqc).mpr hH
  have hM : Stacks.RelativeAmple.IsRelativelyAmple g (MMP.CartierDivisor.sheaf A) :=
    (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_iff_exists_affine_isAmple_cover g _
      hgqc).mpr hA
  obtain ⟨n, hn⟩ := Stacks.AmplePullbackDatum.exists_threshold_isRelativelyAmple_comp f g _ _ hL hM
  refine eventually_atTop.mpr ⟨n, fun c hc => ?_⟩
  lift c to ℕ using (Int.natCast_nonneg n).trans hc
  have hc' : n ≤ c := by exact_mod_cast hc
  obtain ⟨eB⟩ := hB
  obtain ⟨eC⟩ := MMP.Fourfold.nonempty_lineBundle_int_smul_iso B (c : ℤ)
  have e : Stacks.AmplePullbackPart1.tensorPullbackPowModule f (MMP.CartierDivisor.sheaf H)
      (MMP.CartierDivisor.sheaf A) c ≅ MMP.CartierDivisor.sheaf (H + (c : ℤ) • B) :=
    Stacks.RelativeVeryAmple.tensorModulesMapIso Z (Iso.refl _)
        (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso f _ c ≪≫
          Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso Z _ _ eB.symm c ≪≫ eC.symm) ≪≫
      MMP.CartierDivisorSheaf.sheafMulIso H ((c : ℤ) • B)
  exact MMP.Mori.IsRelativelyAmple.of_stacks _ _
    ((Stacks.RelativeVeryAmple.isRelativelyAmple_congr _ _ _ e).mp (hn c hc'))


end Helpers_lem_bpr_pullback_ample_minus_exceptional
