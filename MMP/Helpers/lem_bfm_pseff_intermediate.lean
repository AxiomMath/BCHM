module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.ValuativeCentre
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics

/-!
Helpers of card `lem_bfm_pseff_intermediate`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bfm_pseff_intermediate` is a card.
-/

@[expose] public section

namespace Helpers_lem_bfm_pseff_intermediate

open CategoryTheory AlgebraicGeometry Filter



section Helpers

section RLinearlyEquivalent

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]





end RLinearlyEquivalent

/-- A morphism from a projective variety to a variety over `ℂ` is projective. -/
theorem isProjective_of_comp_eq_of_isVariety {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    (hX : IsProjectiveVariety ℂ sX) (hY : IsVariety ℂ sY)
    {f : X ⟶ Y} (hf : f ≫ sY = sX) : IsProjective f := by
  have : IsSeparated sY := hY.toIsSeparated
  let γ : X ⟶ Limits.pullback sX sY := Limits.pullback.lift (𝟙 X) f (by simp [hf])
  have : IsClosedImmersion γ :=
    MorphismProperty.of_postcomp (W := @IsClosedImmersion) (W' := @IsSeparated) γ
      (Limits.pullback.fst sX sY) inferInstance
      (by simp only [γ, Limits.pullback.lift_fst]; infer_instance)
  have hγ : γ ≫ Limits.pullback.snd sX sY = f := Limits.pullback.lift_snd _ _ _
  rw [← hγ]
  exact ((MMP.isProjectiveMorphism_of_isClosedImmersion γ).comp
    (hX.isProjective.baseChange sY)).isProjective


/-- The Cartier case: `𝒪_Z(H + cB)` is `(f ≫ g)`-ample for all large integers `c`
(Stacks, Tag 0C4K). -/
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


end Helpers

end Helpers_lem_bfm_pseff_intermediate
