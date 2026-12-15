module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.Nonvanishing
public import MMP.AlgebraicGeometry.MMP.Induction.FinitenessOfModels
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.ContainsGeneralAmple
public import MMP.Topology.VeryGeneral
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalPolytopeTranslate
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.PolytopeWeakModelsProjectiveBase
public import MMP.AlgebraicGeometry.Positivity.Ample.CartierIntermediateBase
public import MMP.AlgebraicGeometry.Positivity.Ample.VeryAmpleIsAmple
public import MMP.AlgebraicGeometry.Divisor.VeryAmpleSections

/-!
# Existence of log terminal models and non-vanishing imply finiteness of models

If existence of log terminal models (`BCHM.ExistenceOfLogTerminalModels`) and non-vanishing
(`BCHM.Nonvanishing`) hold in dimension `n`, then finiteness of models (`BCHM.FinitenessOfModels`)
holds in dimension `n`.

Given `π : X ⟶ U`, a rational affine subspace `V` and a klt pair `(X, Δ₀)`, one passes to a
general ample `ℚ`-divisor `A` and covers the rational polytope of boundaries `A + B`, `B ∈ V`,
`B ≥ 0`, with `(X, A + B)` log canonical, by finitely many polytopes on each of which a single
log terminal model computes every weak log canonical model; the weak log canonical models of
`K_X + A + B` are then among finitely many birational maps `ψ_j : X ⤏ Z_j` over `U`, up to
isomorphism of the target.

## Main results

* `BCHM.ExistenceOfLogTerminalModels.finitenessOfModels`: if `BCHM.ExistenceOfLogTerminalModels n`
  and `BCHM.Nonvanishing n` hold, then so does `BCHM.FinitenessOfModels n`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.ExistenceOfLogTerminalModels

open MMP.Mori MMP.Flips

/-- A Cartier divisor linearly equivalent to an `f`-ample Cartier divisor is `f`-ample. -/
private theorem isRelativelyAmpleCartier_of_linearlyEquivalent {X Z : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] (f : X ⟶ Z) {H D : Divisor X}
    (hH : IsRelativelyAmpleCartier f H) (hD : D.IsCartier)
    (e : Divisor.LinearlyEquivalent D H) : IsRelativelyAmpleCartier f D := by
  obtain ⟨hHc, hamp⟩ := hH
  haveI := hHc.isInvertibleModule_divisorialSheaf
  haveI := hD.isInvertibleModule_divisorialSheaf
  refine ⟨hD, fun U hU => ?_⟩
  exact (Stacks.RelativeVeryAmple.isAmple_congr _ _
    ((RingedSpaceModuleAdjunction.modulePullback (f ⁻¹ᵁ U).ι.toLRSHom.toShHom).mapIso
      e.divisorialSheafIso)).mpr (hamp U hU)

/-- If existence of log terminal models (`ExistenceOfLogTerminalModels`) and non-vanishing
(`Nonvanishing`) hold in dimension `n`, then finiteness of models (`FinitenessOfModels`) holds in
dimension `n`. -/
@[mmp "lem_bfm_d_to_e"]
public theorem finitenessOfModels {n : ℕ} (hC : ExistenceOfLogTerminalModels n)
    (hD : Nonvanishing n) : FinitenessOfModels n := by
  classical
  intro U sU hUn hU X sX _ _ _ _ _ hdim π hπproj hπ V hV K Δ₀ hklt
  have hX : Mori.IsProjectiveVariety ℂ sX :=
    Mori.IsProjectiveVariety.of_isProjective hU hπproj hπ
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have key : ∀ A : QDivisor X, A.IsEffective → A.IsQCartier →
      IsRelativelyAmple π A.toRDivisor →
      A ∈ {A : QDivisor X | 0 ≤ A ∧
        ∃ (l : ℕ) (Z : Fin l → Scheme.{0}) (πZ : ∀ j, Z j ⟶ U) (ψ : ∀ j, X.RationalMap (Z j)),
          (∀ j, Mori.RationalMap.IsBirational (ψ j) ∧ Flips.RationalMap.IsOver π (πZ j) (ψ j)) ∧
          ∀ B ∈ V, 0 ≤ B →
          ∀ (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) [IsLocallyNoetherian Y] [IsNormal Y]
            (πY : Y ⟶ U) (φ : X.RationalMap Y), πY ≫ sU = sY →
            RationalMap.IsWeakLogCanonicalModel sX sY π πY n K (QDivisor.toRDivisor A + B) φ →
            ∃ (j : Fin l) (ξ : Z j ≅ Y), φ = (ψ j).compHom ξ.hom} := by
    intro A hA hAQ hAamp
    obtain ⟨l, Z, i1, i2, sZ, πZ, ψ, hprops, hcover⟩ :=
      exists_eq_compHom_of_isKawamataLogTerminal hC hD hUn hU hX hπ hklt hA hAamp hAQ hV
        (Mori.RDivisor.IsRationalAffineSubspace.isRationalPolytope_logCanonicalBoundaries hXq hV
          n K A)
        (subset_refl _)
    refine ⟨DivisorWithCoeffs.isEffective_iff_nonneg.1 hA, l, Z, πZ, ψ,
      fun j => ⟨(hprops j).2.2.2.1, (hprops j).2.2.2.2⟩, ?_⟩
    intro B hB hB0 Y sY _ _ πY φ hπY hφ
    have hlc := hφ.isLogCanonical
    refine hcover _ ⟨Set.mem_vadd_set.2 ⟨B, ⟨hB, DivisorWithCoeffs.isEffective_iff_nonneg.2 hB0⟩,
      rfl⟩, ⟨hlc.1.isNormalVariety, fun E => (hlc.1.isBoundary E).1, n, K, hlc.2.1, hlc.2.2.1⟩,
      hlc⟩ Y sY πY φ hπY hφ
  intro m hm H hH hva hfin
  letI : X.Over (Spec (.of ℂ)) := ⟨sX⟩
  letI : Module ℂ (H.divisorialSubmodule ⊤) := Module.compHom _ (scalarsToGlobalSections ℂ sX)
  have hHamp : IsRelativelyAmpleCartier π H := by
    have := isRelativelyAmpleCartier_of_isVeryAmple sX hH hva
    rw [← hπ] at this
    exact isRelativelyAmpleCartier_of_isRelativelyAmpleCartier_comp π sU this
  haveI := hH.isInvertibleModule_divisorialSheaf
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨N, s, hs⟩ := hva.exists_sections_cover
  obtain ⟨i₀, hi₀⟩ := hs x₀
  have hs0 : (s i₀ : H.divisorialSubmodule ⊤) ≠ 0 := by
    intro h0
    rw [show s i₀ = 0 from h0, Stacks.Ample.nonvanishingLocus_zero] at hi₀
    exact hi₀
  have hevne : ∀ w : H.divisorialSubmodule ⊤, w ≠ 0 →
      Module.Dual.eval ℂ (H.divisorialSubmodule ⊤) w ≠ 0 := fun w hw h0 =>
    hw ((Module.evalEquiv ℂ (H.divisorialSubmodule ⊤)).injective (by simpa using h0))
  let pt := ProjectiveSpaceOfModule.linearFunctionalPoint ℂ (Module.Dual ℂ (H.divisorialSubmodule ⊤))
    (Module.Dual.eval ℂ (H.divisorialSubmodule ⊤) (s i₀)) (hevne _ hs0)
  refine ⟨fun _ => ∅, fun _ => ⟨isClosed_empty, fun h => ?_⟩, fun p _ => ?_⟩
  · have h' : (∅ : Set (projectiveSpaceOfModule ℂ (Module.Dual ℂ (H.divisorialSubmodule ⊤)))) =
        Set.univ := h
    have := Set.mem_univ pt
    rw [← h'] at this
    exact this
  intro hpc σ hσ hline
  have hZc : (H.zeroDivisor σ hσ).IsCartier := by
    rw [Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add hH
  have hZe : 0 ≤ H.zeroDivisor σ hσ := Divisor.zeroDivisor_nonneg H σ hσ
  have hle : Divisor.LinearlyEquivalent (H.zeroDivisor σ hσ) H :=
    ⟨_, by rw [Divisor.zeroDivisor_eq]; exact add_sub_cancel_right _ _⟩
  have hZamp : IsRelativelyAmpleCartier π (H.zeroDivisor σ hσ) :=
    isRelativelyAmpleCartier_of_linearlyEquivalent π hHamp hZc hle
  have hmul : ((m : ℤ) • ((m : ℚ)⁻¹ • Divisor.toQDivisor (H.zeroDivisor σ hσ))) =
      Divisor.toQDivisor (H.zeroDivisor σ hσ) := by
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast,
      mul_inv_cancel₀ (by exact_mod_cast (by omega : m ≠ 0)), one_smul]
  refine key _ ?_ ?_ ?_
  · intro E
    change 0 ≤ (m : ℚ)⁻¹ * ((H.zeroDivisor σ hσ E : ℤ) : ℚ)
    exact mul_nonneg (by positivity) (Int.cast_nonneg (hZe E))
  · exact ⟨m, by omega, by
      rw [hmul]; exact QDivisor.isCartierDivisor_toQDivisor.mpr hZc⟩
  · refine ⟨1, fun _ => (m : ℝ)⁻¹, fun _ => H.zeroDivisor σ hσ, le_rfl,
      fun _ => by positivity, fun _ => hZamp, ?_⟩
    ext E
    simp [QDivisor.coeff_toRDivisor, Divisor.coeff_toRDivisor]

end MMP.BCHM.ExistenceOfLogTerminalModels
