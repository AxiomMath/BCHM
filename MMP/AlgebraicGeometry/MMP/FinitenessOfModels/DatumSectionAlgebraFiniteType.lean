module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.FiniteGenerationDatum
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.Nonvanishing
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.FiniteType
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.RelativeSectionAlgebra
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.DatumLogTerminalModels
public import MMP.AlgebraicGeometry.Positivity.PseudoEffectiveDominant
public import MMP.AlgebraicGeometry.Positivity.BigPushforwardContraction
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Singularities.KltNonPositiveContraction
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveFiniteType
public import MMP.AlgebraicGeometry.MMP.BasepointFree.KltRationalSemiample
public import MMP.AlgebraicGeometry.Positivity.RoundDownAlgebraFiniteType
public import MMP.AlgebraicGeometry.Morphisms.Separated

/-!
# Finite generation of the section algebra of an F-datum

Assume the existence of log terminal models (`ExistenceOfLogTerminalModels`) and non-vanishing
(`Nonvanishing`) in dimension `n`. Let `(π, A, B)` be an F-datum of dimension `n` with
`π : X ⟶ Z`, and `Δ = A + B`. If `K_X + Δ` is `ℚ`-Cartier, then the section algebra
`R(π, K_X + Δ)` is finitely generated over `Z`, as required by the finite generation statement
`FiniteGeneration`.

The proof passes to a log terminal model `μ : X ⤏ Y` of `K_X + Δ` over `Z`, on which
`K_Y + μ_* Δ` is `ℚ`-semiample over `Z` by the base point free theorem, so that its section
algebra is finitely generated; since `μ` is `(K_X + Δ)`-non-positive the two section algebras
agree.

## Main results

* `IsFiniteGenerationDatum.sectionAlgebraFiniteType`: under `ExistenceOfLogTerminalModels n` and
  `Nonvanishing n`, the section algebra of `K_X + A + B` over `Z` of an F-datum is finitely
  generated whenever `K_X + A + B` is `ℚ`-Cartier.

## Implementation notes

The varieties are over `ℂ` and live in `Scheme.{0}`, the setting of
`ExistenceOfLogTerminalModels` and `Nonvanishing`. As in `FiniteGeneration`, "`K_X + Δ` is
`ℚ`-Cartier" means that `K_X + Δ` is the image of a `ℚ`-Cartier `ℚ`-divisor `D`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 8.1
-/

open CategoryTheory AlgebraicGeometry Opposite

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

/-- The birational transform commutes with a change of coefficients. -/
private theorem transformDivisor_mapCoeffs_aux {X' Y' : Scheme.{0}} {R S : Type*}
    [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (φ : X'.RationalMap Y')
    (D : DivisorWithCoeffs R X') :
    Mori.RationalMap.transformDivisor φ (DivisorWithCoeffs.mapCoeffsAddMonoidHom f D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Finsupp.single Q r) =
          Finsupp.single Q (f r) := fun Z Q => by
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero (DivisorWithCoeffs.mapCoeffsAddMonoidHom f)).symm
    · exact (h1 Y' Q).symm

/-- A `D`-negative birational contraction is `D`-non-positive. -/
private theorem isNonPositive_of_isNegative {k : Type} [Field k] {X Y U : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} {D : RDivisor X} (h : RationalMap.IsNegative sX sY π πY φ D) :
    RationalMap.IsNonPositive sX sY π πY φ D := by
  obtain ⟨W, p, q, hres, hl, hn, pD, qD, h1, h2, h3, h4, -⟩ := h.exists_commonResolution
  exact ⟨h.isBirationalContractionOver, W, p, q, hres, hl, hn, pD, qD, h1, h2, h3, h4⟩

/-- Rounding down `m` times a `ℚ`-divisor, computed with rational or real coefficients. -/
private theorem roundDown_nsmul_toRDivisor {Y : Scheme.{0}} (M : QDivisor Y) (m : ℕ) :
    DivisorWithCoeffs.roundDown (m • QDivisor.toRDivisor M) =
      DivisorWithCoeffs.roundDown ((m : ℚ) • M) := by
  apply Finsupp.ext
  intro E
  change (DivisorWithCoeffs.roundDown (m • QDivisor.toRDivisor M)).coeff E =
    (DivisorWithCoeffs.roundDown ((m : ℚ) • M)).coeff E
  rw [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_roundDown]
  have : (m • QDivisor.toRDivisor M).coeff E = (((m : ℚ) • M).coeff E : ℝ) := by
    simp [QDivisor.coeff_toRDivisor, nsmul_eq_mul]
  rw [this]
  exact Rat.floor_cast _

/-- Finite generation of the section algebra from generators in the polynomial ring. -/
private theorem finiteType_sectionAlgebra_of_closure {Y Z : Scheme.{0}} [IsLocallyNoetherian Y]
    [IsNormal Y] (π : Y ⟶ Z) (D : RDivisor Y) (V : Z.Opens)
    (G : Finset (Polynomial ((rationalFunctionsPresheaf Y).obj (op (π ⁻¹ᵁ V)))))
    (hG : ∀ p ∈ G, p ∈ DivisorWithCoeffs.sectionAlgebra π D V)
    (hgen : ∀ p, p ∈ DivisorWithCoeffs.sectionAlgebra π D V →
      p ∈ Subring.closure (Set.range (fun a : Γ(Z, V) =>
        Polynomial.C (algebraMap Γ(Y, π ⁻¹ᵁ V)
          ((rationalFunctionsPresheaf Y).obj (op (π ⁻¹ᵁ V))) (π.app V a))) ∪ ↑G)) :
    RingHom.FiniteType ((algebraMap Γ(Y, π ⁻¹ᵁ V) (DivisorWithCoeffs.sectionAlgebra π D V)).comp
      (π.app V).hom) := by
  classical
  set S := DivisorWithCoeffs.sectionAlgebra π D V with hS
  letI : Algebra Γ(Z, V) S :=
    ((algebraMap Γ(Y, π ⁻¹ᵁ V) S).comp (π.app V).hom).toAlgebra
  let T : Finset S := G.attach.image (fun p => ⟨p.1, hG p.1 p.2⟩)
  refine ⟨⟨T, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  let B : Subalgebra Γ(Z, V) S := Algebra.adjoin Γ(Z, V) (T : Set S)
  have key : Subring.closure (Set.range (fun a : Γ(Z, V) =>
        Polynomial.C (algebraMap Γ(Y, π ⁻¹ᵁ V)
          ((rationalFunctionsPresheaf Y).obj (op (π ⁻¹ᵁ V))) (π.app V a))) ∪ ↑G) ≤
      B.toSubring.map (S.val : S →+* _) := by
    rw [Subring.closure_le]
    refine Set.union_subset ?_ ?_
    · rintro _ ⟨a, rfl⟩
      refine ⟨algebraMap Γ(Z, V) S a, B.algebraMap_mem a, ?_⟩
      change Polynomial.C _ = _
      rfl
    · intro p hp
      refine ⟨⟨p, hG p hp⟩, Algebra.subset_adjoin ?_, rfl⟩
      simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and]
      exact ⟨⟨p, hp⟩, rfl⟩
  obtain ⟨y, hy, hyx⟩ := key (hgen x.1 x.2)
  have : y = x := Subtype.ext hyx
  subst this
  exact hy

end Aux

/-- **Finite generation for an F-datum**. Assume `ExistenceOfLogTerminalModels n` and
`Nonvanishing n`, and let `(π, A, B)` be an F-datum of dimension `n` over `ℂ`. If `K + A + B` is
`ℚ`-Cartier, i.e. it is the image of a `ℚ`-Cartier `ℚ`-divisor `D`, then the section algebra
`R(π, K + A + B)` is finitely generated over `Z`. -/
@[mmp "lem_bfm_e_to_f_1p"]
public theorem IsFiniteGenerationDatum.sectionAlgebraFiniteType {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {π : X ⟶ Z} {n : ℕ}
    {K : Divisor X} {A : QDivisor X} {B : RDivisor X}
    (hF : IsFiniteGenerationDatum sX sZ π n K A B) (hC : ExistenceOfLogTerminalModels n)
    (hD : Nonvanishing n) (D : QDivisor X)
    (hDeq : D.toRDivisor = Divisor.toRDivisor K + (A.toRDivisor + B)) (hDQ : D.IsQCartier) :
    (Divisor.toRDivisor K + (A.toRDivisor + B)).SectionAlgebraFiniteType π := by
  classical
  obtain ⟨Y, hYln, hYn, sY, πY, φ, hcomp, hltm⟩ := hF.exists_isLogTerminalModel hC hD
  haveI := hYln
  haveI := hYn
  haveI hZn : IsNormal Z := hF.isNormalVariety_base.2
  have hZv : Mori.IsVariety ℂ sZ := hF.isNormalVariety_base.1
  have hYv : Mori.IsVariety ℂ sY := hltm.isQuasiProjectiveVariety_target.toIsVariety
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : IsSeparated sZ := hZv.toIsSeparated
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
  haveI : Z.IsSeparated := .of_hom sZ
  have hnp := hltm.isNegative
  have hπY : IsGrothendieckProjective πY :=
    hnp.isBirationalContractionOver.isGrothendieckProjective_target
  have hYproj : Mori.IsProjectiveVariety ℂ sY :=
    IsProjectiveVariety.of_isProjective hF.isProjectiveVariety_base hπY hcomp
  have hYnv : IsNormalVariety ℂ sY := ⟨hYv, hYn⟩
  have hnonpos := isNonPositive_of_isNegative hnp
  have hkltY := hnonpos.isKawamataLogTerminal_transformDivisor hF.isKawamataLogTerminal hYnv
  set ΔQ : QDivisor X := D - Divisor.toQDivisor K with hΔQ
  have hΔR : QDivisor.toRDivisor ΔQ = A.toRDivisor + B := by
    rw [hΔQ, map_sub, QDivisor.toRDivisor_toQDivisor, hDeq]
    abel
  set Γ : QDivisor Y := Mori.RationalMap.transformDivisor φ ΔQ with hΓ
  set KY : Divisor Y := Mori.RationalMap.transformDivisor φ K with hKY
  have hΓR : QDivisor.toRDivisor Γ = Mori.RationalMap.transformDivisor φ (A.toRDivisor + B) := by
    rw [← hΔR]
    exact (transformDivisor_mapCoeffs_aux (Rat.castHom ℝ).toAddMonoidHom φ ΔQ).symm
  have hKR : Divisor.toRDivisor KY = Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K) :=
    (transformDivisor_mapCoeffs_aux (Int.castAddHom ℝ) φ K).symm
  have hMR : QDivisor.toRDivisor (Divisor.toQDivisor KY + Γ) =
      Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + (A.toRDivisor + B)) := by
    rw [map_add, QDivisor.toRDivisor_toQDivisor, hΓR, hKR]
    simp only [map_add]
  have hMR' : Divisor.toRDivisor KY + QDivisor.toRDivisor Γ =
      Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + (A.toRDivisor + B)) := by
    rw [← hMR, map_add, QDivisor.toRDivisor_toQDivisor]
  haveI : IsDominant π := RDivisor.IsPseudoEffectiveOver.isDominant hF.isPseudoEffectiveOver
  have hbigX : (A.toRDivisor + B).IsBigOver π := by
    refine RDivisor.isBigOver_of_rLinearlyEquivalentOver_add (A := A.toRDivisor) (B := B) hZv π
      hF.isPseudoEffectiveOver.1 hF.isRelativelyAmple hF.nonneg_B ?_
    exact ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, by simp⟩
  have hbigY : (QDivisor.toRDivisor Γ).IsBigOver πY := by
    rw [hΓR]
    exact hnp.isBirationalContractionOver.isBigOver_transformDivisor hF.isNormalVariety hYnv
      hbigX
  have hnef : IsRelativelyNef ℂ sY πY (Divisor.toRDivisor KY + QDivisor.toRDivisor Γ) := by
    have h := hltm.isRelativelyNef
    rw [hMR']
    exact h
  have hsemi := IsKawamataLogTerminal.isQSemiampleOver hYproj hF.isProjectiveVariety_base hcomp
    (K := KY) (Δ := Γ) (by rw [hΓR]; exact hkltY) hbigY hnef
  have hFG : (Mori.RationalMap.transformDivisor φ
      (Divisor.toRDivisor K + (A.toRDivisor + B))).SectionAlgebraFiniteType πY := by
    rw [← hMR]
    obtain ⟨d, hd, L, hLM, hL, hfree⟩ := hsemi
    intro V hV
    obtain ⟨G, hG, hgen⟩ :=
      QDivisor.exists_finset_closure_roundDown_eq_of_isRelativelyFreeDivisor πY hπY
        (Divisor.toQDivisor KY + Γ) hd L hLM hL hfree V hV
    refine finiteType_sectionAlgebra_of_closure πY _ V G (fun p hp m => ?_) (fun p hp => ?_)
    · rw [roundDown_nsmul_toRDivisor]
      exact hG p hp m
    · refine hgen p fun m => ?_
      have := hp m
      rwa [roundDown_nsmul_toRDivisor] at this
  exact (hnonpos.sectionAlgebraFiniteType_iff hF.isNormalVariety hYnv).2 hFG

end MMP.BCHM
