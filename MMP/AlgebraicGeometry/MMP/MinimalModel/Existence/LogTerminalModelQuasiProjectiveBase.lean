module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.LogTerminalModelProjectiveBase
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.TheoremsAToFAllDimensions
public import MMP.AlgebraicGeometry.MMP.Compactification.KltCompactificationExists
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.LogTerminalModelRestrictOpen
public import MMP.AlgebraicGeometry.Positivity.BigRestrictOpenBase
public import MMP.AlgebraicGeometry.Positivity.PseffRestrictOpenBase
public import MMP.AlgebraicGeometry.Positivity.Big.FiniteBaseModification
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleOfComp
public import MMP.AlgebraicGeometry.Positivity.BigSectionsComparison
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.MMP.Compactification.KltCompactificationExistsAux
import all MMP.AlgebraicGeometry.MMP.FiniteGeneration.LogTerminalModelAffineBase
import all MMP.AlgebraicGeometry.MMP.Contraction.SemiampleContraction

/-!
# Log terminal models over a normal quasi-projective base

Let `U` be a normal quasi-projective complex variety, `π : X ⟶ U` a projective morphism from a
variety `X` of dimension `n`, `K` a canonical divisor of `X` and `(X, Δ)` a klt pair such that
either `Δ` is big over `U` and `K + Δ` is pseudo-effective over `U`, or `K + Δ` is big over `U`.
Then `K + Δ` has a log terminal model over `U`.

## Main results

* `BCHM.exists_isLogTerminalModel_of_isBigOver_of_isQuasiProjectiveVariety`: for a klt pair
  `(X, Δ)` projective over a normal quasi-projective variety `U`, if `Δ` is big and `K + Δ` is
  pseudo-effective over `U`, or `K + Δ` is big over `U`, then `K + Δ` has a log terminal model
  over `U`.

## Implementation notes

Varieties are schemes over `ℂ` in `Scheme.{0}` with structure morphisms `sX` and `sU`, the
scheme-theoretic properties of `X` are instances, and `π` is a morphism over `ℂ`, `π ≫ sU = sX`.
The canonical divisor `K` of `X` is explicit, and the klt condition
`Flips.IsKawamataLogTerminal sX n K Δ` contains that `(X, Δ)` is a log pair, that `X` is a normal
variety and that `dim X = n`.

The projectivity of `π` is not a separate hypothesis: both bigness over `U`
(`Mori.RDivisor.IsBigOver`) and pseudo-effectivity over `U` (`Mori.RDivisor.IsPseudoEffectiveOver`)
contain `IsGrothendieckProjective π`.

The log terminal model is a normal scheme `Y` with a morphism `πY : Y ⟶ U` over `ℂ` and a rational
map `φ : X ⤏ Y` with `BCHM.RationalMap.IsLogTerminalModel`, which contains that `Y` is a
`ℚ`-factorial quasi-projective variety and that `πY` is projective.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem 1.2 (1)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section IsoHelpers

variable {X X' : Scheme.{0}}

/-- The pull-back of an `ℝ`-Cartier combination along an isomorphism has the transported
coefficients. -/
private theorem isRCartierPullback_of_coeff_iso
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

/-- Bigness transports along an isomorphism of the source over a common base. -/
private theorem isBigOver_of_isIso_of_coeff {B : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sX' : X' ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) (hX' : IsNormalVariety ℂ sX')
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    (e : X ⟶ X') [IsIso e] {π : X ⟶ B} {π' : X' ⟶ B} (hπe : e ≫ π' = π)
    (hπ' : IsGrothendieckProjective π') {D : RDivisor X} {D' : RDivisor X'}
    (hDD' : ∀ P, D'.coeff (OpenWeilRestriction.primeDivisorMap e P) = D.coeff P)
    (hD : D.IsBigOver π) : D'.IsBigOver π' := by
  classical
  haveI : IsDominant e := inferInstance
  have hover : MMP.Flips.RationalMap.IsOver π π' e.toRationalMap := by
    rw [MMP.Flips.RationalMap.IsOver, ← hπe, Scheme.Hom.toRationalMap,
      ← Scheme.RationalMap.compHom_toRationalMap]
    rfl
  refine RDivisor.IsBigOver.of_isBirational_of_mem_divisorialSubmodule hX hX' hπ'
    (isBirationalMorphism_of_isIso e) hover (functionFieldMap e) ?_ hD ?_
  · exact (functionFieldMap_fromSpecStalk e).trans
      (Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom' e).symm
  · intro m hm V g hg
    rw [Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff'] at hg ⊢
    intro E' hE'
    obtain ⟨E, rfl⟩ := exists_primeDivisorMap_eq_of_isIso e E'
    have hgp : (OpenWeilRestriction.primeDivisorMap e E).genericPoint = e E.genericPoint :=
      OpenWeilRestriction.genericPoint_primeDivisorMap e E
    have hE'mem := (MMP.Mori.PrimeDivisor.genericPoint_mem_iff
      (OpenWeilRestriction.primeDivisorMap e E) (π' ⁻¹ᵁ V)).mpr hE'
    have hEmem : E.genericPoint ∈ π ⁻¹ᵁ V := by
      show π E.genericPoint ∈ V
      rw [← hπe]
      show π' (e E.genericPoint) ∈ V
      rw [← hgp]
      exact hE'mem
    have hEne := (MMP.Mori.PrimeDivisor.genericPoint_mem_iff E (π ⁻¹ᵁ V)).mp hEmem
    rcases hg E hEne with h0 | hle
    · left
      exact (map_eq_zero_iff _ (functionFieldMap e).injective).mp h0
    · right
      have hord := MMP.Positivity.ord_functionFieldMap_of_isIso e E
        (OpenWeilRestriction.primeDivisorMap e E) hgp.symm g
      have hcoef : (DivisorWithCoeffs.roundDown ((m : ℝ) • D')).coeff
          (OpenWeilRestriction.primeDivisorMap e E) =
          (DivisorWithCoeffs.roundDown ((m : ℝ) • D)).coeff E := by
        simp only [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_smul, hDD']
      rw [hcoef, ← hord]
      exact hle

/-- Bigness transports along isomorphisms of the source and of the base. -/
private theorem isBigOver_of_isIso_of_coeff_base {U V' : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sX' : X' ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) (hX' : IsNormalVariety ℂ sX')
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [IrreducibleSpace U]
    [CompactSpace V'] [QuasiSeparatedSpace V']
    (e : X ⟶ X') [IsIso e] (eT : U ⟶ V') [IsIso eT] {π : X ⟶ U} {ρ : X' ⟶ V'}
    (hcomm : e ≫ ρ = π ≫ eT) (hρ : IsGrothendieckProjective ρ) {D : RDivisor X}
    {D' : RDivisor X'}
    (hDD' : ∀ P, D'.coeff (OpenWeilRestriction.primeDivisorMap e P) = D.coeff P)
    (hD : D.IsBigOver π) : D'.IsBigOver ρ := by
  have h1 : D.IsBigOver (π ≫ eT) :=
    (RDivisor.isBigOver_comp_iff (isBirationalMorphism_of_isIso eT)
      (MMP.isProjective_comp hD.1 (isProjective_of_isIso' eT)) D).2 hD
  exact isBigOver_of_isIso_of_coeff hX hX' e hcomm hρ hDD' h1

/-- Pseudo-effectivity transports along isomorphisms of the source and of the base. -/
private theorem isPseudoEffectiveOver_of_isIso_of_coeff {U V' : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sX' : X' ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) (hX' : IsNormalVariety ℂ sX')
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    [IrreducibleSpace U] [IsNoetherian V'] [CompactSpace V'] [QuasiSeparatedSpace V']
    (e : X ⟶ X') [IsIso e] (eT : U ⟶ V') [IsIso eT] {π : X ⟶ U} {ρ : X' ⟶ V'}
    (hcomm : e ≫ ρ = π ≫ eT) (hρ : IsGrothendieckProjective ρ) {D : RDivisor X}
    {D' : RDivisor X'}
    (hDD' : ∀ P, D'.coeff (OpenWeilRestriction.primeDivisorMap e P) = D.coeff P)
    (hD : D.IsPseudoEffectiveOver π) : D'.IsPseudoEffectiveOver ρ := by
  haveI : IsProper ρ := hρ.isProper
  refine ⟨hρ, fun A' hA' ε hε => ?_⟩
  obtain ⟨m, r, L, hm, hr, hL, hA'eq⟩ := id hA'
  have hA'c : IsCartierCombination A' :=
    ⟨m, r, L, fun j => (hL j).1, by simpa only [toRDivisor_eq_mapCoeffs] using hA'eq⟩
  obtain ⟨A, hA, -⟩ := existsUnique_isRCartierPullback e hA'c
  have hAA' : ∀ P, A'.coeff (OpenWeilRestriction.primeDivisorMap e P) = A.coeff P := fun P =>
    (MMP.Fourfold.coeff_eq_of_isRCartierPullback (f := e) P
      (OpenWeilRestriction.primeDivisorMap e P)
      (OpenWeilRestriction.genericPoint_primeDivisorMap e P).symm hA).symm
  have hAamp : MMP.Flips.IsRelativelyAmple (e ≫ ρ) A :=
    RDivisor.isRelativelyAmple_of_isRCartierPullback_of_isFinite e ρ hA' hA
  rw [hcomm] at hAamp
  have hAπ : MMP.Flips.IsRelativelyAmple π A := by
    obtain ⟨m, r, L, hm, hr, hL, hAeq⟩ := hAamp
    exact ⟨m, r, L, hm, hr, fun j => MMP.Flips.IsRelativelyAmpleCartier.of_comp π eT (hL j),
      hAeq⟩
  have hbig := hD.2 A hAπ ε hε
  refine isBigOver_of_isIso_of_coeff_base hX hX' e eT hcomm hρ (D := D + ε • A)
    (D' := D' + ε • A') (fun P => ?_) hbig
  simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, hDD', hAA']

end IsoHelpers

/-- **Log terminal models over a normal quasi-projective base** (BCHM Theorem 1.2 (1)). Let `U`
be a normal quasi-projective complex variety, `π : X ⟶ U` a morphism over `ℂ`, `K` a canonical
divisor of `X` of dimension `n` and `(X, Δ)` a klt pair such that either `Δ` is big over `U` and
`K + Δ` is pseudo-effective over `U`, or `K + Δ` is big over `U` (in either case `π` is
projective). Then `K + Δ` has a log terminal model `φ : X ⤏ Y` over `U`. -/
@[mmp "lem_bmn_qp_ltm"]
public theorem exists_isLogTerminalModel_of_isBigOver_of_isQuasiProjectiveVariety {n : ℕ}
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} [IsNormal U]
    (hU : Mori.IsQuasiProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {K : Divisor X} {Δ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ)
    (hbig : (Δ.IsBigOver π ∧ (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π) ∨
      (Divisor.toRDivisor K + Δ).IsBigOver π) :
    ∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (sY : Y ⟶ Spec (.of ℂ))
      (πY : Y ⟶ U) (φ : X.RationalMap Y),
      πY ≫ sU = sY ∧ RationalMap.IsLogTerminalModel sX sY π πY n K Δ φ := by
  classical
  have hT := theoremsAToF n
  have hπproj : IsGrothendieckProjective π := by
    rcases hbig with ⟨h, _⟩ | h
    · exact h.1
    · exact h.1
  have hUv : IsNormalVariety ℂ sU := ⟨hU.toIsVariety, inferInstance⟩
  have hXv : IsNormalVariety ℂ sX := hklt.1.isNormalVariety
  obtain ⟨Ubar, sUbar, ι, hιo, hUbN, hUbP, hιs, Xbar, hXbI, hXbLN, hXbN, hXbC, sXbar, hXbLF,
    πbar, j, hjo, hXbNv, hXbP, hπbarp, hπbars, hjπ, hjrange, Kbar0, hkltbar0⟩ :=
    ExistenceOfLogTerminalModels.exists_kltCompactification hT.existenceOfLogTerminalModels sU hU
      sX π hπproj hπ K Δ hklt
  haveI := hιo
  haveI := hjo
  haveI := hXbI
  haveI := hXbLN
  haveI := hXbN
  haveI := hXbC
  haveI := hXbLF
  haveI : IsNormal Ubar := hUbN.2
  haveI : IsIntegral Ubar := hUbN.1.toIsIntegral
  haveI : IsIntegral U := hUv.1.toIsIntegral
  haveI : Nonempty X := ⟨genericPoint X⟩
  have hjs : j ≫ sXbar = sX := by
    rw [← hπbars, ← Category.assoc, hjπ, Category.assoc, hιs, hπ]
  have hK' : K.IsCanonicalDivisor (j ≫ sXbar) n := by rw [hjs]; exact hklt.2.1
  obtain ⟨Kbar, hKbar, hKbc⟩ := exists_isCanonicalDivisor_coeff_primeDivisorMap' hXbNv j hK'
  have hkltbar : IsKawamataLogTerminal sXbar n Kbar (DivisorWithCoeffs.closure j Δ) :=
    Helpers_thm_bqp_klt_compactification.isKawamataLogTerminal_of_isCanonicalDivisor hXbNv
      hkltbar0.2.1 hKbar hkltbar0
  set Δbar : RDivisor Xbar := DivisorWithCoeffs.closure j Δ with hΔbar
  haveI : IsNoetherian Xbar := {}
  haveI : Ubar.IsSeparated := ⟨isSeparated_terminal_of'' hUbN⟩
  haveI : U.IsSeparated := ⟨isSeparated_terminal_of'' hUv⟩
  haveI : Xbar.IsSeparated := ⟨isSeparated_terminal_of'' hXbNv⟩
  set V : Ubar.Opens := ι.opensRange with hV
  have hmem : j (genericPoint X) ∈ πbar ⁻¹ᵁ V := by
    have : j (genericPoint X) ∈ j.opensRange := ⟨_, rfl⟩
    rwa [hjrange] at this
  haveI : Nonempty (πbar ⁻¹ᵁ V) := ⟨⟨_, hmem⟩⟩
  haveI : CompactSpace (πbar ⁻¹ᵁ V) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  obtain ⟨eS, heSiso, heS⟩ := exists_iso_lift_of_opensRange_eq (πbar ⁻¹ᵁ V) j hjrange
  obtain ⟨eT, heTiso, heT⟩ := exists_iso_lift_of_opensRange_eq V ι rfl
  haveI := heSiso
  haveI := heTiso
  have hcommT : eS ≫ (πbar ∣_ V) = π ≫ eT := by
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, heT, morphismRestrict_ι,
      ← Category.assoc, heS, hjπ]
  have hX1n : IsNormalVariety ℂ ((πbar ⁻¹ᵁ V).ι ≫ sXbar) := hXbNv.restrictOpen (πbar ⁻¹ᵁ V)
  haveI : IsIntegral (πbar ⁻¹ᵁ V).toScheme := hX1n.1.toIsIntegral
  haveI : LocallyOfFiniteType sUbar := hUbN.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Ubar := LocallyOfFiniteType.isLocallyNoetherian sUbar
  haveI : QuasiCompact sUbar := hUbN.1.toQuasiCompact
  haveI : CompactSpace Ubar := QuasiCompact.compactSpace_of_compactSpace sUbar
  haveI : IsNoetherian Ubar := {}
  haveI : CompactSpace V :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : IsNoetherian V.toScheme := {}
  haveI : QuasiSeparatedSpace V.toScheme := inferInstance
  have hρ : IsGrothendieckProjective (πbar ∣_ V) :=
    IsProjective.of_isPullback (isPullback_morphismRestrict πbar V) hπbarp
  have hKc' : ∀ P, (Kbar.restrictOpen (πbar ⁻¹ᵁ V)).coeff
      (OpenWeilRestriction.primeDivisorMap eS P) = K.coeff P := fun P => by
    rw [DivisorWithCoeffs.coeff_restrictOpen, primeDivisorMap_comp_eq eS _ j heS]
    exact hKbc P
  have hΘc' : ∀ P, (Δbar.restrictOpen (πbar ⁻¹ᵁ V)).coeff
      (OpenWeilRestriction.primeDivisorMap eS P) = Δ.coeff P := fun P => by
    rw [DivisorWithCoeffs.coeff_restrictOpen, primeDivisorMap_comp_eq eS _ j heS]
    exact coeff_closure_of_genericPoint_eq'' j Δ
      (OpenWeilRestriction.genericPoint_primeDivisorMap j P).symm
  have hDD : ∀ P, ((Divisor.toRDivisor Kbar + Δbar).restrictOpen (πbar ⁻¹ᵁ V)).coeff
      (OpenWeilRestriction.primeDivisorMap eS P) = (Divisor.toRDivisor K + Δ).coeff P :=
    fun P => by
    have h1 := hKc' P
    have h2 := hΘc' P
    rw [DivisorWithCoeffs.coeff_restrictOpen] at h1 h2 ⊢
    rw [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      Divisor.coeff_toRDivisor, h1, h2]
  have hbarbig : (Δbar.IsBigOver πbar ∧
      (Divisor.toRDivisor Kbar + Δbar).IsPseudoEffectiveOver πbar) ∨
      (Divisor.toRDivisor Kbar + Δbar).IsBigOver πbar := by
    rcases hbig with ⟨hΔb, hps⟩ | hb
    · left
      refine ⟨?_, ?_⟩
      · refine (RDivisor.isBigOver_restrictOpen_iff (sU := sUbar) hπbarp V Δbar).1 ?_
        exact isBigOver_of_isIso_of_coeff_base hXv hX1n eS eT hcommT hρ hΘc' hΔb
      · refine RDivisor.IsPseudoEffectiveOver.of_restrictOpen hUbN.1 hπbarp V ?_
        exact isPseudoEffectiveOver_of_isIso_of_coeff hXv hX1n eS eT hcommT hρ hDD hps
    · right
      refine (RDivisor.isBigOver_restrictOpen_iff (sU := sUbar) hπbarp V _).1 ?_
      exact isBigOver_of_isIso_of_coeff_base hXv hX1n eS eT hcommT hρ hDD hb
  obtain ⟨Yb, hYbn, hYbN, sYb, ψb, μb, hψs, hltm⟩ :=
    exists_isLogTerminalModel_of_isBigOver hUbP hπbars hkltbar hbarbig
  haveI := hYbn
  haveI := hYbN
  haveI hYv := hltm.isQuasiProjectiveVariety_target.toIsVariety
  have hYn : IsNormalVariety ℂ sYb := ⟨hYv, inferInstance⟩
  haveI : IsIntegral Yb := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sYb := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact sYb := hYv.toQuasiCompact
  haveI : CompactSpace Yb := QuasiCompact.compactSpace_of_compactSpace sYb
  haveI : Yb.IsSeparated := ⟨isSeparated_terminal_of'' hYn⟩
  haveI : IsNoetherian Yb := {}
  obtain ⟨φ'', ⟨gbar, hgbar, h, hh, hle, hcomm⟩, hLTM⟩ :=
    RationalMap.IsLogTerminalModel.exists_isLogTerminalModel_restrict hltm V
  subst hh
  haveI : CompactSpace (πbar ⁻¹ᵁ V) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : CompactSpace (ψb ⁻¹ᵁ V) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : Nonempty (ψb ⁻¹ᵁ V) := by
    haveI : Nonempty h.domain := h.dense_domain.nonempty.to_subtype
    exact ⟨⟨_, (h.hom (Classical.arbitrary _)).2⟩⟩
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : QuasiSeparatedSpace U := quasiSeparatedSpace_of_quasiSeparated sU
  have hL1 := isLogTerminalModel_comp_iso (inv eT) hLTM
  have hes : eS ≫ ((πbar ⁻¹ᵁ V).ι ≫ sXbar) = sX := by rw [← Category.assoc, heS, hjs]
  have hL2 := isLogTerminalModel_of_isIso_source eS hes hKc' hΘc' hklt hL1
  have hfeq : π = eS ≫ (πbar ∣_ V ≫ inv eT) := by
    rw [← Category.assoc, hcommT, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [← hfeq] at hL2
  have hfYι : (ψb ∣_ V ≫ inv eT) ≫ ι = (ψb ⁻¹ᵁ V).ι ≫ ψb := by
    have : inv eT ≫ ι = V.ι := by rw [← heT, IsIso.inv_hom_id_assoc]
    rw [Category.assoc, this, morphismRestrict_ι]
  have hfYs : (ψb ∣_ V ≫ inv eT) ≫ sU = (ψb ⁻¹ᵁ V).ι ≫ sYb := by
    rw [← hιs, ← Category.assoc, hfYι, Category.assoc, hψs]
  exact ⟨(ψb ⁻¹ᵁ V).toScheme, inferInstance, inferInstance, (ψb ⁻¹ᵁ V).ι ≫ sYb,
    ψb ∣_ V ≫ inv eT, eS.toRationalMap.comp h.toRationalMap, hfYs, hL2⟩

end MMP.BCHM
