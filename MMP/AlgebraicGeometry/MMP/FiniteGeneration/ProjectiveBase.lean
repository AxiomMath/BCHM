module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.FiniteType
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.RelativeSectionAlgebra
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.LogTerminalModelProjectiveBase
public import MMP.AlgebraicGeometry.MMP.MinimalModel.Existence.SemiampleProjectiveBase
public import MMP.AlgebraicGeometry.Positivity.Ample.SemiampleRational
public import MMP.AlgebraicGeometry.Positivity.Ample.QSemiampleOver
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveFiniteType
public import MMP.AlgebraicGeometry.Positivity.RoundDownAlgebraFiniteType
public import MMP.AlgebraicGeometry.Morphisms.Separated

/-!
# Finite generation over a projective base

Let `π : X ⟶ U` be a morphism of normal projective complex varieties and `(X, Δ)` a klt pair with
`K_X + Δ` `ℚ`-Cartier, such that either `Δ` is big over `U` and `K_X + Δ` is pseudo-effective
over `U`, or `K_X + Δ` is big over `U`. Then the section algebra `R(π, K_X + Δ)` is finitely
generated over `U`.

Indeed `K_X + Δ` has a log terminal model `φ : X ⤏ Y` over `U`, and `K_Y + Γ = φ_* (K_X + Δ)` is
semiample over `U`, hence some multiple `M = m(K_Y + Γ)` is a relatively free Cartier divisor.
Over an affine open `V ⊆ U` the `m`-th Veronese subalgebra of `R(π_Y, K_Y + Γ)(V)` is the section
ring of `M`, which is finitely generated, so `R(π_Y, K_Y + Γ)(V)` is finitely generated. Since `φ`
is `(K_X + Δ)`-negative, the section algebras of `K_X + Δ` and `K_Y + Γ` agree.

## Main results

* `BCHM.sectionAlgebraFiniteType_of_isBigOver`: under either bigness hypothesis, if `K_X + Δ`
  is `ℚ`-Cartier then `R(π, K_X + Δ)` is finitely generated over `U`.

## Implementation notes

The setting is that of `BCHM.exists_isLogTerminalModel_of_isBigOver`: varieties over `ℂ` in
`Scheme.{0}`, the scheme-theoretic properties of `X` as instances, `π` a morphism over `ℂ`,
`π ≫ s_U = s_X`, and an explicit canonical divisor `K` of `X` of dimension `n`, the klt condition
`Flips.IsKawamataLogTerminal sX n K Δ` containing that `(X, Δ)` is a log pair.

The source assumes that `X` is projective. This is not a hypothesis here: both bigness over `U`
and pseudo-effectivity over `U` contain the projectivity of `π`, and `U` is projective.

"`K_X + Δ` is `ℚ`-Cartier" means, as in `BCHM.FiniteGeneration`, that the `ℝ`-divisor `K + Δ` is
the image of a `ℚ`-Cartier `ℚ`-divisor `D`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem 1.2 (3)
-/

open CategoryTheory AlgebraicGeometry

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
    (G : Finset (Polynomial ((rationalFunctionsPresheaf Y).obj (Opposite.op (π ⁻¹ᵁ V)))))
    (hG : ∀ p ∈ G, p ∈ DivisorWithCoeffs.sectionAlgebra π D V)
    (hgen : ∀ p, p ∈ DivisorWithCoeffs.sectionAlgebra π D V →
      p ∈ Subring.closure (Set.range (fun a : Γ(Z, V) =>
        Polynomial.C (algebraMap Γ(Y, π ⁻¹ᵁ V)
          ((rationalFunctionsPresheaf Y).obj (Opposite.op (π ⁻¹ᵁ V))) (π.app V a))) ∪ ↑G)) :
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
          ((rationalFunctionsPresheaf Y).obj (Opposite.op (π ⁻¹ᵁ V))) (π.app V a))) ∪ ↑G) ≤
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

/-- **Finite generation over a projective base** (BCHM Theorem 1.2 (3)). Let `U` be a normal
projective complex variety, `π : X ⟶ U` a morphism over `ℂ`, `K` a canonical divisor of `X` of
dimension `n` and `(X, Δ)` a klt pair such that either `Δ` is big over `U` and `K + Δ` is
pseudo-effective over `U`, or `K + Δ` is big over `U`. If `K + Δ` is `ℚ`-Cartier, that is, the
image of a `ℚ`-Cartier `ℚ`-divisor `D`, then the section algebra `R(π, K + Δ)` is finitely
generated over `U`. -/
@[mmp "lem_bmn_proj_fg"]
public theorem sectionAlgebraFiniteType_of_isBigOver {n : ℕ}
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} [IsNormal U] (hU : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {K : Divisor X} {Δ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ)
    {D : QDivisor X} (hD : D.toRDivisor = Divisor.toRDivisor K + Δ) (hDQ : D.IsQCartier)
    (hbig : (Δ.IsBigOver π ∧ (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π) ∨
      (Divisor.toRDivisor K + Δ).IsBigOver π) :
    (Divisor.toRDivisor K + Δ).SectionAlgebraFiniteType π := by
  classical
  obtain ⟨Y, hYln, hYn, sY, πY, φ, hcomp, hltm⟩ :=
    exists_isLogTerminalModel_of_isBigOver hU hπ hklt hbig
  haveI := hYln
  haveI := hYn
  have hUv : Mori.IsVariety ℂ sU := hU.toIsVariety
  have hYv : Mori.IsVariety ℂ sY := hltm.isQuasiProjectiveVariety_target.toIsVariety
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI : LocallyOfFiniteType sU := hUv.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : U.IsSeparated := .of_hom sU
  have hnp := hltm.isNegative
  have hπY : IsGrothendieckProjective πY :=
    hnp.isBirationalContractionOver.isGrothendieckProjective_target
  have hYnv : IsNormalVariety ℂ sY := ⟨hYv, hYn⟩
  have hXnv : IsNormalVariety ℂ sX := hklt.1.isNormalVariety
  have hnonpos := isNonPositive_of_isNegative hnp
  set ΔQ : QDivisor X := D - Divisor.toQDivisor K with hΔQ
  have hΔR : QDivisor.toRDivisor ΔQ = Δ := by
    rw [hΔQ, map_sub, QDivisor.toRDivisor_toQDivisor, hD]
    abel
  set Γ : QDivisor Y := Mori.RationalMap.transformDivisor φ ΔQ with hΓ
  set KY : Divisor Y := Mori.RationalMap.transformDivisor φ K with hKY
  have hΓR : QDivisor.toRDivisor Γ = Mori.RationalMap.transformDivisor φ Δ := by
    rw [← hΔR]
    exact (transformDivisor_mapCoeffs_aux (Rat.castHom ℝ).toAddMonoidHom φ ΔQ).symm
  have hKR : Divisor.toRDivisor KY = Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K) :=
    (transformDivisor_mapCoeffs_aux (Int.castAddHom ℝ) φ K).symm
  have hMR : QDivisor.toRDivisor (Divisor.toQDivisor KY + Γ) =
      Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ) := by
    rw [map_add, QDivisor.toRDivisor_toQDivisor, hΓR, hKR]
    simp only [map_add]
  have hsemiR := hltm.isSemiampleOver hU hπ hcomp hklt (hbig.elim (fun h => Or.inl h.1) Or.inr)
  have hsemi : (Divisor.toQDivisor KY + Γ).IsQSemiampleOver πY := by
    apply QDivisor.isQSemiampleOver_of_isSemiampleOver hUv πY
    rw [hMR]
    exact hsemiR
  have hFG : (Mori.RationalMap.transformDivisor φ
      (Divisor.toRDivisor K + Δ)).SectionAlgebraFiniteType πY := by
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
  exact (hnonpos.sectionAlgebraFiniteType_iff hXnv hYnv).2 hFG

end MMP.BCHM
