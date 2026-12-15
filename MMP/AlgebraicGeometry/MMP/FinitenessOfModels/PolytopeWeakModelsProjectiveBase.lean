module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalPolytope
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.Nonvanishing
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.PolytopeWeakModelsKlt
public import MMP.Analysis.Convex.Polyhedron.AffineImage
public import MMP.AlgebraicGeometry.Singularities.Dlt.RationalAffineChange
public import MMP.AlgebraicGeometry.Singularities.Dlt.KltDlt
public import MMP.AlgebraicGeometry.Singularities.Dlt.ZeroRoundDownKlt
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakModelLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.Ample.IntermediateBase
public import MMP.AlgebraicGeometry.Morphisms.Birational.FiniteBirationalLift
public import MMP.AlgebraicGeometry.Normalization.NormalizationOfVariety
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice
public import MMP.AlgebraicGeometry.Morphisms.Birational.BiregularLocusCancel
public import MMP.AlgebraicGeometry.Morphisms.Birational.PartialIsoOfOpens
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompHomIso

/-!
# Finiteness of weak log canonical models on a polytope over a projective base

Assume `BCHM.ExistenceOfLogTerminalModels n` and `BCHM.Nonvanishing n`. Let `π : X ⟶ U` be a
morphism of normal projective complex varieties with `dim X = n` such that `(X, Δ₀)` is klt for
some `Δ₀`, `A` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, `V` a rational affine subspace of
the `ℝ`-divisors on `X` and `𝒞 ⊆ 𝓛_A(V)` a rational polytope. Then there are finitely many
birational maps `ψ_j : X ⤏ Z_j` over `U`, onto normal varieties projective over `U`, such that
every weak log canonical model `ψ : X ⤏ Z` of `K_X + Δ` over `U`, for any `Δ ∈ 𝒞`, is `ξ ∘ ψ_j` for
some `j` and some isomorphism `ξ : Z_j ≅ Z`. The morphism `π` need not be surjective.

## Main results

* `BCHM.ExistenceOfLogTerminalModels.exists_eq_compHom_of_isKawamataLogTerminal`: under
  `BCHM.ExistenceOfLogTerminalModels n` and `BCHM.Nonvanishing n`, the weak log canonical models of
  the boundaries of a rational polytope `𝒞 ⊆ 𝓛_A(V)` on a variety admitting a klt pair are, up to
  isomorphism, finitely many.

## Implementation notes

The setting is that of `BCHM.ExistenceOfLogTerminalModels` and `BCHM.Nonvanishing`: varieties over
`ℂ` in `Scheme.{0}`, the scheme-theoretic properties of `X` as instances, and `π` a morphism over
`ℂ`, `π ≫ s_U = s_X`. The canonical divisor `K` of `X` is the one for which `(X, Δ₀)` is klt, and
the weak log canonical models are those of `K + Δ`, as in `BCHM.FinitenessOfModels`; a model `Z` is
a variety over `U`, `π_Z ≫ s_U = s_Z`.

That `X` is a normal variety of dimension `n` and `K` a canonical divisor are not separate
hypotheses: they are contained in `Flips.IsKawamataLogTerminal sX n K Δ₀`.

The `ℚ`-divisor `A` enters `𝓛_A(V)` and ampleness through `Mori.QDivisor.toRDivisor`.
The finite family is indexed by `Fin l`; each `ψ_j` is birational and over `U`, onto a normal
variety `Z_j` with `π_{Z_j}` projective and over `ℂ`. The composite `ξ ∘ ψ_j` of a rational map
with an isomorphism is `AlgebraicGeometry.Scheme.RationalMap.compHom`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 7.2
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips
open scoped Pointwise

section SurjectiveCase

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- The coefficients of a klt boundary are `< 1`. -/
private theorem klt_coeff_lt_one_aux {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (h : IsKawamataLogTerminal sX n K Δ) (P : Mori.PrimeDivisor X) : Δ.coeff P < 1 := by
  have hX : IsNormalVariety ℂ sX := h.1.isNormalVariety
  refine lt_of_le_of_ne (h.1.isBoundary P).2 fun h1 => ?_
  let DP : ProperDivisorOver ℂ sX :=
    ⟨DivisorOver.ofPrimeDivisor ℂ hX P, (inferInstance : IsProper (𝟙 X))⟩
  obtain ⟨a, ha⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres.exists_isDiscrepancy_of_isCartierCombination
      hX h.2.1 h.2.2.1 DP
  have hval : DP.valuation = P.divisorialValuation :=
    Valuation.ext fun φ => by
      change P.divisorialValuation (functionFieldMap (𝟙 X) φ) = _
      rw [functionFieldMap_id_apply]
  have ha' : a = -1 := by
    have := IsDiscrepancy.eq_neg_coeff (hval ▸ ha)
    rw [this, h1]
  have hlog : IsLogDiscrepancy sX n K Δ DP.valuation (1 + a) := ⟨a, ha, rfl⟩
  have := h.2.2.2 DP.valuation
    (MMP.Flips.ProperDivisorOver.hasNonemptyCenter DP) _ hlog
  rw [ha'] at this
  norm_num at this

private theorem roundDown_eq_zero_of_klt_aux {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (h : IsKawamataLogTerminal sX n K Δ) : DivisorWithCoeffs.roundDown Δ = 0 := by
  ext P
  have h1 := klt_coeff_lt_one_aux h P
  have h0 := (h.1.isBoundary P).1
  simp [DivisorWithCoeffs.roundDown]
  exact ⟨h0, h1⟩

/-- A klt pair has no non-klt centre. -/
private theorem not_isNonKltCentre_of_klt_aux {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (h : IsKawamataLogTerminal sX n K Δ) (Z : Set X) : ¬ IsNonKltCentre sX Δ Z := by
  rintro ⟨-, F, n', K', b, -, hb, hb0⟩
  have hb' := MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor
    h.2.1 h.2.2.1 hb
  exact absurd (h.2.2.2 F.valuation
    (MMP.Flips.ProperDivisorOver.hasNonemptyCenter F) b hb')
    (not_lt.2 hb0)

end SurjectiveCase

/-- `ExistenceOfLogTerminalModels.exists_eq_compHom_of_isKawamataLogTerminal` for `π`
surjective. -/
private theorem exists_eq_compHom_of_isKawamataLogTerminal_of_surjective_aux
    {n : ℕ} (hC : ExistenceOfLogTerminalModels n) (hD : Nonvanishing n)
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} (hUn : IsNormalVariety ℂ sU)
    (hU : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : Mori.IsProjectiveVariety ℂ sX)
    {π : X ⟶ U} (hπs : Surjective π) (hπ : π ≫ sU = sX) {K : Divisor X}
    {Δ₀ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ₀)
    {A : QDivisor X} (hA : A.IsEffective) (hAample : IsRelativelyAmple π A.toRDivisor)
    (hAQ : A.IsQCartier)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {𝒞 : Set (RDivisor X)} (h𝒞 : RDivisor.IsRationalPolytope 𝒞)
    (h𝒞V : 𝒞 ⊆ logCanonicalBoundaries sX n K A.toRDivisor V) :
    ∃ (l : ℕ) (Z' : Fin l → Scheme.{0}) (_ : ∀ j, IsLocallyNoetherian (Z' j))
      (_ : ∀ j, IsNormal (Z' j)) (sZ' : ∀ j, Z' j ⟶ Spec (.of ℂ)) (πZ' : ∀ j, Z' j ⟶ U)
      (ψ' : ∀ j, X.RationalMap (Z' j)),
      (∀ j, πZ' j ≫ sU = sZ' j ∧ IsNormalVariety ℂ (sZ' j) ∧
        IsGrothendieckProjective (πZ' j) ∧ Mori.RationalMap.IsBirational (ψ' j) ∧
        Flips.RationalMap.IsOver π (πZ' j) (ψ' j)) ∧
      ∀ Δ ∈ 𝒞, ∀ (Z : Scheme.{0}) [IsLocallyNoetherian Z] [IsNormal Z]
        (sZ : Z ⟶ Spec (.of ℂ)) (πZ : Z ⟶ U) (ψ : X.RationalMap Z), πZ ≫ sU = sZ →
        RationalMap.IsWeakLogCanonicalModel sX sZ π πZ n K Δ ψ →
        ∃ (j : Fin l) (ξ : Z' j ≅ Z), ψ = (ψ' j).compHom ξ.hom := by
  classical
  haveI : IsNormal U := hUn.2
  have hXn : IsNormalVariety ℂ sX := hklt.1.isNormalVariety
  have hdlt := hklt.isDivisoriallyLogTerminal
  have hround : DivisorWithCoeffs.roundDown Δ₀ = (0 : Divisor X) :=
    roundDown_eq_zero_of_klt_aux hklt
  have hG0 : (0 : RDivisor X).IsEffective :=
    DivisorWithCoeffs.isEffective_iff_nonneg.2 le_rfl
  have hGW : ∀ W : Set X, IsNonKltCentre sX Δ₀ W → ¬ W ⊆ ((0 : RDivisor X).supp : Set X) :=
    fun W hW _ => not_isNonKltCentre_of_klt_aux hklt W hW
  obtain ⟨A', V', L, hA'e, hA'q, hA'amp, -, hV', -, -, hrat, hRLE, -, h2, -, -, -⟩ :=
    IsDivisoriallyLogTerminal.exists_injOn_affineMap_logCanonicalBoundaries (J := Empty)
      hX hU hπ hklt.2.1 hV hA hAQ hAample hdlt hround hG0 hGW (fun e => e.elim)
  have hrw : ∀ B : RDivisor X, Divisor.toRDivisor (0 : Divisor X) + B = B := fun B => by
    have : Divisor.toRDivisor (0 : Divisor X) = 0 := by
      ext P
      simp [Divisor.coeff_toRDivisor]
    rw [this, zero_add]
  simp only [hrw] at hrat hRLE h2
  have hmem : ∀ Δ ∈ 𝒞, Δ ∈ A.toRDivisor +ᵥ V := fun Δ hΔ => by
    obtain ⟨B, ⟨hBV, -⟩, hB⟩ := Set.mem_vadd_set.1 (h𝒞V hΔ).1
    exact Set.mem_vadd_set.2 ⟨B, hBV, hB⟩
  have hL𝒞 : ∀ Δ ∈ 𝒞, L Δ ∈ logCanonicalBoundaries sX n K A'.toRDivisor V' := fun Δ hΔ =>
    (h2 Δ (h𝒞V hΔ)).1
  have hLklt : ∀ Δ ∈ 𝒞, IsKawamataLogTerminal sX n K (L Δ) := fun Δ hΔ =>
    (h2 Δ (h𝒞V hΔ)).2.1.isKawamataLogTerminal (by simpa using (h2 Δ (h𝒞V hΔ)).2.2) hklt.2.1
      (hL𝒞 Δ hΔ).2.2.2.2.1
  have hpoly : RDivisor.IsRationalPolytope (L '' 𝒞) :=
    h𝒞.affine_image L fun D hD => hrat D (hmem _ hD)
  obtain ⟨l, Z', i1, i2, sZ', πZ', ψ', hprops, hcover⟩ :=
    ExistenceOfLogTerminalModels.exists_eq_compHom_of_forall_isKawamataLogTerminal hC hD hUn hU hX
      hπ hπs hA'e hA'amp hA'q hV' hpoly
      (by rintro _ ⟨Δ, hΔ, rfl⟩; exact hL𝒞 Δ hΔ)
      (by rintro _ ⟨Δ, hΔ, rfl⟩; exact hLklt Δ hΔ)
  refine ⟨l, Z', i1, i2, sZ', πZ', ψ', fun j => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hprops j
    exact ⟨h2, h1, h3, h4, h5⟩
  intro Δ hΔ Y _ _ sY πY φ hπY hφ
  have hXq' : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hlc := (h𝒞V hΔ).2.2
  have hlc' := (hL𝒞 Δ hΔ).2.2
  have hRLE' : RDivisor.RLinearlyEquivalentOver π (Divisor.toRDivisor K + L Δ)
      ((1 : ℝ) • (Divisor.toRDivisor K + Δ)) := by
    obtain ⟨k, l, r, φ, s, L', hL', he⟩ := hRLE Δ (hmem Δ hΔ)
    refine ⟨k, l, r, φ, s, L', hL', ?_⟩
    rw [← he, one_smul]
    abel
  have hφ' := (RationalMap.isWeakLogCanonicalModel_iff_of_rLinearlyEquivalentOver hXq' hlc hlc'
    one_pos hRLE' φ).1 hφ
  exact hcover (L Δ) ⟨Δ, hΔ, rfl⟩ Y sY πY φ hπY hφ'

/-! ### The normalized image -/

/-- A morphism from a projective variety to a variety over `ℂ` is projective. -/
private theorem isProjective_of_comp_eq_of_isVariety' {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    (hX : Mori.IsProjectiveVariety ℂ sX) (hY : Mori.IsVariety ℂ sY)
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

/-- The kernel of a morphism from a reduced scheme is a radical ideal sheaf. -/
private theorem ker_radical_of_isReduced {Y U : Scheme.{0}} (h : Y ⟶ U) [IsReduced Y]
    [QuasiCompact h] : (Scheme.Hom.ker h).radical = Scheme.Hom.ker h := by
  refine le_antisymm ?_ (Scheme.IdealSheafData.le_radical _)
  rw [Scheme.IdealSheafData.le_def]
  intro V
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply]
  intro x hx
  obtain ⟨n, hn⟩ := hx
  rw [RingHom.mem_ker] at hn ⊢
  have hn' : ((h.app V.1).hom x) ^ n = 0 := by rw [← map_pow]; exact hn
  exact IsReduced.eq_zero _ ⟨n, hn'⟩

/-- A morphism from a reduced scheme whose range lies in the range of a closed immersion factors
through it. -/
private theorem exists_lift_of_range_subset {Y U T : Scheme.{0}} (i : T ⟶ U)
    [IsClosedImmersion i] (h : Y ⟶ U) [IsReduced Y] [QuasiCompact h]
    (hr : Set.range h ⊆ Set.range i) : ∃ h' : Y ⟶ T, h' ≫ i = h := by
  have hsupp : (Scheme.Hom.ker h).support ≤ (Scheme.Hom.ker i).support := by
    intro x hx
    have h1 : (x : U) ∈ closure (Set.range h) := by
      rw [← Scheme.Hom.support_ker]; exact hx
    have h2 : IsClosed (Set.range i) := (IsClosedImmersion.isClosedEmbedding i).isClosed_range
    have h3 : (((Scheme.Hom.ker i).support : TopologicalSpace.Closeds U) : Set U) =
        Set.range i := by
      rw [Scheme.Hom.support_ker]; exact h2.closure_eq
    show (x : U) ∈ (((Scheme.Hom.ker i).support : TopologicalSpace.Closeds U) : Set U)
    rw [h3]
    exact closure_minimal hr h2 h1
  have H : Scheme.Hom.ker i ≤ Scheme.Hom.ker h := by
    have := (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal (I := Scheme.Hom.ker i)
      (Z := (Scheme.Hom.ker h).support)).1 hsupp
    rwa [Scheme.IdealSheafData.vanishingIdeal_support, ker_radical_of_isReduced] at this
  exact ⟨IsClosedImmersion.lift i h H, IsClosedImmersion.lift_fac i h H⟩

/-- The normalization of the image `T = π(X)` (with its reduced structure) of a morphism `π` of
projective varieties: a normal projective variety `U'`, finite over `T` and birational to it, with
a surjective lift `π' : X ⟶ U'` of the dominant morphism `g : X ⟶ T`. -/
private theorem exists_normalized_image {U X : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    {sX : X ⟶ Spec (.of ℂ)} (hU : Mori.IsProjectiveVariety ℂ sU) [IsIntegral X]
    [IsNormal X] (hX : Mori.IsProjectiveVariety ℂ sX) {π : X ⟶ U} (hπ : π ≫ sU = sX) :
    ∃ (T U' : Scheme.{0}) (_ : IsIntegral T) (_ : IsIntegral U') (i : T ⟶ U) (g : X ⟶ T)
      (ν : U' ⟶ T) (π' : X ⟶ U'), IsClosedImmersion i ∧ IsDominant g ∧ Surjective g ∧
      g ≫ i = π ∧ IsFinite ν ∧ IsBirationalMorphism ν ∧
      Mori.IsNormalVariety ℂ (ν ≫ i ≫ sU) ∧ Mori.IsProjectiveVariety ℂ (ν ≫ i ≫ sU) ∧
      π' ≫ ν = g ∧ Surjective π' := by
  have hUvar : Mori.IsVariety ℂ sU := hU.toIsVariety
  haveI : IsIntegral U := hUvar.toIsIntegral
  haveI : IsSeparated sU := hUvar.toIsSeparated
  have hπp : IsProjective π := isProjective_of_comp_eq_of_isVariety' hX hUvar hπ
  haveI : IsProper π := hπp.isProper
  haveI : IsReduced π.image := Scheme.Hom.isReduced_image π
  haveI : IsDominant π.toImage := inferInstance
  have hgi : π.toImage ≫ π.imageι = π := Scheme.Hom.toImage_imageι π
  haveI : IsClosedImmersion π.imageι := inferInstance
  have hclosed : IsClosed (Set.range π) := π.isClosedMap.isClosed_range
  have hrg : Set.range π.toImage = π.imageι ⁻¹' Set.range π := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, by rw [← Scheme.Hom.comp_apply, hgi]⟩
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      apply (IsClosedImmersion.isClosedEmbedding π.imageι).injective
      rw [← Scheme.Hom.comp_apply, hgi]; exact hx
  have hgclosed : IsClosed (Set.range π.toImage) := by
    rw [hrg]; exact hclosed.preimage π.imageι.continuous
  haveI hgs : Surjective π.toImage :=
    surjective_of_isDominant_of_isClosed_range π.toImage hgclosed
  haveI : IrreducibleSpace π.image :=
    Function.Surjective.irreducibleSpace π.toImage.continuous hgs.surj
  haveI : IsIntegral π.image := isIntegral_of_irreducibleSpace_of_isReduced _
  have hTvar : Mori.IsVariety ℂ (π.imageι ≫ sU) := by
    haveI : IsSeparated (π.imageι ≫ sU) := inferInstance
    haveI : LocallyOfFiniteType (π.imageι ≫ sU) := inferInstance
    haveI : QuasiCompact (π.imageι ≫ sU) := inferInstance
    exact AlgebraicGeometry.IsVariety.mk
  have hTproj : Mori.IsProjectiveVariety ℂ (π.imageι ≫ sU) := by
    haveI := hTvar
    exact ⟨(MMP.isProjectiveMorphism_of_isClosedImmersion π.imageι).comp hU.isProjective⟩
  obtain ⟨U', ν, hνvar, hfin, hbir, -, -, hνproj⟩ :=
    MMP.exists_normalization_of_isVariety (π.imageι ≫ sU) hTvar
  haveI : IsIntegral U' :=
    (hνvar.1 : AlgebraicGeometry.IsVariety ℂ (ν ≫ π.imageι ≫ sU)).toIsIntegral
  haveI : IsNormal U' := hνvar.2
  haveI : IsFinite ν := hfin
  obtain ⟨π', hπ', -⟩ := Mori.IsBirationalMorphism.existsUnique_lift_of_isFinite_of_isDominant hbir
    π.toImage
  refine ⟨π.image, U', inferInstance, inferInstance, π.imageι, π.toImage, ν, π', inferInstance,
    inferInstance, hgs, hgi, hfin, hbir, hνvar, hνproj hTproj, hπ', ?_⟩
  haveI : IsDominant ν := hbir.isDominant
  haveI : IsProper π' := by
    haveI : IsSeparated (ν ≫ π.imageι) := inferInstance
    haveI : IsProper (π' ≫ (ν ≫ π.imageι)) := by
      rw [← Category.assoc, hπ', hgi]; infer_instance
    exact IsProper.of_comp π' (ν ≫ π.imageι)
  have hcl : IsClosed (Set.range π') := π'.isClosedMap.isClosed_range
  obtain ⟨x, hx⟩ := hgs.surj (genericPoint π.image)
  have hz : ν (π' x) = genericPoint π.image := by
    rw [← Scheme.Hom.comp_apply, hπ']; exact hx
  have hη : ν (genericPoint U') = genericPoint π.image := genericPoint_eq_of_isDominant ν
  have hspec := genericPoint_specializes (π' x)
  have heq : genericPoint U' = π' x :=
    (ν.isDiscrete_preimage_singleton (genericPoint π.image)).eq_of_specializes hspec hη hz
  have hmem : genericPoint U' ∈ Set.range π' := ⟨x, heq.symm⟩
  have huniv := ((genericPoint_spec U').mem_closed_set_iff hcl).1 hmem
  exact ⟨fun y => huniv (Set.mem_univ y)⟩

/-! ### Comparison of the bases -/

/-- Two rational maps into the source of a finite birational morphism `ν`, whose composites with
`ν ≫ i` (`i` a monomorphism) are the rational map of a dominant `p ≫ i`, are equal. -/
private theorem rationalMap_eq_of_compHom_eq_of_isBirationalMorphism
    {X₁ X₂ T S : Scheme.{0}} [IsIntegral X₁] [IsIntegral X₂] [IsIntegral T]
    {ν : X₂ ⟶ T} [IsFinite ν] (hν : IsBirationalMorphism ν) (i : T ⟶ S) [Mono i]
    {p : X₁ ⟶ T} [IsDominant p] {φ φ' : X₁.RationalMap X₂}
    (h : φ.compHom (ν ≫ i) = (p ≫ i).toRationalMap)
    (h' : φ'.compHom (ν ≫ i) = (p ≫ i).toRationalMap) : φ = φ' := by
  obtain ⟨g, rfl⟩ := φ.exists_rep
  obtain ⟨g', rfl⟩ := φ'.exists_rep
  rw [← Scheme.RationalMap.compHom_toRationalMap, Scheme.Hom.toRationalMap,
    Scheme.PartialMap.toRationalMap_eq_iff] at h h'
  obtain ⟨U, hU, hUl, _hUr, hUe⟩ := h
  obtain ⟨U', hU', hU'l, _hU'r, hU'e⟩ := h'
  have hUl' : U ≤ g.domain := hUl
  have hU'l' : U' ≤ g'.domain := hU'l
  have hUe' : X₁.homOfLE hUl' ≫ g.hom ≫ ν = U.ι ≫ p := by
    rw [← cancel_mono i]
    change X₁.homOfLE hUl' ≫ g.hom ≫ ν ≫ i =
      X₁.homOfLE (le_top : U ≤ ⊤) ≫ X₁.topIso.hom ≫ (p ≫ i) at hUe
    rw [Category.assoc, Category.assoc, Category.assoc]
    rw [hUe, Scheme.topIso_hom, Scheme.homOfLE_ι_assoc]
  have hU'e' : X₁.homOfLE hU'l' ≫ g'.hom ≫ ν = U'.ι ≫ p := by
    rw [← cancel_mono i]
    change X₁.homOfLE hU'l' ≫ g'.hom ≫ ν ≫ i =
      X₁.homOfLE (le_top : U' ≤ ⊤) ≫ X₁.topIso.hom ≫ (p ≫ i) at hU'e
    rw [Category.assoc, Category.assoc, Category.assoc]
    rw [hU'e, Scheme.topIso_hom, Scheme.homOfLE_ι_assoc]
  haveI : Finite (irreducibleComponents T) := by
    rw [irreducibleComponents_eq_singleton]; infer_instance
  haveI : Finite (irreducibleComponents X₂) := by
    rw [irreducibleComponents_eq_singleton]; infer_instance
  obtain ⟨V₀, hV₀, hiso⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational ν
    (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hν) (Or.inr inferInstance)
    (Or.inl ⟨inferInstance, inferInstance⟩)
  have hVb : IsBiregular ν V₀ := hiso
  have hV₀le : V₀ ≤ biregularLocus ν := le_biregularLocus hVb
  set W : X₁.Opens := U ⊓ U' ⊓ p ⁻¹ᵁ V₀ with hW
  have hpV : Dense ((p ⁻¹ᵁ V₀ : X₁.Opens) : Set X₁) := by
    have hne : (V₀ : Set T).Nonempty := hV₀.nonempty
    obtain ⟨x, hx⟩ := (Scheme.Hom.denseRange p).exists_mem_open V₀.isOpen hne
    exact (p ⁻¹ᵁ V₀).isOpen.dense ⟨x, hx⟩
  have hdW : Dense (W : Set X₁) :=
    ((hU.inter_of_isOpen_left hU' U.isOpen)).inter_of_isOpen_left hpV (U ⊓ U').isOpen
  have hWU : W ≤ U := fun x hx => hx.1.1
  have hWU' : W ≤ U' := fun x hx => hx.1.2
  have hl : W ≤ g.domain := hWU.trans hUl'
  have hr : W ≤ g'.domain := hWU'.trans hU'l'
  have e₁ : X₁.homOfLE hl ≫ g.hom ≫ ν = W.ι ≫ p := by
    rw [← X₁.homOfLE_homOfLE hWU hUl', Category.assoc, hUe', X₁.homOfLE_ι_assoc]
  have e₂ : X₁.homOfLE hr ≫ g'.hom ≫ ν = W.ι ≫ p := by
    rw [← X₁.homOfLE_homOfLE hWU' hU'l', Category.assoc, hU'e', X₁.homOfLE_ι_assoc]
  have key : X₁.homOfLE hl ≫ g.hom = X₁.homOfLE hr ≫ g'.hom := by
    refine MMP.Mori.eq_of_comp_eq_of_mem_biregularLocus ν
      (h := W.ι ≫ p) (by rw [Category.assoc, e₁]) (by rw [Category.assoc, e₂]) ?_
    intro w
    exact hV₀le w.2.2
  rw [Scheme.PartialMap.toRationalMap_eq_iff]
  exact ⟨W, hdW, hl, hr, key⟩

/-- If `φ : X ⤏ Y` is birational and `πY ∘ φ = π` as rational maps, then `πY(Y)` lies in the
closure of `π(W)` for a dense open `W`, and `π(W) ⊆ πY(Y)`. -/
private theorem exists_dense_open_image_subset {X Y U : Scheme.{0}} {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} (hφ : Mori.RationalMap.IsBirational φ)
    (hover : φ.compHom πY = π.toRationalMap) :
    ∃ W : X.Opens, Dense (W : Set X) ∧ π '' (W : Set X) ⊆ Set.range πY ∧
      Set.range πY ⊆ closure (π '' (W : Set X)) := by
  obtain ⟨e, he⟩ := hφ
  have hdom : φ.IsDominant := he ▸ e.isDominant_toRationalMap
  obtain ⟨g, rfl⟩ := φ.exists_rep
  rw [← Scheme.RationalMap.compHom_toRationalMap, Scheme.Hom.toRationalMap,
    Scheme.PartialMap.toRationalMap_eq_iff] at hover
  obtain ⟨W, hW, hl, _hr, he'⟩ := hover
  have hl' : W ≤ g.domain := hl
  have he'' : X.homOfLE hl' ≫ g.hom ≫ πY = W.ι ≫ π := by
    change X.homOfLE hl' ≫ g.hom ≫ πY =
      X.homOfLE (le_top : W ≤ ⊤) ≫ X.topIso.hom ≫ π at he'
    rw [he', Scheme.topIso_hom, Scheme.homOfLE_ι_assoc]
  have hdom' : IsDominant (X.homOfLE hl' ≫ g.hom) := by
    have := (Scheme.PartialMap.isDominant_toRationalMap_iff (g.restrict W hW hl')).1
      (by rw [Scheme.PartialMap.restrict_toRationalMap]; exact hdom)
    rwa [Scheme.PartialMap.restrict_hom] at this
  have hpt : ∀ w : W, πY (g.hom (X.homOfLE hl' w)) = π (W.ι w) := fun w => by
    have := congr_arg (fun f : (W : Scheme.{0}) ⟶ U => f w) he''
    simp only [Scheme.Hom.comp_apply] at this
    exact this
  refine ⟨W, hW, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨g.hom (X.homOfLE hl' ⟨x, hx⟩), hpt ⟨x, hx⟩⟩
  · rintro _ ⟨y, rfl⟩
    have hy : y ∈ closure (Set.range (X.homOfLE hl' ≫ g.hom)) := by
      rw [(Scheme.Hom.denseRange _).closure_range]; trivial
    have h2 := image_closure_subset_closure_image πY.continuous ⟨y, hy, rfl⟩
    refine closure_mono ?_ h2
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨W.ι w, w.2, by rw [← hpt w]; rfl⟩

/-- A weak log canonical model over `U` whose structure morphism factors through a finite
morphism `ι : U' ⟶ U` is a weak log canonical model over `U'`, provided it is a map over `U'`. -/
private theorem isWeakLogCanonicalModel_of_factor {k : Type} [Field k] {X Y U U' : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsLocallyNoetherian Y] [IsNormal Y]
    (ι : U' ⟶ U) [IsFinite ι] {π' : X ⟶ U'} {πY' : Y ⟶ U'} {n : ℕ} {K : Divisor X}
    {Δ : RDivisor X} {φ : X.RationalMap Y} (hπ' : IsGrothendieckProjective π')
    (hover : Flips.RationalMap.IsOver π' πY' φ)
    (h : RationalMap.IsWeakLogCanonicalModel sX sY (π' ≫ ι) (πY' ≫ ι) n K Δ φ) :
    RationalMap.IsWeakLogCanonicalModel sX sY π' πY' n K Δ φ := by
  have hbc := h.isNonPositive.isBirationalContractionOver
  have hY : IsGrothendieckProjective πY' :=
    IsProjective.of_comp πY' ι hbc.isGrothendieckProjective_target
  refine ⟨h.isLogCanonical, h.isQuasiProjectiveVariety_target,
    ⟨⟨hπ', hY, hbc.isBirational, hover, hbc.isMorphismInCodimOne, hbc.not_isInverseExceptional⟩,
      h.isNonPositive.exists_commonResolution⟩, ?_⟩
  haveI : QuasiCompact sY := h.isQuasiProjectiveVariety_target.toIsVariety.toQuasiCompact
  obtain ⟨m, r, L, hL, hD, hC⟩ := h.isRelativelyNef
  refine ⟨m, r, L, hL, hD, fun C hC' x hx => hC C ?_ x hx⟩
  intro z hz
  simp only [Scheme.Hom.comp_apply]
  rw [hC' z hz]

/-- A rational map over `T` is over `Z` for the composites with `h : T ⟶ Z`. -/
private theorem isOver_comp_hom {X Y T Z : Scheme.{0}} {g : X ⟶ T} {πY : Y ⟶ T} (h : T ⟶ Z)
    {φ : X.RationalMap Y} (hφ : Flips.RationalMap.IsOver g πY φ) :
    Flips.RationalMap.IsOver (g ≫ h) (πY ≫ h) φ := by
  unfold Flips.RationalMap.IsOver at hφ ⊢
  rw [← Scheme.RationalMap.compHom_compHom, hφ, Scheme.Hom.toRationalMap_comp]

/-- **Finiteness of weak log canonical models on a polytope** (BCHM Lemma 7.2). Assume
`ExistenceOfLogTerminalModels n` and `Nonvanishing n`. Let `π : X ⟶ U` be a morphism over `ℂ`
of normal projective varieties, `(X, Δ₀)` a klt pair (of dimension `n`) with canonical divisor
`K`, `A` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, `V` a rational affine subspace of the
`ℝ`-divisors on `X` and `𝒞 ⊆ 𝓛_A(V)` a rational polytope. Then there are finitely many birational
maps `ψ_j : X ⤏ Z_j` over `U`, onto normal varieties `Z_j` projective over `U`, such that for
every `Δ ∈ 𝒞` every weak log canonical model `ψ : X ⤏ Z` of `K + Δ` over `U` is `ξ ∘ ψ_j` for
some `j` and some isomorphism `ξ : Z_j ≅ Z`. -/
@[mmp "lem_bfm_polyope_e_base"]
public theorem ExistenceOfLogTerminalModels.exists_eq_compHom_of_isKawamataLogTerminal
    {n : ℕ} (hC : ExistenceOfLogTerminalModels n) (hD : Nonvanishing n)
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} (hUn : IsNormalVariety ℂ sU)
    (hU : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (hX : Mori.IsProjectiveVariety ℂ sX)
    {π : X ⟶ U} (hπ : π ≫ sU = sX) {K : Divisor X} {Δ₀ : RDivisor X}
    (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀)
    {A : QDivisor X} (hA : A.IsEffective) (hAample : IsRelativelyAmple π A.toRDivisor)
    (hAQ : A.IsQCartier)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {𝒞 : Set (RDivisor X)} (h𝒞 : RDivisor.IsRationalPolytope 𝒞)
    (h𝒞V : 𝒞 ⊆ logCanonicalBoundaries sX n K A.toRDivisor V) :
    ∃ (l : ℕ) (Z : Fin l → Scheme.{0}) (_ : ∀ j, IsLocallyNoetherian (Z j))
      (_ : ∀ j, IsNormal (Z j)) (sZ : ∀ j, Z j ⟶ Spec (.of ℂ)) (πZ : ∀ j, Z j ⟶ U)
      (ψ : ∀ j, X.RationalMap (Z j)),
      (∀ j, IsNormalVariety ℂ (sZ j) ∧ πZ j ≫ sU = sZ j ∧ IsGrothendieckProjective (πZ j) ∧
        Mori.RationalMap.IsBirational (ψ j) ∧ Flips.RationalMap.IsOver π (πZ j) (ψ j)) ∧
      ∀ Δ ∈ 𝒞,
      ∀ (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) [IsLocallyNoetherian Y] [IsNormal Y]
        (πY : Y ⟶ U) (φ : X.RationalMap Y), πY ≫ sU = sY →
        RationalMap.IsWeakLogCanonicalModel sX sY π πY n K Δ φ →
        ∃ (j : Fin l) (ξ : Z j ≅ Y), φ = (ψ j).compHom ξ.hom := by
  classical
  obtain ⟨T, U', hTi, hU'i, i, g, ν, π', hi, hgd, hgs, hgi, hνf, hνb, hνvar, hνproj, hπ'ν,
    hπ's⟩ := exists_normalized_image hU hX hπ
  haveI := hTi
  haveI := hU'i
  haveI := hi
  haveI := hgd
  haveI := hνf
  haveI : IsNormal U' := hνvar.2
  have hπι : π' ≫ ν ≫ i = π := by rw [← Category.assoc, hπ'ν, hgi]
  have hπ'sU : π' ≫ (ν ≫ i ≫ sU) = sX := by
    rw [← Category.assoc, hπ'ν, ← Category.assoc, hgi, hπ]
  have hample' : IsRelativelyAmple π' A.toRDivisor :=
    IsRelativelyAmple.of_comp π' (ν ≫ i) (by rw [hπι]; exact hAample)
  have hπ'proj : IsGrothendieckProjective π' :=
    isProjective_of_comp_eq_of_isVariety' hX hνvar.1 hπ'sU
  have hUvar : Mori.IsVariety ℂ sU := hU.toIsVariety
  haveI : QuasiCompact sU := hUvar.toQuasiCompact
  haveI : CompactSpace U :=
    ⟨by simpa using QuasiCompact.isCompact_preimage (f := sU) Set.univ isOpen_univ isCompact_univ⟩
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : QuasiSeparatedSpace U := inferInstance
  have hιproj : IsGrothendieckProjective (ν ≫ i) :=
    Stacks.FiniteMorphismProjective.isProjective_of_isFinite (ν ≫ i)
  obtain ⟨l, Z', i1, i2, sZ', πZ', ψ', hprops, hcover⟩ :=
    exists_eq_compHom_of_isKawamataLogTerminal_of_surjective_aux hC hD hνvar hνproj hX hπ's hπ'sU
      hΔ₀ hA hample' hAQ hV h𝒞 h𝒞V
  refine ⟨l, Z', i1, i2, sZ', fun j => πZ' j ≫ (ν ≫ i), ψ', fun j => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hprops j
    refine ⟨h2, ?_, MMP.isProjective_comp h3 hιproj, h4, ?_⟩
    · rw [Category.assoc, Category.assoc]; exact h1
    · have := isOver_comp_hom (ν ≫ i) h5
      rwa [hπι] at this
  intro Δ hΔ Y sY _ _ πY φ hπY hφ
  haveI hYvar : Mori.IsQuasiProjectiveVariety ℂ sY := hφ.isQuasiProjectiveVariety_target
  haveI : IsIntegral Y := hYvar.toIsVariety.toIsIntegral
  have hbc := hφ.isNonPositive.isBirationalContractionOver
  haveI : IsProper πY := hbc.isGrothendieckProjective_target.isProper
  obtain ⟨W, hW, hW1, hW2⟩ := exists_dense_open_image_subset hbc.isBirational hbc.isOver
  have hclosed : IsClosed (Set.range i) := (IsClosedImmersion.isClosedEmbedding i).isClosed_range
  have hπrange : ∀ x, π x = i (g x) := fun x => by
    rw [← hgi]; rfl
  have hπsub : π '' (W : Set X) ⊆ Set.range i := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨g x, (hπrange x).symm⟩
  have hrange : Set.range πY ⊆ Set.range i := hW2.trans (closure_minimal hπsub hclosed)
  obtain ⟨πYT, hYT⟩ := exists_lift_of_range_subset i πY hrange
  have hdense : Dense (g '' (W : Set X)) := (Scheme.Hom.denseRange g).dense_image g.continuous hW
  haveI : IsDominant πYT := by
    refine ⟨Dense.mono ?_ hdense⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := hW1 ⟨x, hx, rfl⟩
    refine ⟨y, ?_⟩
    apply (IsClosedImmersion.isClosedEmbedding i).injective
    rw [← Scheme.Hom.comp_apply, hYT, hy, hπrange]
  obtain ⟨πY', hπY'ν, -⟩ :=
    Mori.IsBirationalMorphism.existsUnique_lift_of_isFinite_of_isDominant hνb πYT
  have hπY' : πY' ≫ ν ≫ i = πY := by rw [← Category.assoc, hπY'ν, hYT]
  have hπY's : πY' ≫ (ν ≫ i ≫ sU) = sY := by
    rw [← Category.assoc, hπY'ν, ← Category.assoc, hYT, hπY]
  have hover' : Flips.RationalMap.IsOver π' πY' φ := by
    unfold Flips.RationalMap.IsOver
    refine rationalMap_eq_of_compHom_eq_of_isBirationalMorphism hνb i (p := g) ?_ ?_
    · rw [Scheme.RationalMap.compHom_compHom, hπY', hbc.isOver, ← hgi,
        Scheme.Hom.toRationalMap_comp]
    · rw [← Scheme.Hom.toRationalMap_comp, ← Category.assoc, hπ'ν]
  have hφ' : RationalMap.IsWeakLogCanonicalModel sX sY (π' ≫ ν ≫ i) (πY' ≫ ν ≫ i) n K Δ φ := by
    rw [hπι, hπY']; exact hφ
  have hweak := isWeakLogCanonicalModel_of_factor (ν ≫ i) hπ'proj hover' hφ'
  exact hcover Δ hΔ Y sY πY' φ hπY's hweak

end MMP.BCHM
