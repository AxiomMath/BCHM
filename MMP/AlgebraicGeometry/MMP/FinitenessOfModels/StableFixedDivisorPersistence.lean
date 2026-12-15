module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.FiniteGenerationDatum
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.Nonvanishing
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.StableFixedDivisor
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.DatumLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.LogDiscrepancyIncreaseOpen
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.PositiveCoefficientStablyFixed
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NegativeOfLogDiscrepancy
public import MMP.AlgebraicGeometry.MMP.AmpleModel.WeakModelSemiampleModel
public import MMP.AlgebraicGeometry.MMP.AmpleModel.SemiampleModelFixedDivisor
public import MMP.AlgebraicGeometry.Positivity.PseudoEffectiveDominant
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CommonResolutionDifference
public import MMP.AlgebraicGeometry.Divisor.Birational.StrictTransform
public import MMP.AlgebraicGeometry.Morphisms.Birational.BirationalFunctionField
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackDifference
public import MMP.AlgebraicGeometry.Intersection.RIntersectionNumber
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyExistence
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Morphisms.Separated

/-!
# Persistence of the stable fixed divisor near the boundary

Assume the existence of log terminal models (`BCHM.ExistenceOfLogTerminalModels`) and non-vanishing
(`BCHM.Nonvanishing`) in dimension `n`. Let `(π, A, B)` satisfy `BCHM.IsFiniteGenerationDatum` in
dimension `n`, with `π : X ⟶ Z`, `Δ = A + B` and `V` the real vector space spanned by the
components of `Δ`. Then there is `δ > 0` such that every prime divisor `G` in the stable fixed
divisor of `K_X + Δ` over `Z` lies in the stable fixed divisor of `K_X + Ξ` over `Z` for every
`Ξ = A + B'` with `B' ∈ V`, `B' ≥ 0`, `(X, Ξ)` log canonical and `‖Ξ - Δ‖ < δ`.

## Main results

* `BCHM.IsFiniteGenerationDatum.exists_pos_mem_stableFixedDivisorOver`: under
  `BCHM.ExistenceOfLogTerminalModels n` and `BCHM.Nonvanishing n`, the stable fixed divisor of
  `K_X + A + B` over `Z` is contained in that of `K_X + A + B'` for every lc `A + B'` near `A + B`
  with `0 ≤ B' ∈ V`.

## Implementation notes

`BCHM.ExistenceOfLogTerminalModels` and `BCHM.Nonvanishing` are stated for complex varieties in
`Scheme.{0}`, so the datum is taken with `k = ℂ` and `X Z : Scheme.{0}`. The span `V` of the
components of `Δ` is `Finsupp.supported ℝ ℝ Supp Δ`, and `‖Ξ - Δ‖ < δ` is the sup norm of the
coefficients, `|coeff_P Ξ - coeff_P Δ| < δ` for every prime divisor `P`; any norm on the
finite-dimensional space `V` gives an equivalent statement. The hypothesis that `(X, Ξ)` is log
canonical contains that `Ξ` is a boundary on the normal variety `X` and that `K + Ξ` is
`ℝ`-Cartier; with `A, B' ≥ 0` this makes `(X, Ξ)` a log pair.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 8.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap.IsBirationalContractionOver

open MMP.Mori MMP.Flips

section Aux

/-- If a birational morphism `f : X ⟶ Y` onto a normal scheme maps the generic point of a prime
divisor `E` to that of a prime divisor `Q`, then `ord_E`, read in `k(Y)`, is `ord_Q`. -/
private theorem valuationOver_eq_divisorialValuation_ef2 {X Y : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} (hf : IsBirationalMorphism f) [IsDominant f] (E : Mori.PrimeDivisor X)
    (Q : Mori.PrimeDivisor Y) (heq : f E.genericPoint = Q.genericPoint) :
    E.valuationOver f = Q.divisorialValuation := by
  have := Q.isDiscreteValuationRing_localRing
  have : ValuationRing (Y.presheaf.stalk (f E.genericPoint)) := by rw [heq]; infer_instance
  have := MMP.Positivity.isIso_stalkMap_of_valuationRing f hf.functionFieldMap_bijective
    E.genericPoint
  refine Valuation.ext fun t => ?_
  rw [Mori.PrimeDivisor.valuationOver_apply]
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero, map_zero]
  rw [Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ((map_ne_zero _).mpr ht),
    Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ht,
    MMP.Positivity.ord_functionFieldMap_of_isIso f E Q heq t]

/-- `ord_G` read in `k(Y)` through `q` is `ord_G` read in `k(X)` through `p`, followed by the
identification `θ : k(Y) → k(X)` induced by `φ = q ∘ p⁻¹`. -/
private theorem valuationOver_snd_eq_comap_ef2 {W X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] {φ : X.RationalMap Y} {p : W ⟶ X}
    {q : W ⟶ Y} [IsDominant p] [IsDominant q] {h : X.RationalMap W}
    (hinv : MMP.Mori.RationalMap.IsInverse p.toRationalMap h) (hcomp : h.compHom q = φ)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField) (G : Mori.PrimeDivisor W) :
    G.valuationOver q = (G.valuationOver p).comap θ := by
  refine Valuation.ext fun t => ?_
  rw [Mori.PrimeDivisor.valuationOver_apply, Valuation.comap_apply,
    Mori.PrimeDivisor.valuationOver_apply,
    MMP.NonPositiveSections.functionFieldMap_apply_eq_of_ht φ p q h hinv hcomp θ
      hθ t]

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_ef2 {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- **The push-forward of a canonical divisor.** For a common resolution `(W, p, q)` of a
birational contraction `φ : X ⤏ Y` of normal varieties, `φ_* K` is a canonical divisor of `Y` for
every canonical divisor `K` of `X`. -/
private theorem isCanonicalDivisor_transformDivisor_ef2 {X Y W U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (hX : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY) {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ) {p : W ⟶ X} {q : W ⟶ Y}
    (hpq : IsCommonResolution sX sY φ p q) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) :
    Divisor.IsCanonicalDivisor sY n (Mori.RationalMap.transformDivisor φ K) := by
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hss]; exact hWp
  haveI : LocallyOfFiniteType (p ≫ sX) := hWp.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  have hdW : topologicalKrullDim W = n := by
    haveI := hX.1
    haveI := hWp.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
      hpq.isBirationalMorphism_fst).symm.trans hn
  have hnY : topologicalKrullDim Y = n := by
    haveI := hY.1
    haveI := hWq.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sY (q ≫ sY)
      hpq.isBirationalMorphism_snd).trans hdW
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (p ≫ sX) hWp hdW
  obtain ⟨KY₀, hKY₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sY hY hnY
  obtain ⟨KW, hKW, hpKW⟩ := MMP.Fourfold.TerminalChainComparison.Main.exists_isCanonicalDivisor_transformDivisor_eq
    hX hWp hpq.isBirationalMorphism_fst hK hK₀
  have hKWq : KW.IsCanonicalDivisor (q ≫ sY) n := by rw [hss]; exact hKW
  have hcan := MMP.Fourfold.TerminalChainComparison.Main.isCanonicalDivisor_transformDivisor hY hWq
    hpq.isBirationalMorphism_snd hKY₀ hKWq
  have heq : Mori.RationalMap.transformDivisor φ K =
      Mori.RationalMap.transformDivisor (X := W) q.toRationalMap KW := by
    apply Divisor.toRDivisor_injective
    have h1 := hpq.transformDivisor_snd_eq hX hY hφ (Divisor.toRDivisor KW)
    rw [transformDivisor_toRDivisor_ef2, transformDivisor_toRDivisor_ef2, hpKW] at h1
    rw [h1, transformDivisor_toRDivisor_ef2]
  rw [heq]
  exact hcan

/-- A variety is separated over the terminal scheme. -/
private theorem isSeparated_terminal_of_isVariety_ef2 {Z : Scheme.{0}} {s : Z ⟶ Spec (.of ℂ)}
    (h : Mori.IsVariety ℂ s) : IsSeparated (Z ↘ ⊤_ Scheme) := by
  have := h
  rw [show (Z ↘ ⊤_ Scheme) = s ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
    Limits.terminal.hom_ext _ _]
  infer_instance

/-- A normal variety is separated over the terminal scheme. -/
private theorem isSeparated_terminal_ef2 {Z : Scheme.{0}} {s : Z ⟶ Spec (.of ℂ)}
    (h : IsNormalVariety ℂ s) : IsSeparated (Z ↘ ⊤_ Scheme) :=
  isSeparated_terminal_of_isVariety_ef2 h.1

/-- **The coefficient of the difference of the pull-backs at a strict transform.** Let `(W, p, q)`
be a common resolution of a birational contraction `φ : X ⤏ Y`, `G` a prime divisor of `W` with
`p_* G = F`, and `b`, `b'` the log discrepancies of `ord_F` with respect to `(X, Δ)` and, through
`θ`, to `(Y, φ_* Δ)`. Then the coefficient of `p^*(K + Δ) - q^* φ_*(K + Δ)` along `G` is
`b' - b`. -/
private theorem coeff_sub_eq_ef2 {X Y U W : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsLocallyNoetherian W] [IsNormal W] (hX : IsNormalVariety ℂ sX)
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ)
    {p : W ⟶ X} {q : W ⟶ Y} (hpq : IsCommonResolution sX sY φ p q)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {pD qD : RDivisor W}
    (hpD : IsRCartierPullback p (Divisor.toRDivisor K + Δ) pD)
    (hqD : IsRCartierPullback q
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) qD)
    (G : Mori.PrimeDivisor W) (F : Mori.PrimeDivisor X)
    (hGF : Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap G = some F)
    {b b' : ℝ} (hb : IsLogDiscrepancy sX n K Δ F.divisorialValuation b)
    (hb' : IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
      (Mori.RationalMap.transformDivisor φ Δ) (F.divisorialValuation.comap θ) b') :
    (pD - qD).coeff G = b' - b := by
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : CompactSpace W := by
    haveI := hWp.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_terminal_ef2 hX
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  haveI : IsProper (𝟙 W) := inferInstance
  have hid : IsBirationalMorphism (𝟙 W) := isBirationalMorphism_of_isIso _
  haveI : IsDominant (𝟙 W) := inferInstance
  have hGp : p G.genericPoint = F.genericPoint :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p G F).1 hGF
  have hv1 : G.valuationOver p = F.divisorialValuation :=
    valuationOver_eq_divisorialValuation_ef2 hpq.isBirationalMorphism_fst G F hGp
  obtain ⟨h₀, hinv, hcomp⟩ := hpq.exists_isInverse_compHom
  have hv2 : G.valuationOver q = F.divisorialValuation.comap θ := by
    rw [← hv1]
    exact valuationOver_snd_eq_comap_ef2 hinv hcomp θ hθ G
  have e1 : G.valuationOver (𝟙 W ≫ p) = G.valuationOver p := by
    refine Valuation.ext fun t => ?_
    simp [Mori.PrimeDivisor.valuationOver_apply]
  have e2 : G.valuationOver (𝟙 W ≫ q) = G.valuationOver q := by
    refine Valuation.ext fun t => ?_
    simp [Mori.PrimeDivisor.valuationOver_apply]
  have hV : IsNormalVariety ℂ (𝟙 W ≫ p ≫ sX) := by rw [Category.id_comp]; exact hWp
  refine MMP.Mori.IsCommonResolution.coeff_pullback_eq_sub_of_isLogDiscrepancy (h := 𝟙 W) hφ hpq hV
    hid hpD hqD (hpD.isRCartierPullback_id_sub hqD) G (n := n) ?_ ?_
  · rw [e1, hv1]; exact hb
  · rw [e2, hv2]; exact hb'

/-- **Existence of the log discrepancies of a strict transform.** Let `(W, p, q)` be a common
resolution of a birational contraction `φ : X ⤏ Y` of normal varieties and `G` a prime divisor of
`W` with `p_* G = F`. Then `ord_F` has a log discrepancy with respect to `(X, Δ)` and, through `θ`,
with respect to `(Y, φ_* Δ)`. -/
private theorem exists_isLogDiscrepancy_ef2 {X Y U W : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (hX : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY)
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ)
    {p : W ⟶ X} {q : W ⟶ Y} (hpq : IsCommonResolution sX sY φ p q)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} (hK : K.IsCanonicalDivisor sX n)
    (hKΔ : IsCartierCombination (Divisor.toRDivisor K + Δ))
    (hKΓ : IsCartierCombination (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
      Mori.RationalMap.transformDivisor φ Δ))
    (G : Mori.PrimeDivisor W) (F : Mori.PrimeDivisor X)
    (hGF : Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap G = some F) :
    ∃ b b' : ℝ, IsLogDiscrepancy sX n K Δ F.divisorialValuation b ∧
      IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
        (Mori.RationalMap.transformDivisor φ Δ) (F.divisorialValuation.comap θ) b' := by
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hss]; exact hWp
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_terminal_ef2 hX
  have hGp : p G.genericPoint = F.genericPoint :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p G F).1 hGF
  have hv1 : G.valuationOver p = F.divisorialValuation :=
    valuationOver_eq_divisorialValuation_ef2 hpq.isBirationalMorphism_fst G F hGp
  obtain ⟨h₀, hinv, hcomp⟩ := hpq.exists_isInverse_compHom
  have hv2 : G.valuationOver q = F.divisorialValuation.comap θ := by
    rw [← hv1]
    exact valuationOver_snd_eq_comap_ef2 hinv hcomp θ hθ G
  let EX : ProperDivisorOver ℂ sX :=
    ⟨⟨W, p, hWp, hpq.isBirationalMorphism_fst, G⟩, inferInstance⟩
  let EY : ProperDivisorOver ℂ sY :=
    ⟨⟨W, q, hWq, hpq.isBirationalMorphism_snd, G⟩, inferInstance⟩
  obtain ⟨b, hb⟩ := MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor
    hX hK hKΔ EX
  obtain ⟨b', hb'⟩ := MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor
    hY (isCanonicalDivisor_transformDivisor_ef2 hX hY hφ hpq hK) hKΓ EY
  refine ⟨b, b', ?_, ?_⟩
  · rw [← hv1]; exact hb
  · rw [← hv2]; exact hb'

section ExceptionalAux

variable {X Y W : Scheme.{0}}

/-- If a representative `g'` of `φ` sends the generic point of `P` to that of `E`, the strict
transform of `P` is `E`. -/
private theorem transformPrimeDivisor_eq_some_of_genericPoint_eq_ef2 [IsReduced X]
    [IsSeparated (Y ↘ ⊤_ Scheme)] {φ : X.RationalMap Y}
    {P : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor Y} (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = φ) (hP : P.genericPoint ∈ g'.domain)
    (hE : E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩) :
    Mori.RationalMap.transformPrimeDivisor φ P = some E := by
  refine Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mpr
    ⟨Mori.RationalMap.definedAt_iff.mpr ⟨g', hP, hg'⟩, ?_⟩
  have h1 : Mori.RationalMap.transform φ P.idealSheaf.support = E.idealSheaf.support := by
    apply SetLike.coe_injective
    rw [MMP.Flips.coe_transform_eq_closure_singleton g' hg' P hP, ← hE]
    exact (AlgebraicGeometry.PrimeDivisor.support_eq_closure E).symm
  have := E.integral
  rw [Mori.RationalMap.transformIdeal, h1, MMP.Positivity.vanishingIdeal_support_of_isReduced]

/-- Every representative `g` of an inverse of a birational morphism `p` satisfies
`g ≫ p = ι`. -/
private theorem hom_comp_eq_of_isInverse_ef2 [IsIntegral W] [IsIntegral X]
    [IsSeparated (X ↘ ⊤_ Scheme)] {p : W ⟶ X} {h : X.RationalMap W}
    (hinv : Mori.RationalMap.IsInverse p.toRationalMap h) (g : X.PartialMap W)
    (hg : g.toRationalMap = h) : g.hom ≫ p = g.domain.ι := by
  have h1 : (g.compHom p).toRationalMap = (Scheme.Hom.toPartialMap (𝟙 X)).toRationalMap := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg]
    exact hinv.compHom_eq_id
  have h2 := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
    (Scheme.PartialMap.toRationalMap_eq_iff.mp h1)
  exact h2.trans (Category.comp_id _)

/-- **A prime divisor without strict transform is exceptional.** Let `p : W ⟶ X` be a proper
birational morphism with inverse `h`, `q : W ⟶ Y` a birational morphism and `φ = q ∘ h`. A prime
divisor `G` of `X` that `φ` does not send to a prime divisor of `Y` is `φ`-exceptional. -/
private theorem isExceptional_of_transformPrimeDivisor_eq_none_ef2 [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral W] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [IsSeparated (X ↘ ⊤_ Scheme)] [IsSeparated (Y ↘ ⊤_ Scheme)]
    {p : W ⟶ X} [IsProper p] [IsDominant p] {q : W ⟶ Y} [IsSeparated q] [IsDominant q]
    (hq : Function.Bijective (functionFieldMap q)) {h : X.RationalMap W}
    (hinv : Mori.RationalMap.IsInverse p.toRationalMap h) {φ : X.RationalMap Y}
    (hcomp : h.compHom q = φ) {G : Mori.PrimeDivisor X}
    (hG : Mori.RationalMap.transformPrimeDivisor φ G = none) :
    Mori.RationalMap.IsExceptional φ G := by
  subst hcomp
  rw [Mori.RationalMap.isExceptional_iff]
  intro _
  have hdom : G.genericPoint ∈ h.domain :=
    MMP.Flips.RationalMap.mem_domain_of_coheight_le_one (𝟙 X) p h
      hinv.compHom_eq_id G.coheight_genericPoint.le
  obtain ⟨g, hgG, hg⟩ := Mori.RationalMap.definedAt_iff.mp hdom
  have hgp := hom_comp_eq_of_isInverse_ef2 hinv g hg
  have hrep : (g.compHom q).toRationalMap = h.compHom q := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg]
  rw [MMP.Flips.le_closedsCodimension_iff_le_coheight,
    MMP.Flips.coe_transform_eq_closure_singleton (g.compHom q) hrep G hgG]
  set w := g.hom ⟨G.genericPoint, hgG⟩ with hw
  have hpw : p w = G.genericPoint := by
    change (g.hom ≫ p) ⟨G.genericPoint, hgG⟩ = _
    rw [hgp]; rfl
  set y := q w with hy
  have hy' : (g.compHom q).hom ⟨G.genericPoint, hgG⟩ = y := rfl
  suffices h2 : 2 ≤ Order.coheight y by
    intro x hx
    have hxy : x ≤ y := specializes_iff_mem_closure.mpr hx
    exact h2.trans (Order.coheight_anti hxy)
  by_contra hlt
  push Not at hlt
  have hy1 : Order.coheight y ≤ 1 := by
    by_contra h
    push Not at h
    exact absurd (Order.add_one_le_of_lt h) (by rw [one_add_one_eq_two]; exact not_le.mpr hlt)
  rcases eq_or_ne (Order.coheight y) 0 with h0 | h0
  · have hmax : IsMax y := Order.coheight_eq_zero.mp h0
    have hgen : y = genericPoint Y := by
      have h1 : y ≤ genericPoint Y :=
        specializes_iff_mem_closure.mpr ((genericPoint_spec Y).specializes trivial).mem_closure
      exact (Specializes.antisymm (hmax h1) h1).eq
    have hqW : q (genericPoint W) = genericPoint Y :=
      map_genericPoint_of_isDominant q
    haveI : ValuationRing (Y.presheaf.stalk (q (genericPoint W))) := by
      rw [hqW]; exact inferInstanceAs (ValuationRing Y.functionField)
    haveI : ValuationRing (Y.presheaf.stalk (q w)) := by
      rw [← hy, hgen]; exact inferInstanceAs (ValuationRing Y.functionField)
    haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing q hq (genericPoint W)
    haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing q hq w
    have heq : w = genericPoint W :=
      MMP.Positivity.eq_of_isIso_stalkMap q hq (by rw [hqW, ← hy, hgen])
    have h1 := G.coheight_genericPoint
    rw [← hpw, heq, map_genericPoint_of_isDominant p] at h1
    have h0X : Order.coheight (genericPoint X) = 0 :=
      Order.coheight_eq_zero.mpr fun z _ =>
        specializes_iff_mem_closure.mpr ((genericPoint_spec X).specializes trivial).mem_closure
    rw [h0X] at h1
    exact zero_ne_one h1
  · have h1 : Order.coheight y = 1 := le_antisymm hy1 (Order.one_le_iff_ne_zero.mpr h0)
    have hF := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne y h1
    rw [transformPrimeDivisor_eq_some_of_genericPoint_eq_ef2 (g.compHom q) hrep hgG
      (E := AlgebraicGeometry.PrimeDivisor.ofCoheightOne y h1) (hF.trans hy'.symm)] at hG
    exact Option.some_ne_none _ hG

end ExceptionalAux

/-- **Strict increase of log discrepancies makes exceptional prime divisors stably fixed.** Let
`φ : X ⤏ Y` be a birational contraction over `Z` onto a `ℚ`-factorial variety, `(W, p, q)` a
common resolution of `φ`, `K` a canonical divisor of `X` and `Ξ` an `ℝ`-divisor on `X` with
`K + Ξ` `ℝ`-Cartier. If `a_ℓ(ord_F, X, Ξ) < a_ℓ(ord_F, Y, φ_* Ξ)` for the `φ`-exceptional prime
divisors `F`, then every `φ`-exceptional prime divisor lies in the stable fixed divisor of `K + Ξ`
over `Z`. -/
private theorem mem_stableFixedDivisorOver_of_forall_lt_ef2 {X Y Z W : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} [Z.IsSeparated]
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsLocallyNoetherian W] [IsNormal W]
    (hX : IsNormalVariety ℂ sX) (hXq : Mori.IsQuasiProjectiveVariety ℂ sX)
    (hY : IsNormalVariety ℂ sY) (hYq : MMP.Fourfold.IsQFactorial sY)
    {π : X ⟶ Z} {πY : Y ⟶ Z} {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ)
    {p : W ⟶ X} {q : W ⟶ Y} (hpq : IsCommonResolution sX sY φ p q)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {Ξ : RDivisor X}
    (hKΞ : IsCartierCombination (Divisor.toRDivisor K + Ξ))
    (hlt : ∀ F : Mori.PrimeDivisor X, Mori.RationalMap.IsExceptional φ F →
      ∀ b b' : ℝ, IsLogDiscrepancy sX n K Ξ F.divisorialValuation b →
        IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
          (Mori.RationalMap.transformDivisor φ Ξ) (F.divisorialValuation.comap θ) b' → b < b')
    {G : Mori.PrimeDivisor X} (hG : Mori.RationalMap.IsExceptional φ G) :
    G ∈ RDivisor.stableFixedDivisorOver π (Divisor.toRDivisor K + Ξ) := by
  classical
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : CompactSpace W := by
    haveI := hWp.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hKΓ' : IsCartierCombination
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Ξ)) :=
    hYq.isCartierCombination _
  have hKΓ : IsCartierCombination (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
      Mori.RationalMap.transformDivisor φ Ξ) := by
    rw [map_add, transformDivisor_toRDivisor_ef2] at hKΓ'
    exact hKΓ'
  obtain ⟨pD, hpD, -⟩ := MMP.Flips.existsUnique_isRCartierPullback p hKΞ
  obtain ⟨qD, hqD, -⟩ := MMP.Flips.existsUnique_isRCartierPullback q hKΓ'
  obtain ⟨GW, hGW, -⟩ := MMP.BCHM.existsUnique_transformPrimeDivisor_eq_some hX hWp.1
    hpq.isBirationalMorphism_fst G
  obtain ⟨b, b', hb, hb'⟩ := exists_isLogDiscrepancy_ef2 hX hY hφ hpq θ hθ hK hKΞ hKΓ GW G hGW
  have key := coeff_sub_eq_ef2 hX hφ hpq θ hθ hpD hqD GW G hGW hb hb'
  have hbb := hlt G hG b b' hb hb'
  refine mem_stableFixedDivisorOver_of_coeff_pos hX hXq hY hYq hφ hpq hpD hqD hGW ?_
  rw [key]
  linarith

end Aux

end MMP.BCHM.RationalMap.IsBirationalContractionOver

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- **Persistence of the stable fixed divisor.** Assume `ExistenceOfLogTerminalModels n` and
`Nonvanishing n`. If `(π, A, B)` satisfies `IsFiniteGenerationDatum` in dimension `n`, with
`π : X ⟶ Z` and canonical divisor `K` of `X`, then there is `δ > 0` such that every prime divisor
`G` in the stable fixed divisor of `K + A + B` over `Z` lies in the stable fixed divisor of
`K + A + B'` over `Z`, for every `B' ≥ 0` supported on `Supp (A + B)` with `(X, A + B')` log
canonical and the coefficients of `A + B'` within `δ` of those of `A + B`. -/
@[mmp "lem_bfm_e_to_f_2"]
public theorem IsFiniteGenerationDatum.exists_pos_mem_stableFixedDivisorOver {n : ℕ}
    {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {π : X ⟶ Z} {K : Divisor X} {A : QDivisor X} {B : RDivisor X}
    (hF : IsFiniteGenerationDatum sX sZ π n K A B)
    (hC : ExistenceOfLogTerminalModels n) (hD : Nonvanishing n) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ G ∈ RDivisor.stableFixedDivisorOver π (Divisor.toRDivisor K + (A.toRDivisor + B)),
      ∀ B' : RDivisor X,
        B' ∈ Finsupp.supported ℝ ℝ (↑(A.toRDivisor + B).support : Set (Mori.PrimeDivisor X)) →
        0 ≤ B' → IsLogCanonical sX n K (A.toRDivisor + B') →
        (∀ P, |(A.toRDivisor + B').coeff P - (A.toRDivisor + B).coeff P| < δ) →
        G ∈ RDivisor.stableFixedDivisorOver π (Divisor.toRDivisor K + (A.toRDivisor + B')) := by
  classical
  obtain ⟨Y, hYln, hYn, sY, πY, μ, hcomp, hltm⟩ := hF.exists_isLogTerminalModel hC hD
  haveI := hYln
  haveI := hYn
  haveI hZn : IsNormal Z := hF.isNormalVariety_base.2
  have hZv : Mori.IsVariety ℂ sZ := hF.isNormalVariety_base.1
  have hYq := hltm.isQuasiProjectiveVariety_target
  have hYQ := hltm.isQFactorial_target
  have hYv : Mori.IsVariety ℂ sY := hYq.toIsVariety
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : IsSeparated sZ := hZv.toIsSeparated
  haveI : Z.IsSeparated := .of_hom sZ
  have hX : IsNormalVariety ℂ sX := hF.isNormalVariety
  have hYnv : IsNormalVariety ℂ sY := ⟨hYv, hYn⟩
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX := by
    haveI := hF.isProjectiveVariety
    exact AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hUq : Mori.IsQuasiProjectiveVariety ℂ sZ := by
    haveI := hF.isProjectiveVariety_base
    exact AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sZ
  have hlc := hltm.isLogCanonical
  have hK : K.IsCanonicalDivisor sX n := hlc.2.1
  have hKΔ : IsCartierCombination (Divisor.toRDivisor K + (A.toRDivisor + B)) := hlc.2.2.1
  have hnp := hltm.isNegative
  have hbc := hnp.isBirationalContractionOver
  obtain ⟨θ, hθ⟩ := hbc.isBirational.exists_functionField_ringHom
  obtain ⟨W, p, q, hres, hWl, hWn, pD, qD, h1, h2, h3, h4, -⟩ := hnp.exists_commonResolution
  haveI := hWl
  haveI := hWn
  have hnonpos : RationalMap.IsNonPositive sX sY π πY μ
      (Divisor.toRDivisor K + (A.toRDivisor + B)) :=
    ⟨hbc, W, p, q, hres, hWl, hWn, pD, qD, h1, h2, h3, h4⟩
  have hwlc : RationalMap.IsWeakLogCanonicalModel sX sY π πY n K (A.toRDivisor + B) μ :=
    ⟨hlc, hYq, hnonpos, hltm.isRelativelyNef⟩
  have hlogpair : IsLogPair sX (A.toRDivisor + B) :=
    ⟨hlc.1.isNormalVariety, DivisorWithCoeffs.isEffective_iff_nonneg.2
      (fun P => (hlc.1.isBoundary P).1), n, K, hK, hKΔ⟩
  have hineq := (RationalMap.IsBirationalContractionOver.isNegative_iff_forall_isLogDiscrepancy_lt
    hXq hYnv hYq hUq hF.comp_eq hcomp hbc hK hlogpair hKΔ hltm.isRelativelyNef θ hθ).1 hnp
  have hA0 : 0 ≤ A.toRDivisor := by
    intro P
    have h1 : (0 : ℝ) ≤ ((A P : ℚ) : ℝ) := by exact_mod_cast hF.nonneg_A P
    exact h1
  have hBV : B ∈ Finsupp.supported ℝ ℝ
      (↑(A.toRDivisor + B).support : Set (Mori.PrimeDivisor X)) := by
    rw [Finsupp.mem_supported]
    intro P hP
    have hP' : B P ≠ 0 := Finsupp.mem_support_iff.mp hP
    have hpos : 0 < B P := lt_of_le_of_ne (hF.nonneg_B P) (Ne.symm hP')
    have h3 : 0 < (A.toRDivisor + B) P := by
      have := hA0 P
      simp only [Finsupp.add_apply]
      have h5 : (0 : ℝ) ≤ A.toRDivisor P := this
      linarith
    exact Finset.mem_coe.2 (Finsupp.mem_support_iff.2 h3.ne')
  let 𝒦 : AffineSubspace ℝ (RDivisor X) := AffineSubspace.mk' (A.toRDivisor + B)
    (Finsupp.supported ℝ ℝ (↑(A.toRDivisor + B).support : Set (Mori.PrimeDivisor X)))
  haveI : FiniteDimensional ℝ 𝒦.direction := by
    rw [AffineSubspace.direction_mk']
    exact Module.Finite.equiv (Finsupp.supportedEquivFinsupp
      (M := ℝ) (R := ℝ) (↑(A.toRDivisor + B).support : Set (Mori.PrimeDivisor X))).symm
  have hΔ𝒦 : A.toRDivisor + B ∈ 𝒦 := AffineSubspace.self_mem_mk' _ _
  obtain ⟨ε, hε, hεprop⟩ := RationalMap.IsBirationalContractionOver.exists_pos_forall_isLogDiscrepancy_lt
    hYQ hbc θ hθ 𝒦 hΔ𝒦 hKΔ hineq
  refine ⟨ε, hε, fun G hG B' hB'V hB'0 hlc' hclose => ?_⟩
  have hsemi : RationalMap.IsSemiampleModel sX sY π πY μ
      (Divisor.toRDivisor K + (A.toRDivisor + B)) := by
    haveI : IsDominant π := RDivisor.IsPseudoEffectiveOver.isDominant hF.isPseudoEffectiveOver
    have hbigX : (A.toRDivisor + B).IsBigOver π := by
      refine RDivisor.isBigOver_of_rLinearlyEquivalentOver_add (A := A.toRDivisor) (B := B) hZv π
        hF.isPseudoEffectiveOver.1 hF.isRelativelyAmple hF.nonneg_B ?_
      exact ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, by simp⟩
    exact RationalMap.IsWeakLogCanonicalModel.isSemiampleModel hF.isProjectiveVariety
      hF.isNormalVariety_base hF.isProjectiveVariety_base hF.comp_eq hcomp
      hF.isKawamataLogTerminal hbigX hwlc
  have hnone := RationalMap.IsSemiampleModel.transformPrimeDivisor_eq_none hX
    hF.isProjectiveVariety hF.isNormalVariety_base hF.isProjectiveVariety_base hF.comp_eq hsemi hG
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hres.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsProper p := hres.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hres.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
  haveI : IsSeparated (X ↘ ⊤_ Scheme) :=
    RationalMap.IsBirationalContractionOver.isSeparated_terminal_ef2 hX
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) :=
    RationalMap.IsBirationalContractionOver.isSeparated_terminal_ef2 hYnv
  haveI : IsSeparated q := IsSeparated.of_comp q (Y ↘ ⊤_ Scheme)
  obtain ⟨h₀, hinv, hcompq⟩ := hres.exists_isInverse_compHom
  have hexc : Mori.RationalMap.IsExceptional μ G :=
    RationalMap.IsBirationalContractionOver.isExceptional_of_transformPrimeDivisor_eq_none_ef2
      hres.isBirationalMorphism_snd.functionFieldMap_bijective hinv hcompq hnone
  have hΞ𝒦 : A.toRDivisor + B' ∈ 𝒦 := by
    rw [AffineSubspace.mem_mk']
    have e : A.toRDivisor + B' -ᵥ (A.toRDivisor + B) = B' - B := by
      rw [vsub_eq_sub]; abel
    rw [e]
    exact Submodule.sub_mem _ hB'V hBV
  have hKΞ : IsCartierCombination (Divisor.toRDivisor K + (A.toRDivisor + B')) := hlc'.2.2.1
  exact RationalMap.IsBirationalContractionOver.mem_stableFixedDivisorOver_of_forall_lt_ef2 hX hXq
    hYnv hYQ hbc hres θ hθ hK hKΞ
    (fun F hF' b b' hb hb' => hεprop _ hΞ𝒦 hclose F hF' b b' hb hb') hexc

end MMP.BCHM
