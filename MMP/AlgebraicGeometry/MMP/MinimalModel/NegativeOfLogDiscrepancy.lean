module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NegativeOfPullbackDifference
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CommonResolutionDifference
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.NonExceptionalLogDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.LogResolution.AntiAmpleCommonResolution
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyExistence
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackDifference

/-!
# Negativity of a birational contraction by log discrepancies

A birational contraction `φ : X ⤏ Y` over `U` of normal quasi-projective varieties, projective over
`U` via `π : X ⟶ U` and `π_Y : Y ⟶ U`, is `(K_X + Δ)`-negative for a log pair `(X, Δ)` if and only
if `a_ℓ(ord_F, X, Δ) < a_ℓ(ord_F, Y, Γ)` for every `φ`-exceptional prime divisor `F` of `X`, where
`Γ = φ_* Δ` and `K_Y + Γ = φ_*(K_X + Δ)` is `ℝ`-Cartier and nef over `U`.

On a common resolution `(W, p, q)` of `φ`, write `E = p^*(K_X + Δ) - q^*(K_Y + Γ)`. The coefficient
of `p_* E` along a prime divisor `P` of `X` is `a_ℓ(ord_P, Y, Γ) - a_ℓ(ord_P, X, Δ)`, and is zero
when `P` is not `φ`-exceptional. The log discrepancy of every `φ`-exceptional prime divisor `F`
strictly increases from `(X, Δ)` to `(Y, Γ)` exactly when `p_* E ≥ 0` and the support of `p_* E`
contains every `φ`-exceptional prime divisor.

## Main results

* `IsBirationalContractionOver.isNegative_iff_forall_isLogDiscrepancy_lt`: `φ` is
  `(K_X + Δ)`-negative if and only if the log discrepancy of every `φ`-exceptional prime divisor
  strictly increases from `(X, Δ)` to `(Y, Γ)`.

## Implementation notes

The varieties are over `ℂ`. The canonical divisor `K_X` of `X` is fixed, with `K_X + Δ`
`ℝ`-Cartier, and `K_Y = φ_* K_X`, so that `K_Y + Γ = φ_*(K_X + Δ)`. Nefness over `U` is
`Flips.IsRelativelyNef`, which includes `ℝ`-Cartierness.

The function fields are identified by a ring map `θ : ℂ(Y) → ℂ(X)` such that `Spec θ`, followed
by the generic point of `Y`, is the restriction of `φ` to the generic point of `X`; through `θ`,
the valuation `ord_F` of `ℂ(X)` gives the valuation `ord_F ∘ θ` of `ℂ(Y)`. The log discrepancy
`Flips.IsLogDiscrepancy` is a predicate on its value, and
`isNegative_iff_forall_isLogDiscrepancy_lt` requires `b < b'` for every value `b` of the log
discrepancy of `ord_F` with respect to `(X, Δ)` and every value `b'` of the log discrepancy of
`ord_F ∘ θ` with respect to `(Y, Γ)`. The log discrepancies `a_ℓ(ord_F, X, Δ)` and
`a_ℓ(ord_F ∘ θ, Y, Γ)` exist and are unique, so the right-hand side of
`isNegative_iff_forall_isLogDiscrepancy_lt` states `a_ℓ(ord_F, X, Δ) < a_ℓ(ord_F ∘ θ, Y, Γ)` for
every `φ`-exceptional prime divisor `F`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 3.6.3
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap.IsBirationalContractionOver

open MMP.Mori MMP.Flips

section Helpers

/-- If a birational morphism `f : X ⟶ Y` onto a normal scheme maps the generic point of a prime
divisor `E` to that of a prime divisor `Q`, then `ord_E`, read in `k(Y)`, is `ord_Q`. -/
private theorem valuationOver_eq_divisorialValuation_iv {X Y : Scheme.{0}} [IsIntegral X]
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
private theorem valuationOver_snd_eq_comap_iv {W X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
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
private theorem transformDivisor_toRDivisor_iv {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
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
      rw [Divisor.toRDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- **The push-forward of a canonical divisor.** For a common resolution `(W, p, q)` of a
birational contraction `φ : X ⤏ Y` of normal varieties, `φ_* K` is a canonical divisor of `Y` for
every canonical divisor `K` of `X`. -/
private theorem isCanonicalDivisor_transformDivisor_iv {X Y W U : Scheme.{0}}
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
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rwa [hss]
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
  have hKWq : KW.IsCanonicalDivisor (q ≫ sY) n := by rwa [hss]
  have hcan := MMP.Fourfold.TerminalChainComparison.Main.isCanonicalDivisor_transformDivisor hY hWq
    hpq.isBirationalMorphism_snd hKY₀ hKWq
  have heq : Mori.RationalMap.transformDivisor φ K =
      Mori.RationalMap.transformDivisor (X := W) q.toRationalMap KW := by
    apply Divisor.toRDivisor_injective
    have h1 := hpq.transformDivisor_snd_eq hX hY hφ (Divisor.toRDivisor KW)
    rw [transformDivisor_toRDivisor_iv, transformDivisor_toRDivisor_iv, hpKW] at h1
    rw [h1, transformDivisor_toRDivisor_iv]
  rw [heq]
  exact hcan

/-- A variety is separated over the terminal scheme. -/
private theorem isSeparated_terminal_of_isVariety_iv {Z : Scheme.{0}} {s : Z ⟶ Spec (.of ℂ)}
    (h : Mori.IsVariety ℂ s) : IsSeparated (Z ↘ ⊤_ Scheme) := by
  have := h
  rw [show (Z ↘ ⊤_ Scheme) = s ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
    Limits.terminal.hom_ext _ _]
  infer_instance

/-- A normal variety is separated over the terminal scheme. -/
private theorem isSeparated_terminal_iv {Z : Scheme.{0}} {s : Z ⟶ Spec (.of ℂ)}
    (h : IsNormalVariety ℂ s) : IsSeparated (Z ↘ ⊤_ Scheme) :=
  isSeparated_terminal_of_isVariety_iv h.1

/-- **The coefficient of the difference of the pull-backs at a strict transform.** Let `(W, p, q)`
be a common resolution of a birational contraction `φ : X ⤏ Y`, `G` a prime divisor of `W` with
`p_* G = F`, and `b`, `b'` the log discrepancies of `ord_F` with respect to `(X, Δ)` and, through
`θ`, to `(Y, φ_* Δ)`. Then the coefficient of `p^*(K + Δ) - q^* φ_*(K + Δ)` along `G` is
`b' - b`. -/
private theorem coeff_sub_eq_iv {X Y U W : Scheme.{0}}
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
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_terminal_iv hX
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  haveI : IsProper (𝟙 W) := inferInstance
  have hid : IsBirationalMorphism (𝟙 W) := isBirationalMorphism_of_isIso _
  haveI : IsDominant (𝟙 W) := inferInstance
  have hGp : p G.genericPoint = F.genericPoint :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p G F).1 hGF
  have hv1 : G.valuationOver p = F.divisorialValuation :=
    valuationOver_eq_divisorialValuation_iv hpq.isBirationalMorphism_fst G F hGp
  obtain ⟨h₀, hinv, hcomp⟩ := hpq.exists_isInverse_compHom
  have hv2 : G.valuationOver q = F.divisorialValuation.comap θ := by
    rw [← hv1]
    exact valuationOver_snd_eq_comap_iv hinv hcomp θ hθ G
  have e1 : G.valuationOver (𝟙 W ≫ p) = G.valuationOver p := by
    refine Valuation.ext fun t => ?_
    simp [Mori.PrimeDivisor.valuationOver_apply]
  have e2 : G.valuationOver (𝟙 W ≫ q) = G.valuationOver q := by
    refine Valuation.ext fun t => ?_
    simp [Mori.PrimeDivisor.valuationOver_apply]
  have hV : IsNormalVariety ℂ (𝟙 W ≫ p ≫ sX) := by rwa [Category.id_comp]
  refine MMP.Mori.IsCommonResolution.coeff_pullback_eq_sub_of_isLogDiscrepancy (h := 𝟙 W) hφ hpq hV
    hid hpD hqD (hpD.isRCartierPullback_id_sub hqD) G (n := n) ?_ ?_
  · rwa [e1, hv1]
  · rwa [e2, hv2]

/-- The local ring at a point lying over the generic point of a prime divisor is isomorphic to the
local ring of the divisor, for a dominant morphism inducing an isomorphism of function fields. -/
private theorem isIso_stalkMap_of_map_eq_genericPoint_iv {X W : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral W] (p : W ⟶ X) [IsDominant p]
    (hp : Function.Bijective (functionFieldMap p)) {w : W} {P : Mori.PrimeDivisor X}
    (hw : p w = P.genericPoint) : IsIso (p.stalkMap w) := by
  haveI : ValuationRing (X.presheaf.stalk P.genericPoint) := by
    haveI := P.isDiscreteValuationRing_localRing
    exact inferInstanceAs (ValuationRing P.localRing)
  haveI : ValuationRing (X.presheaf.stalk (p w)) := by rw [hw]; infer_instance
  exact MMP.Positivity.isIso_stalkMap_of_valuationRing p hp w

/-- For a separated dominant morphism inducing an isomorphism of function fields, at most one
point lies over the generic point of a prime divisor. -/
private theorem eq_of_map_eq_genericPoint_iv {X W : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral W] (p : W ⟶ X) [IsSeparated p]
    [IsDominant p] (hp : Function.Bijective (functionFieldMap p)) {w w' : W}
    {P : Mori.PrimeDivisor X} (hw : p w = P.genericPoint) (hw' : p w' = P.genericPoint) :
    w = w' := by
  haveI := isIso_stalkMap_of_map_eq_genericPoint_iv p hp hw
  haveI := isIso_stalkMap_of_map_eq_genericPoint_iv p hp hw'
  haveI : ValuationRing (X.presheaf.stalk P.genericPoint) := by
    haveI := P.isDiscreteValuationRing_localRing
    exact inferInstanceAs (ValuationRing P.localRing)
  haveI : ValuationRing (X.presheaf.stalk (p w)) := by rw [hw]; infer_instance
  exact MMP.Positivity.eq_of_isIso_stalkMap p hp (hw'.trans hw.symm)

/-- Every representative `g` of an inverse of a birational morphism `p` satisfies
`g ≫ p = ι`. -/
private theorem hom_comp_eq_of_isInverse_iv {X W : Scheme.{0}} [IsIntegral X] [IsIntegral W]
    [IsReduced W] [IsSeparated (X ↘ ⊤_ Scheme)] {p : W ⟶ X} {h : X.RationalMap W}
    (hinv : MMP.Mori.RationalMap.IsInverse p.toRationalMap h) (g : X.PartialMap W)
    (hg : g.toRationalMap = h) : g.hom ≫ p = g.domain.ι := by
  have h1 : (g.compHom p).toRationalMap = (Scheme.Hom.toPartialMap (𝟙 X)).toRationalMap := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg]
    exact hinv.compHom_eq_id
  have h2 := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
    (Scheme.PartialMap.toRationalMap_eq_iff.mp h1)
  exact h2.trans (Category.comp_id _)

/-- **The inverse of a resolution at a prime divisor.** If `p : W ⟶ X` is a proper birational
morphism with inverse `h`, and the prime divisor `G` of `W` lies over the prime divisor `P` of `X`,
then some representative of `h` is defined at the generic point of `P` and sends it to that of
`G`. -/
private theorem exists_partialMap_apply_eq_iv {X W : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral W] [IsSeparated (X ↘ ⊤_ Scheme)]
    {p : W ⟶ X} [IsProper p] [IsDominant p]
    (hp : Function.Bijective (functionFieldMap p)) {h : X.RationalMap W}
    (hinv : MMP.Mori.RationalMap.IsInverse p.toRationalMap h) {P : Mori.PrimeDivisor X}
    {G : Mori.PrimeDivisor W} (hG : p G.genericPoint = P.genericPoint) :
    ∃ g : X.PartialMap W, g.toRationalMap = h ∧
      ∃ hP : P.genericPoint ∈ g.domain, g.hom ⟨P.genericPoint, hP⟩ = G.genericPoint := by
  have hdom : P.genericPoint ∈ h.domain :=
    MMP.Flips.RationalMap.mem_domain_of_coheight_le_one (𝟙 X) p h
      hinv.compHom_eq_id P.coheight_genericPoint.le
  obtain ⟨g, hgP, hg⟩ := RationalMap.definedAt_iff.mp hdom
  have hgp := hom_comp_eq_of_isInverse_iv hinv g hg
  have hw : p (g.hom ⟨P.genericPoint, hgP⟩) = P.genericPoint := by
    change (g.hom ≫ p) ⟨P.genericPoint, hgP⟩ = _
    rw [hgp]; rfl
  exact ⟨g, hg, hgP, eq_of_map_eq_genericPoint_iv p hp hw hG⟩

/-- A prime divisor is `φ`-exceptional iff the image of its generic point has coheight at least
two. -/
private theorem isExceptional_iff_coheight_iv {X Y : Scheme.{0}} [IrreducibleSpace X]
    [IsReduced X] [Y.IsSeparated] {φ : X.RationalMap Y} (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = φ) (P : Mori.PrimeDivisor X) (hP : P.genericPoint ∈ g'.domain) :
    Mori.RationalMap.IsExceptional φ P ↔ 2 ≤ Order.coheight (g'.hom ⟨P.genericPoint, hP⟩) := by
  have hdef : Mori.RationalMap.DefinedAt φ P.genericPoint :=
    Scheme.RationalMap.mem_domain.mpr ⟨g', hP, hg'⟩
  rw [Mori.RationalMap.isExceptional_iff]
  have hc := MMP.Flips.coe_transform_eq_closure_singleton g' hg' P hP
  constructor
  · intro H
    exact (MMP.Flips.le_closedsCodimension_iff_le_coheight.mp (H hdef)) _
      (by rw [hc]; exact subset_closure rfl)
  · intro H _
    refine MMP.Flips.le_closedsCodimension_iff_le_coheight.mpr fun x hx => ?_
    rw [hc] at hx
    exact H.trans (Order.coheight_anti (specializes_iff_mem_closure.mpr hx))

/-- A birational morphism of normal varieties does not send the generic point of a prime divisor
to the generic point of the target. -/
private theorem coheight_apply_ne_zero_iv {W Y : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] {q : W ⟶ Y} [IsDominant q]
    (hq : Function.Bijective (functionFieldMap q)) (G : Mori.PrimeDivisor W) :
    Order.coheight (q G.genericPoint) ≠ 0 := by
  intro h0
  have hmax : IsMax (q G.genericPoint) := Order.coheight_eq_zero.mp h0
  have hgy : q G.genericPoint = genericPoint Y :=
    (Specializes.antisymm (hmax (genericPoint_specializes _)) (genericPoint_specializes _)).eq
  haveI : ValuationRing (Y.presheaf.stalk (q G.genericPoint)) := by
    rw [hgy]
    change ValuationRing Y.functionField
    infer_instance
  haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing q hq G.genericPoint
  have h1 := ringKrullDim_eq_of_ringEquiv
    (asIso (q.stalkMap G.genericPoint)).commRingCatIsoToRingEquiv
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, G.coheight_genericPoint,
    h0] at h1
  have h2 : (0 : ℕ∞) = 1 := by exact_mod_cast h1
  exact absurd h2 (by norm_num)

/-- **A non-exceptional prime divisor has a transform.** Let `(W, p, q)` be a common resolution of
a birational map `φ : X ⤏ Y` of normal varieties, `P` a prime divisor of `X` which is not
`φ`-exceptional and `G` the prime divisor of `W` over it. Then `q` maps the generic point of `G` to
the generic point of a prime divisor `Q` of `Y`, and `φ_* P = Q`. -/
private theorem exists_transformPrimeDivisor_iv {X Y W : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [IsLocallyNoetherian W] [IsNormal W]
    (hX : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY) {φ : X.RationalMap Y}
    {p : W ⟶ X} {q : W ⟶ Y} (hpq : IsCommonResolution sX sY φ p q)
    {P : Mori.PrimeDivisor X} {G : Mori.PrimeDivisor W}
    (hG : p G.genericPoint = P.genericPoint) (hP : ¬ Mori.RationalMap.IsExceptional φ P) :
    ∃ Q : Mori.PrimeDivisor Y, q G.genericPoint = Q.genericPoint ∧
      Mori.RationalMap.transformPrimeDivisor φ P = some Q := by
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_terminal_iv hX
  haveI : Y.IsSeparated := ⟨isSeparated_terminal_iv hY⟩
  obtain ⟨h, hinv, hcomp⟩ := hpq.exists_isInverse_compHom
  obtain ⟨g, hg, hPg, hgG⟩ :=
    exists_partialMap_apply_eq_iv hpq.isBirationalMorphism_fst.functionFieldMap_bijective hinv hG
  set g' : X.PartialMap Y := g.compHom q with hg'def
  have hg' : g'.toRationalMap = φ := by
    rw [← hcomp, hg'def, Scheme.RationalMap.compHom_toRationalMap, hg]
  have hPg' : P.genericPoint ∈ g'.domain := hPg
  have hval : g'.hom ⟨P.genericPoint, hPg'⟩ = q G.genericPoint := by
    rw [← hgG]; rfl
  have h2 : ¬ 2 ≤ Order.coheight (g'.hom ⟨P.genericPoint, hPg'⟩) :=
    fun h' => hP ((isExceptional_iff_coheight_iv g' hg' P hPg').mpr h')
  rw [hval] at h2
  have hle : Order.coheight (q G.genericPoint) ≤ 1 := by
    by_contra hlt
    exact h2 (by simpa [one_add_one_eq_two] using Order.add_one_le_of_lt (not_le.mp hlt))
  have hne := coheight_apply_ne_zero_iv hpq.isBirationalMorphism_snd.functionFieldMap_bijective G
  have h1 : Order.coheight (q G.genericPoint) = 1 :=
    le_antisymm hle (ENat.one_le_iff_ne_zero.mpr hne)
  refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ h1,
    (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ h1).symm, ?_⟩
  exact MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq g' hg' hPg'
    (by rw [hval]; exact AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ h1)

/-- **Existence of the log discrepancies of a strict transform.** Let `(W, p, q)` be a common
resolution of a birational contraction `φ : X ⤏ Y` of normal varieties and `G` a prime divisor of
`W` with `p_* G = F`. Then `ord_F` has a log discrepancy with respect to `(X, Δ)` and, through `θ`,
with respect to `(Y, φ_* Δ)`. -/
private theorem exists_isLogDiscrepancy_iv {X Y U W : Scheme.{0}}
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
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rwa [hss]
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_terminal_iv hX
  have hGp : p G.genericPoint = F.genericPoint :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p G F).1 hGF
  have hv1 : G.valuationOver p = F.divisorialValuation :=
    valuationOver_eq_divisorialValuation_iv hpq.isBirationalMorphism_fst G F hGp
  obtain ⟨h₀, hinv, hcomp⟩ := hpq.exists_isInverse_compHom
  have hv2 : G.valuationOver q = F.divisorialValuation.comap θ := by
    rw [← hv1]
    exact valuationOver_snd_eq_comap_iv hinv hcomp θ hθ G
  let EX : ProperDivisorOver ℂ sX :=
    ⟨⟨W, p, hWp, hpq.isBirationalMorphism_fst, G⟩, inferInstance⟩
  let EY : ProperDivisorOver ℂ sY :=
    ⟨⟨W, q, hWq, hpq.isBirationalMorphism_snd, G⟩, inferInstance⟩
  obtain ⟨b, hb⟩ := MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor
    hX hK hKΔ EX
  obtain ⟨b', hb'⟩ := MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor
    hY (isCanonicalDivisor_transformDivisor_iv hX hY hφ hpq hK) hKΓ EY
  refine ⟨b, b', ?_, ?_⟩
  · rwa [← hv1]
  · rwa [← hv2]

/-- **Log discrepancies of a strict transform and the coefficient of the difference of the
pull-backs.** In the situation of `exists_isLogDiscrepancy_iv`, with `p^*(K + Δ) = pD` and
`q^* φ_*(K + Δ) = qD`, the coefficient of `pD - qD` along `G` is `b' - b`. -/
private theorem exists_coeff_sub_eq_iv {X Y U W : Scheme.{0}}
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
    {pD qD : RDivisor W} (hpD : IsRCartierPullback p (Divisor.toRDivisor K + Δ) pD)
    (hqD : IsRCartierPullback q
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) qD)
    (G : Mori.PrimeDivisor W) (F : Mori.PrimeDivisor X)
    (hGF : Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap G = some F) :
    ∃ b b' : ℝ, IsLogDiscrepancy sX n K Δ F.divisorialValuation b ∧
      IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
        (Mori.RationalMap.transformDivisor φ Δ) (F.divisorialValuation.comap θ) b' ∧
      (pD - qD).coeff G = b' - b := by
  obtain ⟨b, b', hb, hb'⟩ := exists_isLogDiscrepancy_iv hX hY hφ hpq θ hθ hK hKΔ hKΓ G F hGF
  exact ⟨b, b', hb, hb', coeff_sub_eq_iv hX hφ hpq θ hθ hpD hqD G F hGF hb hb'⟩

/-- **The coefficient at a non-exceptional divisor vanishes.** In the situation of
`exists_coeff_sub_eq_iv`, if `P` is not `φ`-exceptional, the coefficient of `pD - qD` along a prime
divisor `G` of `W` over `P` is zero. -/
private theorem coeff_sub_eq_zero_of_not_isExceptional_iv {X Y U W : Scheme.{0}}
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
    {pD qD : RDivisor W} (hpD : IsRCartierPullback p (Divisor.toRDivisor K + Δ) pD)
    (hqD : IsRCartierPullback q
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) qD)
    (G : Mori.PrimeDivisor W) (P : Mori.PrimeDivisor X)
    (hGP : Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap G = some P)
    (hP : ¬ Mori.RationalMap.IsExceptional φ P) : (pD - qD).coeff G = 0 := by
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_terminal_iv hX
  have hGp : p G.genericPoint = P.genericPoint :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p G P).1 hGP
  obtain ⟨Q, hqG, hPQ⟩ := exists_transformPrimeDivisor_iv hX hY hpq hGp hP
  obtain ⟨b, b', hb, hb', key⟩ :=
    exists_coeff_sub_eq_iv hX hY hφ hpq θ hθ hK hKΔ hKΓ hpD hqD G P hGP
  have hKY := isCanonicalDivisor_transformDivisor_iv hX hY hφ hpq hK
  obtain ⟨h₀, hinv, hcomp⟩ := hpq.exists_isInverse_compHom
  have hv1 : G.valuationOver p = P.divisorialValuation :=
    valuationOver_eq_divisorialValuation_iv hpq.isBirationalMorphism_fst G P hGp
  have hv2 : G.valuationOver q = P.divisorialValuation.comap θ := by
    rw [← hv1]
    exact valuationOver_snd_eq_comap_iv hinv hcomp θ hθ G
  have hv3 : G.valuationOver q = Q.divisorialValuation :=
    valuationOver_eq_divisorialValuation_iv hpq.isBirationalMorphism_snd G Q hqG
  have hQ : IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
      (Mori.RationalMap.transformDivisor φ Δ) Q.divisorialValuation b' := by
    rwa [← hv3, hv2]
  have hbX := (isLogDiscrepancy_divisorialValuation_iff hφ hX hY hK hKΔ hKY hKΓ hPQ b').1 hQ
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨a', ha', rfl⟩ := hbX
  rw [key, IsDiscrepancy.eq ha ha']
  ring

/-- **Negativity gives increasing log discrepancies.** If `φ` is `(K + Δ)`-negative, then
`b < b'` for the log discrepancies `b`, `b'` of `ord_F` with respect to `(X, Δ)` and, through `θ`,
to `(Y, φ_* Δ)`, for every `φ`-exceptional prime divisor `F` of `X`. -/
private theorem lt_of_isNegative_iv {X Y U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hX : IsNormalVariety ℂ sX) {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y}
    (hφ : IsBirationalContractionOver π πY φ)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (hneg : IsNegative sX sY π πY φ (Divisor.toRDivisor K + Δ))
    {F : Mori.PrimeDivisor X} (hF : Mori.RationalMap.IsExceptional φ F) {b b' : ℝ}
    (hb : IsLogDiscrepancy sX n K Δ F.divisorialValuation b)
    (hb' : IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
      (Mori.RationalMap.transformDivisor φ Δ) (F.divisorialValuation.comap θ) b') :
    b < b' := by
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_terminal_iv hX
  obtain ⟨-, W, p, q, hpq, hWl, hWn, pD, qD, hpD, hqD, hE0, -, hsupp⟩ := hneg
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  obtain ⟨G, hG, -⟩ := MMP.BCHM.existsUnique_transformPrimeDivisor_eq_some hX hWp.1
    hpq.isBirationalMorphism_fst F
  have hpos : (pD - qD).coeff G ≠ 0 := hsupp G F hG hF
  have hnn : 0 ≤ (pD - qD).coeff G := by
    simpa [DivisorWithCoeffs.coeff_apply] using DivisorWithCoeffs.isEffective_iff_nonneg.2 hE0 G
  linarith [coeff_sub_eq_iv hX hφ hpq θ hθ hpD hqD G F hG hb hb', lt_of_le_of_ne hnn hpos.symm]

/-- **Increasing log discrepancies give negativity.** If `b < b'` for the log discrepancies of
`ord_F` with respect to `(X, Δ)` and `(Y, φ_* Δ)` for every `φ`-exceptional prime divisor `F`, then
`φ` is `(K + Δ)`-negative. -/
private theorem isNegative_of_forall_isLogDiscrepancy_lt_iv {X Y U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hX : IsNormalVariety ℂ sX) (hXq : Mori.IsQuasiProjectiveVariety ℂ sX)
    (hY : IsNormalVariety ℂ sY) (hYq : Mori.IsQuasiProjectiveVariety ℂ sY)
    (hUq : Mori.IsQuasiProjectiveVariety ℂ sU)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπs : π ≫ sU = sX) (hπYs : πY ≫ sU = sY)
    {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {Δ : RDivisor X}
    (hKΔ : IsCartierCombination (Divisor.toRDivisor K + Δ))
    (hKΓ : IsCartierCombination (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
      Mori.RationalMap.transformDivisor φ Δ))
    (hKΓ' : IsCartierCombination
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)))
    (hnef : IsRelativelyNef ℂ sY πY
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)))
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    (hlt : ∀ F : Mori.PrimeDivisor X, Mori.RationalMap.IsExceptional φ F →
      ∀ b b' : ℝ, IsLogDiscrepancy sX n K Δ F.divisorialValuation b →
        IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
          (Mori.RationalMap.transformDivisor φ Δ) (F.divisorialValuation.comap θ) b' →
        b < b') :
    IsNegative sX sY π πY φ (Divisor.toRDivisor K + Δ) := by
  classical
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_terminal_iv hX
  haveI := hUq
  obtain ⟨W, p, q, hpq, -, hWl, hWn, hWc, -⟩ :=
    MMP.Mori.RationalMap.IsBirational.exists_isCommonResolution_isRelativelyAmpleCartier_neg sU
      hX hY hφ.isGrothendieckProjective hφ.isGrothendieckProjective_target hπs hπYs
      hφ.isBirational hφ.isOver
  haveI := hWl
  haveI := hWn
  haveI := hWc
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) := isSeparated_terminal_iv hY
  haveI : U.IsSeparated := ⟨isSeparated_terminal_of_isVariety_iv
    ((isQuasiProjectiveVariety_iff ℂ sU).1 hUq).1⟩
  haveI : QuasiCompact sY := hY.1.toQuasiCompact
  obtain ⟨pD, hpD, -⟩ := MMP.Flips.existsUnique_isRCartierPullback p hKΔ
  obtain ⟨qD, hqD, -⟩ := MMP.Flips.existsUnique_isRCartierPullback q hKΓ'
  have hcoeff : ∀ P : Mori.PrimeDivisor X, ∃ G : Mori.PrimeDivisor W,
      Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap G = some P ∧
      (Mori.RationalMap.transformDivisor (X := W) p.toRationalMap (pD - qD)).coeff P =
        (pD - qD).coeff G := by
    intro P
    obtain ⟨G, hGP, hG₀⟩ := MMP.BCHM.existsUnique_transformPrimeDivisor_eq_some hX hWp.1
      hpq.isBirationalMorphism_fst P
    exact ⟨G, hGP, MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hGP hG₀ (pD - qD)⟩
  have hexc : ∀ (P : Mori.PrimeDivisor X) (G : Mori.PrimeDivisor W),
      Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap G = some P →
      Mori.RationalMap.IsExceptional φ P → 0 < (pD - qD).coeff G := by
    intro P G hGP hP
    obtain ⟨b, b', hb, hb', key⟩ :=
      exists_coeff_sub_eq_iv hX hY hφ hpq θ hθ hK hKΔ hKΓ hpD hqD G P hGP
    rw [key]
    exact sub_pos.2 (hlt P hP b b' hb hb')
  refine isNegative_of_transformDivisor_nonneg hX hY hXq hYq hφ hpq hpD hqD hnef ?_ ?_
  · refine DivisorWithCoeffs.isEffective_iff_nonneg.1 fun P => ?_
    obtain ⟨G, hGP, hc⟩ := hcoeff P
    rw [hc]
    by_cases hP : Mori.RationalMap.IsExceptional φ P
    · exact (hexc P G hGP hP).le
    · rw [coeff_sub_eq_zero_of_not_isExceptional_iv hX hY hφ hpq θ hθ hK hKΔ hKΓ hpD hqD G P hGP
        hP]
  · intro P hP
    obtain ⟨G, hGP, hc⟩ := hcoeff P
    rw [hc]
    exact (hexc P G hGP hP).ne'

end Helpers

/-- **Negativity by log discrepancies.** Let `π : X ⟶ U` and `π_Y : Y ⟶ U` be projective morphisms
of normal quasi-projective varieties over `ℂ`, `φ : X ⤏ Y` a birational contraction over `U`,
`(X, Δ)` a log pair with canonical divisor `K_X` and `Γ = φ_* Δ`, such that
`φ_*(K_X + Δ) = K_Y + Γ` is nef over `U`. Then `φ` is `(K_X + Δ)`-negative if and only if
`a_ℓ(ord_F, X, Δ) < a_ℓ(ord_F, Y, Γ)` for every `φ`-exceptional prime divisor `F` of `X`. -/
@[mmp "lem_bcv_enough_iv"]
public theorem isNegative_iff_forall_isLogDiscrepancy_lt
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hXq : Mori.IsQuasiProjectiveVariety ℂ sX) (hY : IsNormalVariety ℂ sY)
    (hYq : Mori.IsQuasiProjectiveVariety ℂ sY) (hUq : Mori.IsQuasiProjectiveVariety ℂ sU)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπs : π ≫ sU = sX) (hπYs : πY ≫ sU = sY)
    {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {Δ : RDivisor X}
    (hΔ : IsLogPair sX Δ) (hKΔ : IsCartierCombination (Divisor.toRDivisor K + Δ))
    (hnef : IsRelativelyNef ℂ sY πY
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)))
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField) :
    IsNegative sX sY π πY φ (Divisor.toRDivisor K + Δ) ↔
      ∀ F : Mori.PrimeDivisor X, Mori.RationalMap.IsExceptional φ F →
        ∀ b b' : ℝ, IsLogDiscrepancy sX n K Δ F.divisorialValuation b →
          IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
            (Mori.RationalMap.transformDivisor φ Δ) (F.divisorialValuation.comap θ) b' →
          b < b' := by
  have hX : IsNormalVariety ℂ sX := ⟨((isQuasiProjectiveVariety_iff ℂ sX).1 hXq).1, inferInstance⟩
  have hKΓ : IsCartierCombination (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
      Mori.RationalMap.transformDivisor φ Δ) := by
    obtain ⟨m, r, L, hL, hD, -⟩ := hnef
    refine ⟨m, r, L, hL, ?_⟩
    rwa [map_add, transformDivisor_toRDivisor_iv] at hD
  have hKΓ' : IsCartierCombination
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) := by
    obtain ⟨m, r, L, hL, hD, -⟩ := hnef
    exact ⟨m, r, L, hL, hD⟩
  exact ⟨fun hneg _ hF _ _ hb hb' => lt_of_isNegative_iv hX hφ θ hθ hneg hF hb hb',
    isNegative_of_forall_isLogDiscrepancy_lt_iv hX hXq hY hYq hUq hπs hπYs hφ hK hKΔ hKΓ hKΓ' hnef
      θ hθ⟩

end MMP.BCHM.RationalMap.IsBirationalContractionOver
