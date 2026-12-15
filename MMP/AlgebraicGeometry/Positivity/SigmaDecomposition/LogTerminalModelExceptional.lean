module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.MMP.Contraction.NegativeContraction
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NegativePart
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NefPullbackExceptional
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderPullback
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderPrimeDivisor
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution
public import MMP.AlgebraicGeometry.Divisor.ExceptionalPushforward
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Resolution.SncPreservingLogResolution
public import MMP.AlgebraicGeometry.Resolution.Surface.ExceptionalLocus
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary
import all MMP.AlgebraicGeometry.Singularities.CrepantBoundary

/-!
# Exceptional divisors of a negative birational contraction and numerical orders

Let `X` be a smooth projective variety over `ℂ`, `D` a pseudo-effective `ℝ`-divisor on `X` and
`φ : X ⤏ Y` a `D`-negative birational contraction onto a `ℚ`-factorial normal projective variety
`Y` such that the push-forward `φ_* D` is nef. Then a prime divisor `P` of `X` is `φ`-exceptional
if and only if the numerical order `σ_P(D)` of `D` along `P` is positive.

Since `φ` is `D`-negative (`BCHM.RationalMap.IsNegative`), there are a normal variety `W` and
projective birational morphisms `p : W ⟶ X` and `q : W ⟶ Y` forming a common resolution of `φ`
(`Mori.IsCommonResolution`) and pull-backs `p^* D` of `D` and `q^* φ_* D` of `φ_* D` such that
`E = p^* D - q^* φ_* D` is effective, every prime divisor of `W` with nonzero coefficient in `E`
is exceptional over `Y` for `q`, and `E` has nonzero coefficient along every prime divisor of `W`
whose push-forward along `p` is a `φ`-exceptional prime divisor of `X`. As `q^* φ_* D` is nef and
every component of `E` is `q`-exceptional, the pull-back of `E` to a smooth resolution `W'` of `W`
is Nakayama's negative part (`Mori.RDivisor.IsSigmaNegativePart`) of the pull-back of `D` to `W'`,
the divisor whose coefficient along each prime divisor of `W'` is the numerical order of the
pull-back of `D` along it. Hence, if `G` is the prime divisor of `W` whose push-forward along `p`
is `P`, then `σ_P(D)` is the coefficient of `E` along `G`.

## Main results

* `BCHM.RationalMap.IsNegative.isExceptional_iff_sigma_pos`: if `φ` is `D`-negative with `φ_* D`
  nef, then `P` is `φ`-exceptional if and only if `σ_P(D) > 0`.

## Implementation notes

All schemes lie in universe `0`, and `X` and `Y` are varieties over `ℂ` with structure morphisms
`sX : X ⟶ Spec ℂ` and `sY : Y ⟶ Spec ℂ`, over which `φ` is a birational contraction. The
projectivity of `X` and `Y` is part of `BCHM.RationalMap.IsNegative` (through
`BCHM.RationalMap.IsBirationalContractionOver`), and that of `X` also of
`Mori.RDivisor.IsPseudoEffectiveOver`. The normality of `Y` is part of `Fourfold.IsQFactorial`.
Nefness of `φ_* D` is `Flips.IsRelativelyNef` over `sY`, which also records that `φ_* D` is
`ℝ`-Cartier. The numerical order `σ_P(D) ∈ [0, +∞]` is `Mori.DivisorOver.sigma` along
`Mori.DivisorOver.ofPrimeDivisor` of `P`, which regards `P` as a divisor over `X`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [N. Nakayama, *Zariski-decomposition and abundance*][Nakayama2004], III.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Helpers

/-- The coefficient of a pull-back along a morphism that is an isomorphism at the generic point of
a prime divisor. -/
private theorem coeff_eq_of_isRCartierPullback_aux {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X} (E : Mori.PrimeDivisor Y)
    (P : Mori.PrimeDivisor X) (heq : f E.genericPoint = P.genericPoint)
    [IsIso (f.stalkMap E.genericPoint)] {D : RDivisor X} {G : RDivisor Y}
    (h : IsRCartierPullback f D G) : G.coeff E = D.coeff P := by
  obtain ⟨m, r, L, L', hL, rfl, hpb, rfl⟩ := h
  rw [MMP.Fourfold.coeff_sum_smul_toRDivisor, MMP.Fourfold.coeff_sum_smul_toRDivisor]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hB, hp⟩ := hpb j
  rw [MMP.Positivity.coeff_eq_of_isPullback E P heq (hL j) hp]

/-- A divisor with a pull-back is an `ℝ`-Cartier combination. -/
private theorem isCartierCombination_of_isRCartierPullback_aux {X Y : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X}
    {D : RDivisor X} {G : RDivisor Y} (h : IsRCartierPullback f D G) : IsCartierCombination D := by
  obtain ⟨m, r, L, L', hL, hD, -, -⟩ := h
  exact ⟨m, r, L, hL, by rw [hD]; simp only [toRDivisor_eq_mapCoeffs]⟩

/-- The numerical order along a divisor over `X` depends only on its orders. -/
private theorem sigma_eq_of_ord_eq {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] (E₁ E₂ : DivisorOver ℂ sX)
    (h : ∀ D : RDivisor X, E₁.ord D = E₂.ord D) (D : RDivisor X) :
    E₁.sigma D = E₂.sigma D := by
  unfold DivisorOver.sigma DivisorOver.asymptoticOrder
  simp only [h]

/-- The order of `D` along a divisor `E` over `X` is the coefficient along `E.E` of the pull-back
`G` of `D` along `E.f`. -/
private theorem ord_eq_coeff_aux {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [IsNormal X] (E : DivisorOver ℂ sX)
    [IsLocallyNoetherian E.Y] [IsNormal E.Y]
    {D : RDivisor X} {G : RDivisor E.Y} (hG : IsRCartierPullback E.f D G) :
    E.ord D = G.coeff E.E := by
  classical
  haveI := E.isIntegral
  haveI := E.isDominant
  haveI : CompactSpace E.Y := by
    haveI := E.isNormalVariety.1.toLocallyOfFiniteType
    haveI := E.isNormalVariety.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (E.f ≫ sX)
  have h : ∃ G : RDivisor E.Y, IsRCartierPullback E.f D G := ⟨G, hG⟩
  unfold DivisorOver.ord
  rw [dif_pos h, IsRCartierPullback.eq E.f h.choose_spec hG]

private theorem ord_eq_zero_aux {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [IsNormal X] (E : DivisorOver ℂ sX)
    [IsLocallyNoetherian E.Y] [IsNormal E.Y]
    {D : RDivisor X} (h : ¬ ∃ G : RDivisor E.Y, IsRCartierPullback E.f D G) :
    E.ord D = 0 := by
  classical
  unfold DivisorOver.ord
  rw [dif_neg h]

/-- The order of `D` along the divisor over `X` obtained by composing `ofPrimeDivisor G'` with `p'`
agrees with its order along `ofPrimeDivisor P`, provided the pull-back along `p'` of every divisor
of `X` has the same coefficient along `G'` as that divisor along `P`. -/
private theorem ord_compDivisorOver_ofPrimeDivisor_aux {X W' : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian W'] [IsNormal W'] (hX : IsNormalVariety ℂ sX) {p' : W' ⟶ X}
    (hW' : IsNormalVariety ℂ (p' ≫ sX)) (hb : IsBirationalMorphism p') (G' : Mori.PrimeDivisor W')
    (P : Mori.PrimeDivisor X)
    (hcoeff : ∀ {D : RDivisor X} {H : RDivisor W'}, IsRCartierPullback p' D H →
      H.coeff G' = D.coeff P) (D : RDivisor X) :
    (IsPair.compDivisorOver p' hW' hb (DivisorOver.ofPrimeDivisor ℂ hW' G')).ord D =
      (DivisorOver.ofPrimeDivisor ℂ hX P).ord D := by
  haveI : IsIntegral W' := hW'.1.toIsIntegral
  haveI : IsDominant p' := hb.isDominant
  haveI : CompactSpace W' := by
    haveI := hW'.1.toLocallyOfFiniteType
    haveI := hW'.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (p' ≫ sX)
  set E1 := IsPair.compDivisorOver p' hW' hb (DivisorOver.ofPrimeDivisor ℂ hW' G') with hE1
  set E2 := DivisorOver.ofPrimeDivisor ℂ hX P with hE2
  haveI : IsLocallyNoetherian E1.Y := E1.isLocallyNoetherian
  haveI : IsNormal E1.Y := E1.isNormal
  haveI : IsLocallyNoetherian E2.Y := E2.isLocallyNoetherian
  haveI : IsNormal E2.Y := E2.isNormal
  by_cases hex : ∃ H : RDivisor W', IsRCartierPullback p' D H
  · obtain ⟨H, hH⟩ := hex
    have hCC := isCartierCombination_of_isRCartierPullback_aux hH
    rw [hE2, DivisorOver.ord_ofPrimeDivisor hX P hCC]
    have h1 : IsRCartierPullback E1.f D H := by
      change IsRCartierPullback (𝟙 W' ≫ p') D H
      rwa [Category.id_comp]
    rw [ord_eq_coeff_aux E1 h1]
    exact hcoeff hH
  · have hnCC : ¬ IsCartierCombination D := fun hCC =>
      hex ⟨_, (existsUnique_isRCartierPullback p' hCC).exists.choose_spec⟩
    rw [ord_eq_zero_aux E1, ord_eq_zero_aux E2]
    · rintro ⟨G, hG⟩
      exact hnCC (isCartierCombination_of_isRCartierPullback_aux hG)
    · rintro ⟨G, hG⟩
      refine hex ⟨G, ?_⟩
      change IsRCartierPullback (𝟙 W' ≫ p') D G at hG
      rwa [Category.id_comp] at hG

/-- A prime divisor of `W'` along which the pull-back `E'` of `E` is nonzero is exceptional for
`r ≫ q` if every component of `E` is exceptional for `q`. -/
private theorem isExceptionalPrimeDivisor_comp_aux {W' W Y : Scheme.{0}}
    {sY : Y ⟶ Spec (.of ℂ)} (hY : IsNormalVariety ℂ sY) {q : W ⟶ Y}
    (hW : IsNormalVariety ℂ (q ≫ sY)) [IsProper q] (hqb : IsBirationalMorphism q)
    {r : W' ⟶ W} (hW' : IsNormalVariety ℂ (r ≫ q ≫ sY)) [IsProper r]
    (hrb : IsBirationalMorphism r) [IsLocallyNoetherian W] [IsNormal W]
    [IsLocallyNoetherian W'] [IsNormal W'] {E : RDivisor W} {E' : RDivisor W'}
    (hEE : IsRCartierPullback r E E')
    (hexc : ∀ G : Mori.PrimeDivisor W, E.coeff G ≠ 0 → IsExceptionalPrimeDivisor sY q G)
    (Γ : Mori.PrimeDivisor W') (hΓ : E'.coeff Γ ≠ 0) :
    IsExceptionalPrimeDivisor sY (r ≫ q) Γ := by
  have hW'' : IsNormalVariety ℂ ((r ≫ q) ≫ sY) := by rw [Category.assoc]; exact hW'
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsIntegral W' := hW'.1.toIsIntegral
  haveI : IsProper (r ≫ q) := inferInstance
  have hrqb : IsBirationalMorphism (r ≫ q) := MMP.Mori.IsPair.isBirationalMorphism_comp hrb hqb
  rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hY hW''
    hrqb]
  by_contra hlt
  push Not at hlt
  have hYv : AlgebraicGeometry.IsVariety ℂ sY := hY.1
  have hWv : AlgebraicGeometry.IsVariety ℂ (q ≫ sY) := hW.1
  have hW'v : AlgebraicGeometry.IsVariety ℂ (r ≫ q ≫ sY) := hW'.1
  have hdq : topologicalKrullDim W = topologicalKrullDim Y :=
    (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sY (q ≫ sY) hqb).symm
  have hdr : topologicalKrullDim W' = topologicalKrullDim W :=
    (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism (q ≫ sY) (r ≫ q ≫ sY)
      hrb).symm
  have h1 : Order.coheight Γ.genericPoint ≤ Order.coheight (r Γ.genericPoint) :=
    MMP.Flips.coheight_le_coheight_map (q ≫ sY) (r ≫ q ≫ sY) hWv hW'v r rfl hdr _
  have h2 : Order.coheight (r Γ.genericPoint) ≤ Order.coheight (q (r Γ.genericPoint)) :=
    MMP.Flips.coheight_le_coheight_map sY (q ≫ sY) hYv hWv q rfl hdq _
  have hlt' : Order.coheight (q (r Γ.genericPoint)) < 2 := hlt
  have hc1 : Order.coheight Γ.genericPoint = 1 := Γ.coheight_genericPoint
  have hco : Order.coheight (r Γ.genericPoint) = 1 := by
    refine le_antisymm ?_ (hc1 ▸ h1)
    have h3 := h2.trans_lt hlt'
    exact Order.le_of_lt_add_one (by rw [one_add_one_eq_two]; exact h3)
  set G := AlgebraicGeometry.PrimeDivisor.ofCoheightOne (r Γ.genericPoint) hco with hG
  have hGw : r Γ.genericPoint = G.genericPoint :=
    (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hco).symm
  haveI := Mori.PrimeDivisor.isDiscreteValuationRing_localRing G
  haveI : ValuationRing (W.presheaf.stalk (r Γ.genericPoint)) := by rw [hGw]; infer_instance
  haveI : IsDominant r := hrb.isDominant
  haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing r hrb.functionFieldMap_bijective
    Γ.genericPoint
  have hcoef : E'.coeff Γ = E.coeff G := coeff_eq_of_isRCartierPullback_aux Γ G hGw hEE
  have hexG := hexc G (hcoef ▸ hΓ)
  have := (Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hY
    hW hqb G).mp hexG
  have h5 : 2 ≤ Order.coheight (q (r Γ.genericPoint)) := by rw [hGw]; exact this
  exact absurd hlt' (not_lt.mpr h5)

/-- The pull-back of an `ℝ`-Cartier divisor is an `ℝ`-Cartier combination. -/
private theorem isCartierCombination_of_isRCartierPullback_right_aux {X Y : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X}
    {D : RDivisor X} {G : RDivisor Y} (h : IsRCartierPullback f D G) : IsCartierCombination G := by
  obtain ⟨m, r, L, L', hL, -, hpb, hG⟩ := h
  exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hL j), hG⟩

/-- A prime divisor exceptional over `Y` for `q` has no strict transform under `q`. -/
private theorem transformPrimeDivisor_eq_none_of_isExceptionalPrimeDivisor_aux {W Y : Scheme.{0}}
    [IsReduced W] (sY : Y ⟶ Spec (.of ℂ)) [IsIntegral Y] [CompactSpace Y]
    [LocallyOfFiniteType sY] [IsSeparated (Y ↘ ⊤_ Scheme)] (q : W ⟶ Y) {Q : Mori.PrimeDivisor W}
    (h : IsExceptionalPrimeDivisor sY q Q) :
    Mori.RationalMap.transformPrimeDivisor (X := W) q.toRationalMap Q = none := by
  rcases hq : Mori.RationalMap.transformPrimeDivisor (X := W) q.toRationalMap Q with _ | F
  · rfl
  · exact (Helpers_lem_voc_sections_non_positive.false_of_isExceptionalPrimeDivisor sY
      ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff q Q F).1 hq) h).elim

/-- Every representative `g` of an inverse of a birational morphism `p` satisfies
`g ≫ p = ι`. -/
private theorem hom_comp_eq_of_isInverse_aux {X W : Scheme.{0}} [IsIntegral W] [IsIntegral X]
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
private theorem isExceptional_of_transformPrimeDivisor_eq_none_aux {X Y W : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral W] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [IsSeparated (X ↘ ⊤_ Scheme)]
    [IsSeparated (Y ↘ ⊤_ Scheme)]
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
  have hgp := hom_comp_eq_of_isInverse_aux hinv g hg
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
    rw [MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq (g.compHom q) hrep hgG
      (E := AlgebraicGeometry.PrimeDivisor.ofCoheightOne y h1) (hF.trans hy'.symm)] at hG
    exact Option.some_ne_none _ hG

/-- **The numerical order along a prime divisor, through a model.** Let `p : W ⟶ X` and `q : W ⟶ Y`
be projective birational morphisms with `q ≫ sY = p ≫ sX`, `Y` projective and `ℚ`-factorial, `M` a
nef `ℝ`-divisor on `Y`, and `pD`, `qD'` pull-backs of `D` and `M` such that `E = pD - qD'` is
effective with every component exceptional for `q`. If `G` is a prime divisor of `W` such that
`p` maps its generic point to that of a prime divisor `P` of `X` and is a local isomorphism there,
then `σ_P(D)` is the coefficient of `E` along `G`. -/
private theorem sigma_eq_ofReal_coeff_aux {X Y W : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {sY : Y ⟶ Spec (.of ℂ)} [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    (hY : Fourfold.IsQFactorial sY) (hYP : IsGrothendieckProjective sY) {D : RDivisor X}
    (hD : D.IsPseudoEffectiveOver sX) {M : RDivisor Y} (hnef : IsRelativelyNef ℂ sY sY M)
    {p : W ⟶ X} {q : W ⟶ Y} [IsLocallyNoetherian W] [IsNormal W]
    (hWp : IsNormalVariety ℂ (p ≫ sX)) (hpb : IsBirationalMorphism p)
    (hqb : IsBirationalMorphism q) (hpP : IsGrothendieckProjective p)
    (hqP : IsGrothendieckProjective q) (hss : q ≫ sY = p ≫ sX) {pD qD' : RDivisor W}
    (hpD : IsRCartierPullback p D pD) (hqD' : IsRCartierPullback q M qD') (hle : 0 ≤ pD - qD')
    (hexc : ∀ G : Mori.PrimeDivisor W, (pD - qD').coeff G ≠ 0 → IsExceptionalPrimeDivisor sY q G)
    (P : Mori.PrimeDivisor X) (G : Mori.PrimeDivisor W) (hGP : p G.genericPoint = P.genericPoint)
    [IsIso (p.stalkMap G.genericPoint)] :
    (DivisorOver.ofPrimeDivisor ℂ (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ sX) P).sigma
        D = ENNReal.ofReal ((pD - qD').coeff G) := by
  classical
  have hXv : IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hYv : IsNormalVariety ℂ sY := hY.1
  haveI : IsIntegral X := hXv.1.toIsIntegral
  haveI : IsIntegral Y := hYv.1.toIsIntegral
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : AlgebraicGeometry.IsVariety ℂ sY := hYv.1
  haveI : IsDominant p := hpb.isDominant
  haveI : IsDominant q := hqb.isDominant
  haveI : IsProper p := hpP.isProper
  haveI : IsProper q := hqP.isProper
  haveI : CompactSpace W := by
    haveI := hWp.1.toLocallyOfFiniteType
    haveI := hWp.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hss]; exact hWp
  obtain ⟨W', r, hres, -, -, -⟩ :=
    MMP.Resolution.exists_isLogResolution_isIso_restrict_of_isSNCClosedSubset (p ≫ sX) hWp ∅
  have hrP : IsProjective r := hres.isProjective
  haveI : IsProper r := hrP.isProper
  have hrb : IsBirationalMorphism r := hres.isBirationalMorphism
  have hsmooth : IsSmoothResolution (p ≫ sX) r :=
    ⟨inferInstance, hrb, hres.isSmoothScheme⟩
  haveI : IsNormal W' := hsmooth.isNormal
  haveI : IsIntegral W' := hsmooth.isIntegral
  haveI : IsDominant r := hrb.isDominant
  have hW'v : AlgebraicGeometry.IsVariety ℂ ((r ≫ p) ≫ sX) := by
    rw [Category.assoc]; exact hres.isVariety_source
  have hW'sm : IsSmoothScheme ((r ≫ p) ≫ sX) := by
    rw [Category.assoc]; exact hres.isSmoothScheme
  haveI : IsSmoothVariety ℂ ((r ≫ p) ≫ sX) :=
    (MMP.Mori.isSmoothVariety_iff_isSmoothScheme _).2 ⟨hW'v, hW'sm⟩
  haveI : IsLocallyNoetherian W' := LocallyOfFiniteType.isLocallyNoetherian ((r ≫ p) ≫ sX)
  haveI : CompactSpace W' := QuasiCompact.compactSpace_of_compactSpace ((r ≫ p) ≫ sX)
  have hW'n : IsNormalVariety ℂ ((r ≫ p) ≫ sX) := ⟨inferInstance, inferInstance⟩
  have hW'p : IsNormalVariety ℂ (r ≫ p ≫ sX) := by rw [← Category.assoc]; exact hW'n
  have hW'q : IsNormalVariety ℂ (r ≫ q ≫ sY) := by rw [hss]; exact hW'p
  have hp'b : IsBirationalMorphism (r ≫ p) := IsPair.isBirationalMorphism_comp hrb hpb
  have hq'b : IsBirationalMorphism (r ≫ q) := IsPair.isBirationalMorphism_comp hrb hqb
  have hs' : (r ≫ q) ≫ sY = (r ≫ p) ≫ sX := by rw [Category.assoc, hss, Category.assoc]
  have hp'P : IsGrothendieckProjective ((r ≫ p) ≫ sX) :=
    MMP.isProjective_comp (MMP.isProjective_comp hrP hpP) hD.1
  obtain ⟨pD', hpD', -⟩ :=
    existsUnique_isRCartierPullback r (isCartierCombination_of_isRCartierPullback_right_aux hpD)
  obtain ⟨qD'', hqD'', -⟩ :=
    existsUnique_isRCartierPullback r (isCartierCombination_of_isRCartierPullback_right_aux hqD')
  have hp'D : IsRCartierPullback (r ≫ p) D pD' := (IsRCartierPullback.comp_iff hpD).2 hpD'
  have hq'M : IsRCartierPullback (r ≫ q) M qD'' := (IsRCartierPullback.comp_iff hqD').2 hqD''
  have hEE : IsRCartierPullback r (pD - qD') (pD' - qD'') := by
    have h := IsRCartierPullback.smul_add_smul hpD' hqD'' 1 (-1)
    have e1 : (1 : ℝ) • pD + (-1 : ℝ) • qD' = pD - qD' := by simp [sub_eq_add_neg]
    have e2 : (1 : ℝ) • pD' + (-1 : ℝ) • qD'' = pD' - qD'' := by simp [sub_eq_add_neg]
    rwa [e1, e2] at h
  have hE'nn : 0 ≤ pD' - qD'' := by
    obtain ⟨m, r₀, L, L', hL, hE, hpb₀, hG₀⟩ := id hEE
    exact (MMP.Fourfold.isEffective_of_isRCartierPullback r
      ⟨m, r₀, L, hL, fun Γ => by rw [hE, MMP.Fourfold.coeff_sum_smul_toRDivisor]⟩ hle).2 _ hEE
  have hqE : MMP.Mori.RationalMap.transformDivisor (X := W') (r ≫ q).toRationalMap
      (pD' - qD'') = 0 :=
    MMP.Flips.transformDivisor_eq_zero_of_forall_isExceptionalPrimeDivisor hYv
      (E := pD' - qD'') fun Γ hΓ => by
        by_contra hne
        exact hΓ (isExceptionalPrimeDivisor_comp_aux hYv hWq hqb hW'q hrb hEE hexc Γ hne)
  have hN := MMP.Mori.RDivisor.isSigmaNegativePart_add_of_isRCartierPullback hp'P hYP hY hq'b hs'
    hnef hq'M hE'nn hqE
  obtain ⟨G', hG'w, hG'iso, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hWp hW'p hrb G
  haveI := hG'iso
  have hcoeffE : (pD' - qD'').coeff G' = (pD - qD').coeff G :=
    coeff_eq_of_isRCartierPullback_aux G' G hG'w hEE
  have hcoeff : ∀ {D₀ : RDivisor X} {H : RDivisor W'}, IsRCartierPullback (r ≫ p) D₀ H →
      H.coeff G' = D₀.coeff P := by
    intro D₀ H h
    obtain ⟨H0, hH0, -⟩ :=
      existsUnique_isRCartierPullback p (isCartierCombination_of_isRCartierPullback_aux h)
    have h1 := (IsRCartierPullback.comp_iff hH0).1 h
    rw [coeff_eq_of_isRCartierPullback_aux G' G hG'w h1,
      coeff_eq_of_isRCartierPullback_aux G P hGP hH0]
  have h1 := hN.ofReal_coeff G'
  have e : qD'' + (pD' - qD'') = pD' := by abel
  rw [e] at h1
  have h2 := DivisorOver.sigma_of_isRCartierPullback hp'P hp'b hD hp'D
    (DivisorOver.ofPrimeDivisor ℂ hW'n G')
  have h3 := sigma_eq_of_ord_eq
    (IsPair.compDivisorOver (r ≫ p) hW'n hp'b (DivisorOver.ofPrimeDivisor ℂ hW'n G'))
    (DivisorOver.ofPrimeDivisor ℂ hXv P)
    (ord_compDivisorOver_ofPrimeDivisor_aux hXv hW'n hp'b G' P hcoeff) D
  calc (DivisorOver.ofPrimeDivisor ℂ hXv P).sigma D
      = (IsPair.compDivisorOver (r ≫ p) hW'n hp'b
          (DivisorOver.ofPrimeDivisor ℂ hW'n G')).sigma D := h3.symm
    _ = (DivisorOver.ofPrimeDivisor ℂ hW'n G').sigma pD' := h2.symm
    _ = ENNReal.ofReal ((pD - qD').coeff G) := by rw [← hcoeffE]; exact h1.symm

end Helpers

/-- **Exceptional divisors of a negative birational contraction.** Let `X` be a smooth projective
variety over `ℂ`, `D` a pseudo-effective `ℝ`-divisor on `X` and `φ : X ⤏ Y` a `D`-negative
birational contraction onto a `ℚ`-factorial normal projective variety `Y` with `φ_* D` nef. Then a
prime divisor `P` of `X` is `φ`-exceptional if and only if the numerical order `σ_P(D)` of `D`
along `P` is positive. -/
@[mmp "lem_bnv_ltm_exceptional_n_sigma"]
public theorem IsNegative.isExceptional_iff_sigma_pos {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {sY : Y ⟶ Spec (.of ℂ)} [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    (hY : Fourfold.IsQFactorial sY) {D : RDivisor X} (hD : D.IsPseudoEffectiveOver sX)
    {φ : X.RationalMap Y} (hφ : IsNegative sX sY sX sY φ D)
    (hnef : IsRelativelyNef ℂ sY sY (Mori.RationalMap.transformDivisor φ D))
    (P : Mori.PrimeDivisor X) :
    Mori.RationalMap.IsExceptional φ P ↔
      0 < (DivisorOver.ofPrimeDivisor ℂ
        (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ sX) P).sigma D := by
  classical
  have hφbc := hφ.isBirationalContractionOver
  obtain ⟨W, p, q, hpq, hWlN, hWN, pD, qD', hpD, hqD', hle, hexc, hstr⟩ :=
    hφ.exists_commonResolution
  haveI := hWlN
  haveI := hWN
  have hXv : IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hYv : IsNormalVariety ℂ sY := hY.1
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hss]; exact hWp
  haveI : IsIntegral X := hXv.1.toIsIntegral
  haveI : IsIntegral Y := hYv.1.toIsIntegral
  haveI : IsIntegral W := hWp.1.toIsIntegral
  have hpb : IsBirationalMorphism p := hpq.isBirationalMorphism_fst
  have hqb : IsBirationalMorphism q := hpq.isBirationalMorphism_snd
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpb.isDominant
  haveI : IsDominant q := hqb.isDominant
  have hsep : ∀ {Z : Scheme.{0}} {s : Z ⟶ Spec (.of ℂ)}, IsNormalVariety ℂ s →
      IsSeparated (Z ↘ ⊤_ Scheme) := fun {Z s} hZ => by
    have := hZ.1
    rw [show (Z ↘ ⊤_ Scheme) = s ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := hsep hXv
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) := hsep hYv
  obtain ⟨G, hGη, hGiso, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hXv hWp hpb P
  haveI := hGiso
  have hkey := sigma_eq_ofReal_coeff_aux hY hφbc.isGrothendieckProjective_target hD hnef hWp hpb
    hqb hpq.isGrothendieckProjective_fst hpq.isGrothendieckProjective_snd hss hpD hqD' hle hexc P
    G hGη
  rw [hkey, ENNReal.ofReal_pos]
  have hGP : Mori.RationalMap.transformPrimeDivisor p.toRationalMap G = some P :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p G P).2 hGη
  constructor
  · intro hPexc
    exact lt_of_le_of_ne (hle G) (Ne.symm (hstr G P hGP hPexc))
  · intro hpos
    have hGq : IsExceptionalPrimeDivisor sY q G := hexc G (ne_of_gt hpos)
    haveI : IsSeparated q := IsSeparated.of_comp q (Y ↘ ⊤_ Scheme)
    haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
    haveI : LocallyOfFiniteType sY := hYv.1.toLocallyOfFiniteType
    have hqG := transformPrimeDivisor_eq_none_of_isExceptionalPrimeDivisor_aux sY q hGq
    have h1 := Mori.IsCommonResolution.transformDivisor_snd_eq hXv hYv hφbc hpq
      (Finsupp.single G (1 : ℝ))
    rw [Mori.RationalMap.transformDivisor_single_of_eq_none hqG,
      Mori.RationalMap.transformDivisor_single_of_eq_some hGP] at h1
    have hφP : Mori.RationalMap.transformPrimeDivisor φ P = none := by
      rcases hφP : Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
      · rfl
      · rw [Mori.RationalMap.transformDivisor_single_of_eq_some hφP] at h1
        exact absurd h1.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
    obtain ⟨h, hinv, hcomp⟩ := hpq.exists_isInverse_compHom
    exact isExceptional_of_transformPrimeDivisor_eq_none_aux hqb.functionFieldMap_bijective hinv
      hcomp hφP

end MMP.BCHM.RationalMap
