module
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyExistence
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CrepantPullbackInvariance
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreImage
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.SncLcPlace
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.SncLcPlaceComponent
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.SncLcPlaceStratum

/-!
# Non-klt centres are images of strata

Let `(X, Θ)` be an lc log pair over a perfect field, `f : Y ⟶ X` a proper birational morphism
from a smooth variety, `K_Y` a canonical divisor of `Y` with `f_* K_Y = K_X`, and `Γ` the crepant
pull-back of `Θ`, that is `K_Y + Γ = f^*(K_X + Θ)`. Let `Σ = ∑ⱼ Bⱼ` be an snc divisor on `Y`
containing `Supp Γ`. Every non-klt centre `W` of `(X, Θ)` is then the image `f(T)` of an
irreducible component `T` of a stratum `⋂_{j ∈ J} Bⱼ`, for a nonempty set `J` of components of
`Σ` all of which have coefficient `1` in `Γ`.

## Main results

* `BCHM.IsNonKltCentre.exists_maximal_isIrreducible_subset_iInter_image_eq`: a non-klt centre
  is the image of an irreducible component of a stratum of `Σ` whose components have coefficient
  `1` in `Γ`.

## Implementation notes

[BCHM] assumes that `f` is a log resolution of `(X, Θ)`; only that `Y` is a smooth variety and `f`
is proper and birational is used, the snc divisor being the given `Σ`. A log resolution
(`Flips.IsLogResolution`) provides these. The crepant pull-back is the pair of conditions
`f_* K_Y = K_X` (`Mori.RationalMap.transformDivisor`) and
`Flips.IsRCartierPullback f (K_X + Θ) (K_Y + Γ)`. The components `Bⱼ` of `Σ` are the members
of `Σ.support`, a set of indices `J` is a finite subset of them, and an irreducible component of
a subset `C` is a maximal irreducible subset of `C`. The base field is perfect, so that canonical
divisors are determined up to linear equivalence; [BCHM] works over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- **Non-klt centres are images of strata.** Let `(X, Θ)` be an lc pair with canonical divisor
`K` over a perfect field, `f : Y ⟶ X` a proper birational morphism from a smooth variety, `K_Y` a
canonical divisor of `Y` with `f_* K_Y = K`, and `Γ` the `ℝ`-divisor on `Y` with
`K_Y + Γ = f^*(K + Θ)`. Let `S = ∑ⱼ Bⱼ` be an snc divisor on `Y` with `Supp Γ ⊆ Supp S`, and `W`
a non-klt centre of `(X, Θ)`. Then there are a nonempty finite set `J` of components of `S` and
an irreducible component `T` of `⋂_{B ∈ J} B` with `f(T) = W`, such that every `B ∈ J` has
coefficient `1` in `Γ`. -/
@[mmp "lem_bcv_non_klt_centres_strata"]
public theorem IsNonKltCentre.exists_maximal_isIrreducible_subset_iInter_image_eq
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X} {Θ : RDivisor X}
    (hlc : IsLogCanonical sX n K Θ)
    {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] (f : Y ⟶ X) [IsProper f]
    (hf : IsBirationalMorphism f) (hY : Mori.IsVariety k (f ≫ sX))
    (hsm : IsSmoothScheme (f ≫ sX)) {K_Y : Divisor Y}
    (hKY : K_Y.IsCanonicalDivisor (f ≫ sX) n)
    (hpush : RationalMap.transformDivisor (X := Y) f.toRationalMap K_Y = K) {Γ : RDivisor Y}
    (hΓ : IsRCartierPullback f (Divisor.toRDivisor K + Θ) (Divisor.toRDivisor K_Y + Γ))
    {S : Divisor Y} (hS : IsSNCDivisor (f ≫ sX) S) (hΓS : ∀ P, Γ.coeff P ≠ 0 → P ∈ S.support)
    {W : Set X} (hW : IsNonKltCentre sX Θ W) :
    ∃ J : Finset (Mori.PrimeDivisor Y), J.Nonempty ∧ J ⊆ S.support ∧
      ∃ T : Set Y,
        Maximal (fun T' : Set Y => IsIrreducible T' ∧ T' ⊆ ⋂ P ∈ J, (P.support : Set Y)) T ∧
          f '' T = W ∧ ∀ P ∈ J, Γ.coeff P = 1 := by
  classical
  haveI : IsIntegral Y := hY.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hY.toLocallyOfFiniteType
  haveI : IsDominant f := hf.isDominant
  haveI : CompactSpace Y := by
    haveI := hY.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (f ≫ sX)
  obtain ⟨-, F, n', K', b, hcen, hb, hb0⟩ := hW
  obtain ⟨hlv, hK, hKΘ, hall⟩ := id hlc
  have hX : IsNormalVariety k sX := hlv.isNormalVariety
  haveI := hX.1.toIsSeparated
  have hYn : IsNormalVariety k (f ≫ sX) := ⟨hY, inferInstance⟩
  have hb' : IsLogDiscrepancy sX n K Θ F.valuation b := hb.of_isCanonicalDivisor hK hKΘ
  obtain ⟨D₁, hD₁, -⟩ :=
    ProperDivisorOver.exists_comap_functionFieldMap_valuation_eq hX.1 f hY hf F
  have hD₁c : HasNonemptyCenter k (f ≫ sX) D₁.valuation := D₁.hasNonemptyCenter
  obtain ⟨a, ha, rfl⟩ := hb'
  have haY : IsDiscrepancy (f ≫ sX) n K_Y Γ D₁.valuation a :=
    (isDiscrepancy_comap_functionFieldMap_iff_of_transformDivisor_eq f hf hX hK hKY hpush hΓ
      hD₁c a).mp (by rw [hD₁]; exact ha)
  have hbY : IsLogDiscrepancy (f ≫ sX) n K_Y Γ D₁.valuation (1 + a) := ⟨a, haY, rfl⟩
  have hcoeff : ∀ E : Mori.PrimeDivisor Y, Γ.coeff E ≤ 1 := by
    intro E
    obtain ⟨ω, hω0, hωK, hωKY⟩ :=
      MMP.Positivity.exists_divisorOfForm_eq_of_transformDivisor_eq hX hYn hf hK hKY hpush
    subst hωK hωKY
    have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
      hf.functionFieldMap_bijective
      (toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hK.topologicalKrullDim_eq)
      hω0
    have hKDY : IsCartierCombination
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) + Γ) := by
      obtain ⟨m', r', L', L'', hLc, -, hpb, heq⟩ := hΓ
      refine ⟨m', r', L'', fun j => (hpb j).2.isCartier (hLc j), ?_⟩
      rw [heq]
      simp only [toRDivisor_eq_mapCoeffs]
    let ER : ProperDivisorOver k (f ≫ sX) :=
      ⟨DivisorOver.ofPrimeDivisor k hYn E, (inferInstance : IsProper (𝟙 Y))⟩
    have hER : ER.valuation = E.divisorialValuation := Valuation.ext fun φ => by
      change E.divisorialValuation (functionFieldMap (𝟙 Y) φ) = _
      rw [functionFieldMap_id_apply]
    have h1 := isDiscrepancy_divisorialValuation hYn _ hσ0 hKY hKDY E
    rw [← hER] at h1
    have h2 := (isDiscrepancy_comap_functionFieldMap_iff_of_transformDivisor_eq f hf hX hK hKY
      hpush hΓ h1.2.2.1 _).mpr h1
    have h3 := hall _ h2.2.2.1 _ h2
    linarith
  have hB1 : ∀ P ∈ S.support, Γ.coeff P ≤ 1 := fun P _ => hcoeff P
  obtain ⟨P₀, hP₀, hP₀c⟩ := exists_mem_support_center_subset_of_isLogDiscrepancy_lt_one (f ≫ sX) hY
    hsm hS hΓS D₁ hbY (by linarith)
  have hstr := maximal_center_subset_iInter_of_logDiscrepancy_nonpos (f ≫ sX) hY hsm hS hΓS hB1
    D₁ hbY (by linarith)
  refine ⟨S.support.filter fun P => (D₁.center : Set Y) ⊆ P.support, ⟨P₀, ?_⟩,
    Finset.filter_subset _ _, (D₁.center : Set Y), ?_, ?_, ?_⟩
  · exact Finset.mem_filter.2 ⟨hP₀, hP₀c⟩
  · have hset : (⋂ P ∈ S.support.filter fun P => (D₁.center : Set Y) ⊆ P.support,
        (P.support : Set Y)) = ⋂ P ∈ {P : Mori.PrimeDivisor Y | P ∈ S.support ∧
          (D₁.center : Set Y) ⊆ P.support}, (P.support : Set Y) := by
      ext y
      simp only [Set.mem_iInter, Finset.mem_filter, Set.mem_setOf_eq]
    rw [hset]
    exact hstr
  · rw [ProperDivisorOver.image_center_eq_of_comap_valuation_eq F D₁ hD₁, hcen]
  · intro P hP
    have hP' := Finset.mem_filter.1 hP
    exact coeff_eq_one_of_isLogDiscrepancy_nonpos (f ≫ sX) hY hsm hS hΓS hB1 D₁ hbY (by linarith)
      hP'.1 hP'.2

end MMP.BCHM
