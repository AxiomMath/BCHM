module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CrepantPullbackInvariance
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreLift
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.MultiplicityAvoidingCentre
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.SncLcPlace
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyExistence
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackAvoidsComponents
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackCoefficient
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LcModelNoExtractedDivisor
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.Curves.PluricanonicalSectionsSeparatePoints

/-!
# Stability of non-klt centres under small Cartier perturbations

Let `X` be a normal variety over a field `k` of characteristic zero with canonical divisor `K_X`,
`V` a finite-dimensional affine subspace of the space of Weil `ℝ`-divisors on `X`, `𝒦 ⊆ V` a
compact subset such that `(X, Θ)` is log canonical for every `Θ ∈ 𝒦`, and `H` an effective
Cartier divisor whose support contains no non-klt centre of any `(X, Θ)`, `Θ ∈ 𝒦`. Then there is
`η₀ > 0` such that for every `Θ ∈ 𝒦` and `0 ≤ η ≤ η₀` the pair `(X, Θ + η H)` has exactly the
same non-klt centres as `(X, Θ)`.

The proof of `BCHM.exists_pos_forall_isNonKltCentre_add_smul_iff` takes a log resolution
`f : Y ⟶ X` of the reduced divisor supported on the prime divisors occurring in elements of `V` and
in `H`. The coefficients of the crepant pull-back `Γ(Θ)` are continuous affine functions of `Θ`,
and those at components of `f^* H` are `< 1` on `𝒦`, hence at most some `m < 1` by compactness. For
small `η` no component of `f^* H` has coefficient `1` in `Γ(Θ) + η f^* H`, so a divisor over `X`
with non-positive log discrepancy for `Θ + η H` has a centre on `Y` lying on no component of
`f^* H`, and its log discrepancy for `Θ` is the same.

## Main results

* `BCHM.exists_pos_forall_isNonKltCentre_add_smul_iff`: there is `η₀ > 0` such that for `Θ ∈ 𝒦`,
  `0 ≤ η ≤ η₀` and `W ⊆ X`, `W` is a non-klt centre of `(X, Θ + η H)` if and only if it is one of
  `(X, Θ)`.

## Implementation notes

The space of `ℝ`-divisors carries no topology; compactness of `𝒦` is compactness of its set of
coefficient functions in the product space `PrimeDivisor X → ℝ`. On the finite-dimensional affine
subspace `V` this is compactness for the euclidean topology. Writing `sX : X ⟶ Spec k` for the
structure morphism, `n` for the dimension of `X` and `K` for a fixed canonical divisor of `X`, the
lc hypothesis is `Flips.IsLogCanonical sX n K Θ`.

[BCHM] assumes `X` quasi-projective and `K_X + Θ` `ℝ`-Cartier for every `Θ ∈ V`; neither is
assumed here. The set of `Θ ∈ V` with `K_X + Θ` `ℝ`-Cartier is an affine subspace of `V`, since the
`ℝ`-Cartier divisors form a subspace, and it contains `𝒦`, since each `(X, Θ)`, `Θ ∈ 𝒦`, is lc;
replacing `V` by it recovers that hypothesis. Of quasi-projectivity only the existence of a log
resolution is used, which holds for every normal variety in characteristic zero. The normality of
`X` is part of the lc hypothesis, and the statement is empty when `𝒦` is.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- A real function on a compact family which is affine in a finite-dimensional direction and
`< 1` at every point is bounded above by some `m < 1`. -/
private theorem exists_lt_one_forall_le_of_isCompact {ι : Type*} {𝒦 : Set (ι →₀ ℝ)}
    (h𝒦 : IsCompact ((fun D : ι →₀ ℝ => (⇑D : ι → ℝ)) '' 𝒦))
    (W : Submodule ℝ (ι →₀ ℝ)) [FiniteDimensional ℝ W] (ψ : W →ₗ[ℝ] ℝ)
    {Θ₀ : ι →₀ ℝ} (hΘ₀ : Θ₀ ∈ 𝒦) (hW : ∀ Θ ∈ 𝒦, Θ - Θ₀ ∈ W) (g : (ι →₀ ℝ) → ℝ)
    (hg : ∀ (Θ : ι →₀ ℝ) (h : Θ ∈ 𝒦), g Θ = g Θ₀ + ψ ⟨Θ - Θ₀, hW Θ h⟩)
    (hlt : ∀ Θ ∈ 𝒦, g Θ < 1) : ∃ m : ℝ, m < 1 ∧ ∀ Θ ∈ 𝒦, g Θ ≤ m := by
  classical
  let e : W →ₗ[ℝ] (ι → ℝ) := (Finsupp.lcoeFun (M := ℝ) (α := ι)).comp W.subtype
  have he : Function.Injective e := fun a b h => Subtype.ext (DFunLike.coe_injective h)
  let e' : W ≃ₗ[ℝ] LinearMap.range e := LinearEquiv.ofInjective e he
  haveI : FiniteDimensional ℝ (LinearMap.range e) := LinearEquiv.finiteDimensional e'
  let ψ' : LinearMap.range e →ₗ[ℝ] ℝ := ψ.comp e'.symm.toLinearMap
  have hψ' : Continuous ψ' := LinearMap.continuous_of_finiteDimensional ψ'
  set C := (fun D : ι →₀ ℝ => (⇑D : ι → ℝ)) '' 𝒦
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp h𝒦
  have hmem : ∀ x : C, x.1 - ⇑Θ₀ ∈ LinearMap.range e := by
    rintro ⟨x, Θ, hΘ, rfl⟩
    exact ⟨⟨Θ - Θ₀, hW Θ hΘ⟩, by ext i; simp [e]⟩
  let F : C → ℝ := fun x => g Θ₀ + ψ' ⟨x.1 - ⇑Θ₀, hmem x⟩
  have hF : Continuous F :=
    continuous_const.add
      (hψ'.comp (Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _))
  have hFg : ∀ (Θ : ι →₀ ℝ) (h : Θ ∈ 𝒦), F ⟨⇑Θ, Θ, h, rfl⟩ = g Θ := by
    intro Θ h
    rw [hg Θ h]
    simp only [F, ψ']
    congr 1
    have : (⟨⇑Θ - ⇑Θ₀, hmem ⟨⇑Θ, Θ, h, rfl⟩⟩ : LinearMap.range e) = e' ⟨Θ - Θ₀, hW Θ h⟩ := by
      ext i; simp [e', e]
    rw [this]
    simp
  haveI : Nonempty C := ⟨⟨⇑Θ₀, Θ₀, hΘ₀, rfl⟩⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty) hF.continuousOn
  obtain ⟨xv, Θs, hΘs, hxΘ⟩ := x
  refine ⟨g Θs, hlt Θs hΘs, fun Θ hΘ => ?_⟩
  have h1 := hx (Set.mem_univ ⟨⇑Θ, Θ, hΘ, rfl⟩)
  have h2 : F ⟨xv, Θs, hΘs, hxΘ⟩ = g Θs := by
    subst hxΘ
    exact hFg Θs hΘs
  rw [← hFg Θ hΘ, ← h2]
  exact h1

/-- The coefficient at a prime divisor of the pull-back is a linear functional on any subspace of
`ℝ`-Cartier divisors. -/
private theorem exists_linearMap_coeff_pullback {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] [IsIntegral Y] [CompactSpace Y]
    (f : Y ⟶ X) [IsDominant f] (W : Submodule ℝ (RDivisor X))
    (hW : ∀ D ∈ W, IsCartierCombination D) (E : Mori.PrimeDivisor Y) :
    ∃ ψ : W →ₗ[ℝ] ℝ, ∀ (D : W) (G : RDivisor Y), IsRCartierPullback f (D : RDivisor X) G →
      ψ D = G.coeff E := by
  classical
  choose G hG using fun D : W => (existsUnique_isRCartierPullback f (hW D D.2)).exists
  have hadd : ∀ D₁ D₂ : W, G (D₁ + D₂) = G D₁ + G D₂ := by
    intro D₁ D₂
    have h := IsRCartierPullback.smul_add_smul (hG D₁) (hG D₂) 1 1
    simp only [one_smul] at h
    exact IsRCartierPullback.eq f (hG (D₁ + D₂)) h
  have hsmul : ∀ (a : ℝ) (D : W), G (a • D) = a • G D := by
    intro a D
    have h := IsRCartierPullback.smul_add_smul (hG D) (hG D) a 0
    simp only [zero_smul, add_zero] at h
    exact IsRCartierPullback.eq f (hG (a • D)) h
  refine ⟨{ toFun := fun D => (G D).coeff E, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro D₁ D₂
    simp [hadd, DivisorWithCoeffs.coeff_apply]
  · intro a D
    simp [hsmul, DivisorWithCoeffs.coeff_apply]
  · intro D G' hG'
    change (G D).coeff E = G'.coeff E
    rw [IsRCartierPullback.eq f (hG D) hG']

section Geometry

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [LocallyOfFiniteType sX]

/-- A prime divisor `E` of `Y` that is not exceptional over `X` is the strict transform of a prime
divisor `Q` of `X`. -/
private theorem exists_strict_transform (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) [IsIntegral Y]
    {E : Mori.PrimeDivisor Y} (hE : ¬ IsExceptionalPrimeDivisor sX f E) :
    ∃ Q : Mori.PrimeDivisor X,
      Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) Q =
        some E ∧ ∀ D : RDivisor X, birationalInverseTransform f hf D E = D Q := by
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
  have : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have : IsSeparated (Y ↘ ⊤_ Scheme) := by
    rw [show (Y ↘ ⊤_ Scheme) = (f ≫ sX) ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  obtain ⟨P, hP, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hY hf hE
  have hQ := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hP
  exact ⟨P, hQ, fun D => MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hQ
    (fun P' hP' => AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP').symm.trans hP)) D⟩

/-- The pull-back `div_Y(f^*ω)` of a rational top form is a canonical divisor of `Y` with
`f_* div_Y(f^*ω) = div_X(ω)`. -/
private theorem isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq [PerfectField k]
    [CompactSpace X] (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1}
    (hω : ω ≠ 0) (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType (f ≫ sX)] [IsDominant f] (hY : IsNormalVariety k (f ≫ sX))
    (hf : IsBirationalMorphism f) :
    (divisorOfForm (pullbackRationalPluriForms sX f ω)).IsCanonicalDivisor (f ≫ sX) n ∧
      RationalMap.transformDivisor (X := Y) f.toRationalMap
        (divisorOfForm (pullbackRationalPluriForms sX f ω)) = divisorOfForm ω := by
  have hn := hK.topologicalKrullDim_eq
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hnY : topologicalKrullDim Y = n := by
    haveI := hX.1
    haveI := hY.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (f ≫ sX)
      hf).symm.trans hn
  have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
    hf.functionFieldMap_bijective hd hω
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (f ≫ sX) hY hnY
  refine ⟨hK₀.of_linearlyEquivalent (by
    simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hσ0), ?_⟩
  refine Finsupp.ext fun P => ?_
  obtain ⟨E', hE', hiso, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hX hY hf P
  rw [htr]
  change E'.ordForm (pullbackRationalPluriForms sX f ω) = P.ordForm ω
  exact MMP.Positivity.ordForm_pullbackRationalPluriForms_of_isIso f hf.functionFieldMap_bijective
    hd E' P hE' ω

/-- On a model `Y`, the crepant pull-back `Γ` of an lc pair has coefficients at most `1`. -/
private theorem coeff_le_one_of_isLogCanonical [PerfectField k] [CompactSpace X] {n : ℕ}
    {K : Divisor X} {Θ : RDivisor X} (hlc : IsLogCanonical sX n K Θ) {Y : Scheme.{u}}
    (f : Y ⟶ X) [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    (hf : IsBirationalMorphism f) (hYn : IsNormalVariety k (f ≫ sX)) {K_Y : Divisor Y}
    (hKY : K_Y.IsCanonicalDivisor (f ≫ sX) n)
    (hpush : RationalMap.transformDivisor (X := Y) f.toRationalMap K_Y = K) {Γ : RDivisor Y}
    (hΓ : IsRCartierPullback f (Divisor.toRDivisor K + Θ) (Divisor.toRDivisor K_Y + Γ))
    (E : Mori.PrimeDivisor Y) : Γ.coeff E ≤ 1 := by
  classical
  obtain ⟨hlv, hK, hKΘ, hall⟩ := id hlc
  have hX : IsNormalVariety k sX := hlv.isNormalVariety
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

/-- At a non-exceptional prime divisor `P` of `Y`, the coefficient of the crepant pull-back `Γ`
of `Θ` is the coefficient of the strict transform of `Θ`. -/
private theorem coeff_crepant_eq_birationalInverseTransform [PerfectField k] [CompactSpace X]
    (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1} (hω0 : ω ≠ 0)
    (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {Θ : RDivisor X}
    (hKΘ : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + Θ)) {Y : Scheme.{u}}
    (f : Y ⟶ X) [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType (f ≫ sX)] [IsDominant f] {Γ : RDivisor Y}
    (hΓ : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Θ)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) + Γ))
    {P : Mori.PrimeDivisor Y} (hP : ¬ IsExceptionalPrimeDivisor sX f P) :
    Γ.coeff P = (birationalInverseTransform f hf Θ).coeff P := by
  classical
  obtain ⟨Ex, aE, GP', hEx, hGP', -, hform⟩ := discrepancy_formula hX Θ ω hω0 hK hKΘ f hY hf
  have hGG := IsRCartierPullback.eq f hGP' hΓ
  have hPEx : P ∉ Ex := fun h => hP ((hEx P).mp h)
  have hsum0 : (∑ E ∈ Ex, Finsupp.single E (aE E)) P = 0 := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun E hE => ?_
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hPEx hE
  have h := DFunLike.congr_fun hform P
  simp only [Finsupp.add_apply, hsum0, add_zero, hGG] at h
  change Γ P = (birationalInverseTransform f hf Θ) P
  change ((divisorOfForm (pullbackRationalPluriForms sX f ω)) P : ℝ) +
    (birationalInverseTransform f hf Θ) P =
    ((divisorOfForm (pullbackRationalPluriForms sX f ω)) P : ℝ) + Γ P at h
  linarith

/-- A log canonical pair is a log pair. -/
private theorem isLogPair_of_isLogCanonical [CompactSpace X] {n : ℕ} {K : Divisor X}
    {Θ : RDivisor X} (hlc : IsLogCanonical sX n K Θ) : IsLogPair sX Θ :=
  ⟨hlc.1.isNormalVariety, fun E => (hlc.1.isBoundary E).1, n, K, hlc.2.1, hlc.2.2.1⟩

/-- If the crepant pull-back `Γ` of an lc pair `(X, Θ)` has coefficient `1` along a prime divisor
`E` of a model `Y`, then `f(E)` is a non-klt centre of `(X, Θ)`. -/
private theorem isNonKltCentre_image_of_coeff_eq_one [PerfectField k] [CompactSpace X] {n : ℕ}
    {K : Divisor X} {Θ : RDivisor X} (hlc : IsLogCanonical sX n K Θ) {Y : Scheme.{u}}
    (f : Y ⟶ X) [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    (hf : IsBirationalMorphism f) (hYn : IsNormalVariety k (f ≫ sX)) {K_Y : Divisor Y}
    (hKY : K_Y.IsCanonicalDivisor (f ≫ sX) n)
    (hpush : RationalMap.transformDivisor (X := Y) f.toRationalMap K_Y = K) {Γ : RDivisor Y}
    (hΓ : IsRCartierPullback f (Divisor.toRDivisor K + Θ) (Divisor.toRDivisor K_Y + Γ))
    (E : Mori.PrimeDivisor Y) (hE : Γ.coeff E = 1) : IsNonKltCentre sX Θ (f '' E.support) := by
  classical
  obtain ⟨hlv, hK, hKΘ, hall⟩ := id hlc
  have hX : IsNormalVariety k sX := hlv.isNormalVariety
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
  let F : ProperDivisorOver k sX := ProperDivisorOver.mk ⟨Y, f, hYn, hf, E⟩ inferInstance
  have hFv : F.valuation = ER.valuation.comap (functionFieldMap f) := by
    rw [hER]; exact Valuation.ext fun φ => rfl
  refine ⟨isLogPair_of_isLogCanonical hlc, F, n, divisorOfForm ω, 0, rfl, ⟨-Γ.coeff E, ?_, ?_⟩,
    le_rfl⟩
  · rw [hFv]; exact h2
  · rw [hE]; norm_num

/-- A real multiple of a Cartier divisor is an `ℝ`-Cartier divisor. -/
private theorem isCartierCombination_smul_toRDivisor {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {H : Divisor X} (hHc : H.IsCartier) (η : ℝ) :
    IsCartierCombination (η • Divisor.toRDivisor H) :=
  ⟨1, fun _ => η, fun _ => H, fun _ => hHc, by simp [← toRDivisor_eq_mapCoeffs]⟩

/-- Adding a real multiple of a Cartier divisor keeps `K + Θ` an `ℝ`-Cartier divisor. -/
private theorem isCartierCombination_add_smul_toRDivisor {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {K : Divisor X} {Θ : RDivisor X}
    (hD : IsCartierCombination (Divisor.toRDivisor K + Θ)) {H : Divisor X} (hHc : H.IsCartier)
    (η : ℝ) : IsCartierCombination (Divisor.toRDivisor K + (Θ + η • Divisor.toRDivisor H)) := by
  rw [← add_assoc]
  exact isCartierCombination_add hD (isCartierCombination_smul_toRDivisor hHc η)

/-- Adding a small effective Cartier divisor keeps the non-klt centres of an lc pair. -/
private theorem isNonKltCentre_add_smul [PerfectField k] [CompactSpace X] {n : ℕ}
    {K : Divisor X} {Θ : RDivisor X} (hlc : IsLogCanonical sX n K Θ) {H : Divisor X}
    (hHe : H.IsEffective) (hHc : H.IsCartier) {η : ℝ} (hη : 0 ≤ η) {W : Set X}
    (hW : IsNonKltCentre sX Θ W) : IsNonKltCentre sX (Θ + η • Divisor.toRDivisor H) W := by
  classical
  obtain ⟨hlv, hK, hKΘ, hall⟩ := id hlc
  have hX : IsNormalVariety k sX := hlv.isNormalVariety
  have hKΘ' := isCartierCombination_add_smul_toRDivisor hKΘ hHc η
  obtain ⟨-, F, n', K', b, hcen, hb, hb0⟩ := hW
  obtain ⟨a, ha, rfl⟩ := hb.of_isCanonicalDivisor hK hKΘ
  have hF : HasNonemptyCenter k sX F.valuation := F.hasNonemptyCenter
  haveI := F.isIntegral
  haveI := F.isNormal
  haveI := F.isLocallyNoetherian
  haveI := F.isDominant
  haveI : IsProper F.f := F.isProper
  haveI : CompactSpace F.Y := QuasiCompact.compactSpace_of_compactSpace F.f
  choose M hM using fun _ : Fin 1 => MMP.Threefold.Bridges.exists_isPullback_of_isDominant F.f hHc
  have hμ : IsMultiplicityAlong sX ((Θ + η • Divisor.toRDivisor H) - Θ) (fun _ : Fin 1 => η)
      (fun _ => H) F.valuation F (∑ j : Fin 1, η * (M j).coeff F.E) :=
    ⟨hX, hF, rfl, fun _ => hHc, by simp, M, fun j => ⟨_, hM j⟩, rfl⟩
  have hnn : (0 : RDivisor X) ≤ (Θ + η • Divisor.toRDivisor H) - Θ := by
    rw [add_sub_cancel_left]
    refine Finsupp.le_def.mpr fun P => ?_
    have h := mul_nonneg hη (Int.cast_nonneg (R := ℝ) (hHe P))
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.smul_apply, smul_eq_mul]
    exact h
  have hμ0 := hμ.nonneg hnn
  have hdisc := ha.sub_of_isMultiplicityAlong hμ
  refine ⟨⟨hX, ?_, n, K, hK, hKΘ'⟩, F, n, K, 1 + (a - ∑ j : Fin 1, η * (M j).coeff F.E), hcen,
    ⟨_, hdisc, rfl⟩, by linarith⟩
  intro E
  have h1 := (hlv.isBoundary E).1
  have h2 : (0 : ℝ) ≤ ((η • Divisor.toRDivisor H) : RDivisor X).coeff E := by
    simpa [Divisor.coeff_toRDivisor] using mul_nonneg hη (Int.cast_nonneg (hHe E))
  simpa only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply] using add_nonneg h1 h2

end Geometry

/-- Finitely many positive reals have a positive common lower bound. -/
private theorem exists_pos_le_of_forall_pos {ι : Type*} (T : Finset ι) (ε : ι → ℝ)
    (h : ∀ i ∈ T, 0 < ε i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ T, δ ≤ ε i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a T ha ih =>
    obtain ⟨δ, hδ, hδT⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨min δ (ε a), lt_min hδ (h a (Finset.mem_insert_self _ _)), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hδT i hi)

/-- The `ℝ`-Cartier divisors form a subspace of the space of `ℝ`-divisors. -/
private def cartierSubmodule (X : Scheme.{u}) [IsLocallyNoetherian X] [IsNormal X] :
    Submodule ℝ (RDivisor X) where
  carrier := {D | IsCartierCombination D}
  add_mem' := fun ha hb => isCartierCombination_add ha hb
  zero_mem' := ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, by simp⟩
  smul_mem' := by
    rintro a D ⟨m, r, L, hL, rfl⟩
    refine ⟨m, fun j => a * r j, L, hL, ?_⟩
    simp [Finset.smul_sum, smul_smul]

/-- A finite-dimensional affine subspace of finitely supported functions contains only finitely
many coordinates at which some element of a subset containing a given point is nonzero. -/
private theorem exists_finset_forall_ne_zero_mem {ι : Type*} (V : AffineSubspace ℝ (ι →₀ ℝ))
    [FiniteDimensional ℝ V.direction] {𝒦 : Set (ι →₀ ℝ)} (h𝒦V : 𝒦 ⊆ V) {Θ₀ : ι →₀ ℝ}
    (hΘ₀ : Θ₀ ∈ 𝒦) : ∃ S : Finset ι, ∀ Θ ∈ 𝒦, ∀ P, Θ P ≠ 0 → P ∈ S := by
  classical
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional V.direction).mpr inferInstance
  refine ⟨Θ₀.support ∪ s.biUnion Finsupp.support, fun Θ hΘ P hP => ?_⟩
  have hdir : Θ - Θ₀ ∈ V.direction := AffineSubspace.vsub_mem_direction (h𝒦V hΘ) (h𝒦V hΘ₀)
  rw [← hs] at hdir
  obtain ⟨c, hc⟩ := Submodule.mem_span_finset.mp hdir
  by_cases h0 : Θ₀ P = 0
  · have h1 : (Θ - Θ₀) P ≠ 0 := by simpa [h0] using hP
    rw [← hc.2, Finsupp.finsetSum_apply] at h1
    obtain ⟨i, hi, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩)
    rw [Finsupp.mem_support_iff]
    intro h2
    apply hi0
    simp [h2]
  · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h0)

/-- For a nonnegative finitely supported function `c` and `m < 1` wherever `c > 0`, a small
positive `δ` gives `m + δ c < 1` wherever `c > 0`. -/
private theorem exists_pos_forall_add_mul_lt_one {ι : Type*} (c : ι →₀ ℝ) (hc : ∀ i, 0 ≤ c i)
    (m : ι → ℝ) (hm : ∀ i, 0 < c i → m i < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, 0 < c i → m i + δ * c i < 1 := by
  obtain ⟨δ, hδ, hδT⟩ := exists_pos_le_of_forall_pos c.support
    (fun i => (1 - m i) / (2 * c i)) (fun i hi => by
      have hpos : 0 < c i := lt_of_le_of_ne (hc i) (Ne.symm (Finsupp.mem_support_iff.mp hi))
      exact div_pos (by linarith [hm i hpos]) (by linarith))
  refine ⟨δ, hδ, fun i hi => ?_⟩
  have h1 := hδT i (Finsupp.mem_support_iff.mpr hi.ne')
  rw [le_div_iff₀ (by linarith)] at h1
  linarith [hm i hi]

/-- On a model `Y`, the coefficient at a prime divisor `E` of the crepant pull-backs `Γ(Θ)`, which
are `< 1` there, is bounded above on a compact family by some `m < 1`. -/
private theorem exists_lt_one_forall_le_coeff_of_isRCartierPullback {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] [IsIntegral Y]
    [CompactSpace Y] (f : Y ⟶ X) [IsDominant f] {𝒦 : Set (RDivisor X)}
    (h𝒦 : IsCompact ((fun D : RDivisor X => (⇑D : Mori.PrimeDivisor X → ℝ)) '' 𝒦))
    (W : Submodule ℝ (RDivisor X)) [FiniteDimensional ℝ W]
    (hWc : ∀ D ∈ W, IsCartierCombination D) {Θ₀ : RDivisor X} (hΘ₀ : Θ₀ ∈ 𝒦)
    (hW : ∀ Θ ∈ 𝒦, Θ - Θ₀ ∈ W) {D₀ : RDivisor X} {D₁ : RDivisor Y} {Γ : RDivisor X → RDivisor Y}
    (hΓ : ∀ Θ ∈ 𝒦, IsRCartierPullback f (D₀ + Θ) (D₁ + Γ Θ)) (E : Mori.PrimeDivisor Y)
    (hlt : ∀ Θ ∈ 𝒦, (Γ Θ).coeff E < 1) : ∃ m : ℝ, m < 1 ∧ ∀ Θ ∈ 𝒦, (Γ Θ).coeff E ≤ m := by
  obtain ⟨ψ, hψ⟩ := exists_linearMap_coeff_pullback f W hWc E
  refine exists_lt_one_forall_le_of_isCompact h𝒦 W ψ hΘ₀ hW (fun Θ => (Γ Θ).coeff E) ?_ hlt
  intro Θ hΘ
  obtain ⟨G', hG'⟩ := (existsUnique_isRCartierPullback f (hWc _ (hW Θ hΘ))).exists
  have h1 := IsRCartierPullback.smul_add_smul (hΓ Θ₀ hΘ₀) hG' 1 1
  have h2 : IsRCartierPullback f (D₀ + Θ) (D₁ + (Γ Θ₀ + G')) := by
    convert h1 using 1 <;> simp [add_assoc]
  have h3 : Γ Θ = Γ Θ₀ + G' := add_left_cancel (IsRCartierPullback.eq f (hΓ Θ hΘ) h2)
  have h4 := hψ ⟨Θ - Θ₀, hW Θ hΘ⟩ G' hG'
  change (Γ Θ).coeff E = (Γ Θ₀).coeff E + ψ ⟨Θ - Θ₀, hW Θ hΘ⟩
  rw [h4, h3]
  simp [DivisorWithCoeffs.coeff_apply]

/-- **Coefficients vanishing at the components through the centre.** On a smooth variety `Y` with
snc divisor `S`, let `Γ` and `H'` be `ℝ`-divisors supported on `S`, `Γ` with coefficients at most
`1`, `H'` nonnegative, with `Γ + η H'` of coefficients at most `1` wherever `H'` is positive. If a
divisor `ν` over `Y` has non-positive log discrepancy for `Γ + η H'`, then `Γ` and `Γ + η H'` have
the same coefficient at every prime divisor containing the centre of `ν`. -/
private theorem coeff_sub_add_smul_eq_zero_of_isLogDiscrepancy_nonpos {k : Type u} [Field k]
    [PerfectField k] {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hY : Mori.IsVariety k sY) (hsm : IsSmoothScheme sY) {S : Divisor Y} (hS : IsSNCDivisor sY S)
    {Γ H' : RDivisor Y} {η : ℝ} (hH'nn : ∀ E, 0 ≤ H'.coeff E) (hΓle : ∀ E, Γ.coeff E ≤ 1)
    (hΓS : ∀ E, Γ.coeff E ≠ 0 → S.coeff E = 1) (hH'S : ∀ E, H'.coeff E ≠ 0 → S.coeff E = 1)
    (hbound : ∀ E, 0 < H'.coeff E → Γ.coeff E + η * H'.coeff E < 1)
    (ν : ProperDivisorOver k sY) {d : ℕ} {K : Divisor Y} {b : ℝ}
    (hb : IsLogDiscrepancy sY d K (Γ + η • H') ν.valuation b) (hb0 : b ≤ 0)
    (P : Mori.PrimeDivisor Y) (hP : (ν.center : Set Y) ⊆ P.support) :
    (Γ - (Γ + η • H')).coeff P = 0 := by
  have hSsupp : ∀ P, S.coeff P = 1 → P ∈ S.support := fun P h =>
    Finsupp.mem_support_iff.mpr (by rw [← DivisorWithCoeffs.coeff_apply, h]; exact one_ne_zero)
  have hcoeff' : ∀ E, (Γ + η • H').coeff E = Γ.coeff E + η * H'.coeff E := fun E => by
    simp [DivisorWithCoeffs.coeff_apply]
  have hBS : ∀ P, (Γ + η • H').coeff P ≠ 0 → P ∈ S.support := by
    intro P hP
    rw [hcoeff'] at hP
    refine hSsupp P ?_
    by_cases h1 : Γ.coeff P = 0
    · rw [h1, zero_add] at hP
      exact hH'S P fun h => hP (by rw [h, mul_zero])
    · exact hΓS P h1
  have hB1 : ∀ P ∈ S.support, (Γ + η • H').coeff P ≤ 1 := by
    intro P _
    rw [hcoeff']
    rcases (hH'nn P).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, add_zero]
      exact hΓle P
    · exact (hbound P h0).le
  have hNP : (Γ - (Γ + η • H')).coeff P = -(η * H'.coeff P) := by
    simp [DivisorWithCoeffs.coeff_apply]
  rw [hNP]
  by_cases hPS : P ∈ S.support
  · have h1 := coeff_eq_one_of_isLogDiscrepancy_nonpos sY hY hsm hS hBS hB1 ν hb hb0 hPS hP
    rw [hcoeff'] at h1
    rcases (hH'nn P).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · exact absurd h1 (hbound P h0).ne
  · have : H'.coeff P = 0 := by
      by_contra h
      exact hPS (hSsupp P (hH'S P h))
    rw [this]
    simp

/-- **Adding a small divisor avoiding the non-klt centres does not change the non-klt centres.**
Let `X` be a variety of dimension `n` over a field of characteristic zero, `K` a canonical divisor
of `X`, `V` a finite-dimensional affine subspace of `ℝ`-divisors on `X`, and `𝒦 ⊆ V` compact (for
the coefficientwise topology) with `(X, Θ)` lc for every `Θ ∈ 𝒦`. Let `H` be an effective Cartier
divisor whose support contains no non-klt centre of any `(X, Θ)`, `Θ ∈ 𝒦`. Then there is `η₀ > 0`
such that for all `Θ ∈ 𝒦` and `0 ≤ η ≤ η₀`, the non-klt centres of `(X, Θ + η H)` are exactly
those of `(X, Θ)`. -/
@[mmp "lem_bcv_add_divisor_avoiding_centres_same"]
public theorem exists_pos_forall_isNonKltCentre_add_smul_iff {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X}
    (V : AffineSubspace ℝ (RDivisor X)) [FiniteDimensional ℝ V.direction]
    {𝒦 : Set (RDivisor X)} (h𝒦V : 𝒦 ⊆ V)
    (h𝒦 : IsCompact ((fun D : RDivisor X => (⇑D : Mori.PrimeDivisor X → ℝ)) '' 𝒦))
    (hlc : ∀ Θ ∈ 𝒦, IsLogCanonical sX n K Θ)
    {H : Divisor X} (hHe : H.IsEffective) (hHc : H.IsCartier)
    (hH : ∀ Θ ∈ 𝒦, ∀ W : Set X, IsNonKltCentre sX Θ W → ¬ W ⊆ (H.supp : Set X)) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ Θ ∈ 𝒦, ∀ η ∈ Set.Icc (0 : ℝ) η₀, ∀ W : Set X,
      IsNonKltCentre sX (Θ + η • Divisor.toRDivisor H) W ↔ IsNonKltCentre sX Θ W := by
  classical
  rcases 𝒦.eq_empty_or_nonempty with rfl | ⟨Θ₀, hΘ₀⟩
  · exact ⟨1, one_pos, fun Θ hΘ => absurd hΘ (Set.notMem_empty _)⟩
  obtain ⟨hlv₀, hK, hKΘ₀, -⟩ := hlc Θ₀ hΘ₀
  have hX : IsNormalVariety k sX := hlv₀.isNormalVariety
  obtain ⟨ω, hω0, hωK⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hKω : K = divisorOfForm ω := Finsupp.ext fun P => (hωK P).symm
  subst hKω
  have hn := hK.topologicalKrullDim_eq
  obtain ⟨S, hS, hHS⟩ : ∃ S : Finset (Mori.PrimeDivisor X),
      (∀ Θ ∈ 𝒦, ∀ P, Θ P ≠ 0 → P ∈ S) ∧ (∀ P, H P ≠ 0 → P ∈ S) := by
    obtain ⟨S, hS⟩ := exists_finset_forall_ne_zero_mem V h𝒦V hΘ₀
    exact ⟨S ∪ H.support, fun Θ hΘ P hP => Finset.mem_union_left _ (hS Θ hΘ P hP),
      fun P hP => Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hP)⟩
  let G₀ : RDivisor X := ∑ P ∈ S, Finsupp.single P (1 : ℝ)
  have hG₀ : ∀ P, G₀ P = if P ∈ S then 1 else 0 := by
    intro P
    simp only [G₀, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  have hG₀b : IsBoundary G₀ := fun P => by
    change 0 ≤ G₀ P ∧ G₀ P ≤ 1
    rw [hG₀]
    split_ifs <;> norm_num
  obtain ⟨Y, f, hres, hproj⟩ := exists_isLogResolution_isProjectiveMorphism sX hX G₀ hG₀b
  obtain ⟨hlv, hYvar, hYsm, hfp, hf, Sg, h01, hSgiff, hSgsnc⟩ := id hres
  haveI := hfp
  haveI : IsNormal Y :=
    isNormal_of_isRegular Y (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hYsm)
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  haveI : CompactSpace Y := hYvar.toQuasiCompact.compactSpace_of_compactSpace
  haveI : IsDominant f := hf.isDominant
  have hY : IsNormalVariety k (f ≫ sX) := ⟨hYvar, inferInstance⟩
  have hKΘ : ∀ Θ ∈ 𝒦, IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + Θ) :=
    fun Θ hΘ => (hlc Θ hΘ).2.2.1
  choose! G hG using fun Θ (hΘ : Θ ∈ 𝒦) =>
    (existsUnique_isRCartierPullback f (hKΘ Θ hΘ)).exists
  obtain ⟨hKY, hpush⟩ :=
    isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq hX hω0 hK f hY hf
  set KY := divisorOfForm (pullbackRationalPluriForms sX f ω)
  let Γ : RDivisor X → RDivisor Y := fun Θ => G Θ - Divisor.toRDivisor KY
  have hΓ : ∀ Θ ∈ 𝒦, IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Θ)
      (Divisor.toRDivisor KY + Γ Θ) := fun Θ hΘ => by
    simpa only [Γ, add_sub_cancel] using hG Θ hΘ
  have hΓle : ∀ Θ ∈ 𝒦, ∀ E, (Γ Θ).coeff E ≤ 1 := fun Θ hΘ E =>
    coeff_le_one_of_isLogCanonical (hlc Θ hΘ) f hf hY hKY hpush (hΓ Θ hΘ) E
  have hSgS : ∀ E, ∀ Q ∈ S, (∀ D : RDivisor X, birationalInverseTransform f hf D E = D Q) →
      Sg.coeff E = 1 := by
    intro E Q hQS hQ
    refine (hSgiff E).mpr (Or.inl ?_)
    simp only [DivisorWithCoeffs.coeff_apply, hQ, hG₀, hQS, if_true]
    exact one_ne_zero
  have hΓsupp : ∀ Θ ∈ 𝒦, ∀ E, (Γ Θ).coeff E ≠ 0 → Sg.coeff E = 1 := by
    intro Θ hΘ E hE
    by_cases hex : IsExceptionalPrimeDivisor sX f E
    · exact (hSgiff E).mpr (Or.inr hex)
    · obtain ⟨Q, -, hQ⟩ := exists_strict_transform hX hn f hY hf hex
      rw [coeff_crepant_eq_birationalInverseTransform hX hω0 hK (hKΘ Θ hΘ) f hY hf (hΓ Θ hΘ)
        hex] at hE
      exact hSgS E Q (hS Θ hΘ Q (by simpa only [DivisorWithCoeffs.coeff_apply, hQ] using hE)) hQ
  have hHcart : IsCartierCombination (Divisor.toRDivisor H) := by
    simpa using isCartierCombination_smul_toRDivisor hHc 1
  obtain ⟨H', hH'⟩ := (existsUnique_isRCartierPullback f hHcart).exists
  have hH'nn : ∀ E, 0 ≤ H'.coeff E := fun E =>
    IsRCartierPullback.coeff_nonneg_of_preimage (O := ⊤) hH' (fun P _ => by
      simpa [Divisor.coeff_toRDivisor] using Int.cast_nonneg (R := ℝ) (hHe P)) E
      (by simpa using E.support_nonempty)
  have hH'supp : ∀ E, H'.coeff E ≠ 0 → Sg.coeff E = 1 := by
    intro E hE
    by_cases hex : IsExceptionalPrimeDivisor sX f E
    · exact (hSgiff E).mpr (Or.inr hex)
    · obtain ⟨Q, hQe, hQ⟩ := exists_strict_transform hX hn f hY hf hex
      rw [IsRCartierPullback.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY hf hH' hQe]
        at hE
      refine hSgS E Q (hHS Q fun h0 => hE ?_) hQ
      rw [Divisor.coeff_toRDivisor, show H.coeff Q = 0 from h0]
      simp
  have hH'img : ∀ E, 0 < H'.coeff E → f '' E.support ⊆ (H.supp : Set X) := by
    intro E hE
    by_contra h
    refine hE.ne'
      (IsRCartierPullback.coeff_eq_zero_of_not_image_subset_supp hH' E fun hsub => h ?_)
    rw [Divisor.supp_toRDivisor] at hsub
    exact hsub
  have hlt : ∀ Θ ∈ 𝒦, ∀ E, 0 < H'.coeff E → (Γ Θ).coeff E < 1 := by
    intro Θ hΘ E hE
    refine lt_of_le_of_ne (hΓle Θ hΘ E) fun h1 => ?_
    exact hH Θ hΘ _ (isNonKltCentre_image_of_coeff_eq_one (hlc Θ hΘ) f hf hY hKY hpush
      (hΓ Θ hΘ) E h1) (hH'img E hE)
  let W : Submodule ℝ (RDivisor X) := V.direction ⊓ cartierSubmodule X
  haveI : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le inf_le_left
  have hW : ∀ Θ ∈ 𝒦, Θ - Θ₀ ∈ W := fun Θ hΘ => by
    refine ⟨AffineSubspace.vsub_mem_direction (h𝒦V hΘ) (h𝒦V hΘ₀), ?_⟩
    have := isCartierCombination_sub (hKΘ Θ hΘ) (hKΘ Θ₀ hΘ₀)
    rwa [add_sub_add_left_eq_sub] at this
  have hmE : ∀ E : Mori.PrimeDivisor Y, 0 < H'.coeff E →
      ∃ m : ℝ, m < 1 ∧ ∀ Θ ∈ 𝒦, (Γ Θ).coeff E ≤ m := fun E hE =>
    exists_lt_one_forall_le_coeff_of_isRCartierPullback f h𝒦 W (fun D hD => hD.2) hΘ₀ hW hΓ E
      fun Θ hΘ => hlt Θ hΘ E hE
  choose! m hm1 hmle using hmE
  obtain ⟨δ, hδ, hδm⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ E, 0 < H'.coeff E → m E + δ * H'.coeff E < 1 :=
    exists_pos_forall_add_mul_lt_one H' hH'nn m hm1
  refine ⟨δ, hδ, fun Θ hΘ η hη W' => ⟨fun hW' => ?_, fun h =>
    isNonKltCentre_add_smul (hlc Θ hΘ) hHe hHc hη.1 h⟩⟩
  obtain ⟨-, F, n', K', b, hcen, hb, hb0⟩ := hW'
  have hη0 : 0 ≤ η := hη.1
  have hKΘ' := isCartierCombination_add_smul_toRDivisor (hKΘ Θ hΘ) hHc η
  obtain ⟨a, ha, rfl⟩ := hb.of_isCanonicalDivisor hK hKΘ'
  obtain ⟨D₁, hD₁, -⟩ :=
    ProperDivisorOver.exists_comap_functionFieldMap_valuation_eq hX.1 f hY.1 hf F
  have hD₁c : HasNonemptyCenter k (f ≫ sX) D₁.valuation := D₁.hasNonemptyCenter
  have hΓ' : IsRCartierPullback f
      (Divisor.toRDivisor (divisorOfForm ω) + (Θ + η • Divisor.toRDivisor H))
      (Divisor.toRDivisor KY + (Γ Θ + η • H')) := by
    have h := IsRCartierPullback.smul_add_smul (hΓ Θ hΘ) hH' 1 η
    convert h using 1
    · simp [add_assoc]
    · simp [add_assoc]
  have haY : IsDiscrepancy (f ≫ sX) n KY (Γ Θ + η • H') D₁.valuation a :=
    (isDiscrepancy_comap_functionFieldMap_iff_of_transformDivisor_eq f hf hX hK hKY hpush hΓ'
      hD₁c a).mp (by rw [hD₁]; exact ha)
  have hbY : IsLogDiscrepancy (f ≫ sX) n KY (Γ Θ + η • H') D₁.valuation (1 + a) :=
    ⟨a, haY, rfl⟩
  have hbound : ∀ E, 0 < H'.coeff E → (Γ Θ).coeff E + η * H'.coeff E < 1 := by
    intro E hE
    have h1 := hmle E hE Θ hΘ
    have h2 := hδm E hE
    have h3 : η * H'.coeff E ≤ δ * H'.coeff E := mul_le_mul_of_nonneg_right hη.2 hE.le
    linarith
  have hN0 := coeff_sub_add_smul_eq_zero_of_isLogDiscrepancy_nonpos (f ≫ sX) hY.1 hYsm hSgsnc
    hH'nn (hΓle Θ hΘ) (hΓsupp Θ hΘ) hH'supp hbound D₁ hbY (by linarith)
  obtain ⟨m', r, L, hμ⟩ :=
    exists_isMultiplicityAlong_zero_of_coeff_eq_zero (f ≫ sX) hY.1 hYsm hD₁c D₁ rfl hN0
  have hdisc := haY.sub_of_isMultiplicityAlong hμ
  have h3 := (isDiscrepancy_comap_functionFieldMap_iff_of_transformDivisor_eq f hf hX hK hKY hpush
    (hΓ Θ hΘ) hD₁c (a - 0)).mpr hdisc
  rw [hD₁] at h3
  exact ⟨isLogPair_of_isLogCanonical (hlc Θ hΘ), F, n, divisorOfForm ω, 1 + (a - 0), hcen,
    ⟨_, h3, rfl⟩, by linarith⟩

end MMP.BCHM
