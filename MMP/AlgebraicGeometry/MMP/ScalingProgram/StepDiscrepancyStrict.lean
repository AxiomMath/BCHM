module
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.IsoNear
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.Step
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepCommonResolution
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepBirationalContraction
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CommonResolutionLogDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.PositiveMultiplicityCentre
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Divisor.Canonical.DivisorOfForm
public import MMP.AlgebraicGeometry.Singularities.DivisorOverRealization
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Morphisms.Birational.TransformBasics
public import MMP.AlgebraicGeometry.Divisor.Canonical.CrepantPullback
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# Strict increase of log discrepancies off the isomorphism locus of a step

Let `φ : X ⤏ Y` be a step of the minimal model program for `K_X + Δ` over `U`, with `K_Y + φ_* Δ`
`ℝ`-Cartier, and let `ν` be a divisor of the function field `ℂ(X) ≅ ℂ(Y)`, with centre
`Center_Y(ν)` on `Y`. If `φ⁻¹` is not an isomorphism near the generic point of `Center_Y(ν)`, then
`a_ℓ(ν, X, Δ) < a_ℓ(ν, Y, φ_* Δ)`.

Write `f : X → Z` and `f_Y : Y → Z` for the contraction and the second morphism of the step. On a
smooth common resolution `(W, p, q)` of `φ`, the divisor `E = p^*(K_X + Δ) - q^*(K_Y + φ_* Δ)` is
effective with support `h⁻¹(Z_E)` for a closed subset `Z_E ⊆ Z` and `h = f ∘ p = f_Y ∘ q`, and `φ`
is an isomorphism over `Z ∖ Z_E`. As `φ⁻¹` is not an isomorphism near the generic point `y` of
`Center_Y(ν)`, `f_Y(y)` lies in `Z_E`, so the centre of `ν` on `W` lies in `Supp E` and
`mult_ν(E) > 0`. Finally `a_ℓ(ν, Y, φ_* Δ) = a_ℓ(ν, X, Δ) + mult_ν(E)`.

## Main results

* `BCHM.IsMMPStep.lt_of_isLogDiscrepancy_of_not_isIsoNear`: if `a = a_ℓ(ν, X, Δ)`,
  `b = a_ℓ(ν, Y, φ_* Δ)` and `φ⁻¹` is not an isomorphism near the generic point of
  `Center_Y(ν)`, then `a < b`.

## Implementation notes

* The function fields are identified through a ring map `θ : ℂ(Y) → ℂ(X)` such that `Spec θ`,
  followed by the generic point `Spec ℂ(Y) ⟶ Y`, is the restriction of `φ` to the generic point
  of `X`; the divisor `ν` of `ℂ(X)` is the divisor `ν ∘ θ` of `ℂ(Y)`.
* The inverse `φ⁻¹` is any rational map `ψ` with `Mori.RationalMap.IsInverse φ ψ`.
* The centre `Center_Y(ν)` is the centre of a divisor `E` over `Y` realizing `ν ∘ θ`
  (`Flips.ProperDivisorOver.center`); it does not depend on the realization.
* Log discrepancies are the predicate `Flips.IsLogDiscrepancy` on their values, so the
  inequality is stated for any values `a` and `b`. The log discrepancy on `X` is computed with the
  canonical divisor `K` of the step, the one on `Y` with any canonical divisor `K_Y`. The
  hypothesis that `K_Y + φ_* Δ` is `ℝ`-Cartier, and that `ν` has nonempty centre on `X` and `Y`,
  are part of these predicates.
* The structure morphism of `Y` is `sY`; the step is over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Helpers

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor'' {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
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

/-- The valuation `ord_E` of a divisor `(Y, f, E)` over `X` has nonempty centre on `X`. -/
private theorem hasNonemptyCenter_valuation'' {X' : Scheme.{0}}
    {sX' : X' ⟶ Spec (.of ℂ)} [IsIntegral X'] (E : ProperDivisorOver ℂ sX') :
    HasNonemptyCenter ℂ sX' E.valuation := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  refine ⟨⟨E.Y, E.f ≫ sX', E.isNormalVariety, E.E,
    functionFieldAlgEquiv sX' E.f E.isBirationalMorphism.functionFieldMap_bijective, ?_⟩, E, rfl⟩
  rfl

/-- A divisor over `W` with respect to one structure morphism is one with respect to an equal
structure morphism, with the same valuation and centre. -/
private theorem exists_properDivisorOver_of_eq'' {W : Scheme.{0}}
    [IsIntegral W] {s s' : W ⟶ Spec (.of ℂ)} (h : s = s') (E : ProperDivisorOver ℂ s) :
    ∃ E' : ProperDivisorOver ℂ s', E'.valuation = E.valuation ∧ E'.center = E.center := by
  subst h
  exact ⟨E, rfl, rfl⟩

section Presentation

variable {X' : Scheme.{0}} {sX' : X' ⟶ Spec (.of ℂ)}
  [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType sX']

/-- Every presentation `G = ∑ r_j L_j` by Cartier divisors and every divisor `E` over `X`
realizing `F` compute some multiplicity `mult_F(G)`: the pull-backs of the `L_j` to `E.Y` exist. -/
private theorem exists_isMultiplicityAlong'' {G : RDivisor X'} {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor X'} {F : Valuation X'.functionField ℤᵐ⁰} {E : ProperDivisorOver ℂ sX'}
    (hX : IsNormalVariety ℂ sX') (hF : HasNonemptyCenter ℂ sX' F) (hE : E.valuation = F)
    (hc : ∀ j, (L j).IsCartier) (hG : G = ∑ j, r j • Divisor.toRDivisor (L j)) :
    ∃ μ, IsMultiplicityAlong sX' G r L F E μ := by
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  have : IsProper E.f := E.isProper
  have : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  choose M hM using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hc j)
  exact ⟨_, hX, hF, hE, hc, hG, M, fun j => ⟨_, hM j⟩, rfl⟩

end Presentation

section Forms

variable {X' Y' : Scheme.{0}} {sX' : X' ⟶ Spec (.of ℂ)}
  [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType sX']
  [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y'] [CompactSpace Y']

open MMP.Positivity in
/-- For a proper birational morphism `f : Y → X` of normal varieties of dimension `n` and a
canonical divisor `K_Y` of `Y`, there is a nonzero rational top form `ω` on `X` with
`div_Y(f^*ω) = K_Y` and `div_X(ω) = f_* K_Y`. -/
private theorem exists_divisorOfForm_eq_transformDivisor'' (hX : IsNormalVariety ℂ sX')
    {f : Y' ⟶ X'} [LocallyOfFiniteType (f ≫ sX')] (hY : IsNormalVariety ℂ (f ≫ sX')) [IsProper f]
    (hf : IsBirationalMorphism f) [IsDominant f] {n : ℕ} (hn : topologicalKrullDim X' = n)
    {KY : Divisor Y'} (hKY : KY.IsCanonicalDivisor (f ≫ sX') n) :
    ∃ ω : RationalPluriForms sX' n 1, ω ≠ 0 ∧
      divisorOfForm ω = Mori.RationalMap.transformDivisor (X := Y') f.toRationalMap KY ∧
      divisorOfForm (pullbackRationalPluriForms sX' f ω) = KY := by
  have hbij := hf.functionFieldMap_bijective
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX') hn
  obtain ⟨ω₁, hω₁0, hω₁⟩ := IsCanonicalDivisor.exists_ordForm_eq hY hKY
  let := functionFieldAlgebra sX'
  let := functionFieldAlgebra (f ≫ sX')
  let := functionFieldMapAlgebra f
  have := isScalarTower_functionFieldMap sX' f
  obtain ⟨ω, hω⟩ := exists_isPullbackGenerator_of_bijective sX' f hbij hd
  obtain ⟨g, hg⟩ := hbij.2
    ((ZTensorPower.basis (basisOfSpanSingleton hω.2.1 hω.2.2) 1).repr ω₁ ())
  let τ : RationalPluriForms sX' n 1 :=
    g • ZTensorPower.basis (basisOfSpanSingleton hω.1 hω.ne_zero) 1 ()
  have hpull : pullbackRationalPluriForms sX' f τ = ω₁ := by
    change pullbackForms (K := X'.functionField) (K' := Y'.functionField) 1 τ = ω₁
    rw [pullbackForms_eq hω, pullbackFormsAlong]
    simp only [τ, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
    change functionFieldMap f g • _ = ω₁
    rw [hg]
    exact basis_unit_repr_smul _ ω₁
  refine ⟨τ, fun h0 => hω₁0 ?_, Finsupp.ext fun P => ?_, Finsupp.ext fun Γ => ?_⟩
  · rw [← hpull, h0]
    change pullbackForms (K := X'.functionField) (K' := Y'.functionField) 1 0 = 0
    rw [pullbackForms_eq hω, pullbackFormsAlong]
    simp
  · obtain ⟨E, heq, hiso, htr⟩ := exists_isIso_stalkMap_forall_transformDivisor_apply hX hY hf P
    rw [htr]
    change P.ordForm τ = KY.coeff E
    rw [← ordForm_pullbackRationalPluriForms_of_isIso f hbij hd E P heq τ, hpull, hω₁]
  · change Γ.ordForm _ = KY.coeff Γ
    rw [hpull, hω₁]

/-- **Compatible forms on a common resolution.** Let `φ : X ⤏ Y` be a birational contraction of
normal varieties of dimension `n` over `ℂ`, `(W, p, q)` a common resolution and `K` a canonical
divisor of `X`. Then there are nonzero rational top forms `ω_X`, `ω_Y` with `K = div ω_X`,
`φ_* K = div ω_Y` a canonical divisor of `Y`, and `div (p^* ω_X) = div (q^* ω_Y)`. -/
private theorem exists_forms_of_isCommonResolution'' {U W : Scheme.{0}}
    {sY : Y' ⟶ Spec (.of ℂ)}
    [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    {p : W ⟶ X'} {q : W ⟶ Y'} [LocallyOfFiniteType (p ≫ sX')] [LocallyOfFiniteType (q ≫ sY)]
    (hX : IsNormalVariety ℂ sX') (hY : IsNormalVariety ℂ sY) {π : X' ⟶ U} {πY : Y' ⟶ U}
    {φ : X'.RationalMap Y'} (hφ : BCHM.RationalMap.IsBirationalContractionOver π πY φ)
    (hpq : IsCommonResolution sX' sY φ p q) {n : ℕ} {K : Divisor X'}
    (hK : K.IsCanonicalDivisor sX' n) :
    haveI := hpq.isBirationalMorphism_fst.isDominant
    haveI := hpq.isBirationalMorphism_snd.isDominant
    ∃ (ωX : RationalPluriForms sX' n 1) (ωY : RationalPluriForms sY n 1), ωX ≠ 0 ∧ ωY ≠ 0 ∧
      divisorOfForm ωX = K ∧ divisorOfForm ωY = Mori.RationalMap.transformDivisor φ K ∧
      (divisorOfForm ωY).IsCanonicalDivisor sY n ∧
      divisorOfForm (pullbackRationalPluriForms sX' p ωX) =
        divisorOfForm (pullbackRationalPluriForms sY q ωY) := by
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hWp : IsNormalVariety ℂ (p ≫ sX') := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX' := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rwa [hss]
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hKω : divisorOfForm ω = K := Finsupp.ext hω
  rw [← hKω] at hK
  obtain ⟨hKWc, hpush⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres_same.isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq
      hX hω0 hK p hWp hpq.isBirationalMorphism_fst
  have hKWq : (divisorOfForm (pullbackRationalPluriForms sX' p ω)).IsCanonicalDivisor
      (q ≫ sY) n := by rwa [hss]
  have hn : topologicalKrullDim X' = n := hK.topologicalKrullDim_eq
  have hdW : topologicalKrullDim W = n := by
    haveI := hX.1
    haveI := hWp.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX' (p ≫ sX')
      hpq.isBirationalMorphism_fst).symm.trans hn
  have hnY : topologicalKrullDim Y' = n := by
    haveI := hY.1
    haveI := hWq.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sY (q ≫ sY)
      hpq.isBirationalMorphism_snd).trans hdW
  obtain ⟨ωY, hωY0, hωYdiv, hωYpb⟩ := exists_divisorOfForm_eq_transformDivisor'' hY hWq
    hpq.isBirationalMorphism_snd hnY hKWq
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sY hY hnY
  have hcanY : (divisorOfForm ωY).IsCanonicalDivisor sY n :=
    hK₀.of_linearlyEquivalent (by
      simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hωY0)
  have hKY : divisorOfForm ωY = Mori.RationalMap.transformDivisor φ K := by
    apply Divisor.toRDivisor_injective
    have h1 := hpq.transformDivisor_snd_eq hX hY hφ
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX' p ω)))
    rw [transformDivisor_toRDivisor'', transformDivisor_toRDivisor'', hpush, hKω] at h1
    rw [hωYdiv, h1, transformDivisor_toRDivisor'']
  exact ⟨ω, ωY, hω0, hωY0, hKω, hKY, hcanY, hωYpb.symm⟩

end Forms

/-- If `K + B` is `ℝ`-Cartier for one canonical divisor `K'`, it is for every canonical
divisor `K`, as they differ by a principal divisor. -/
private theorem isCartierCombination_of_isCanonicalDivisor {Y' : Scheme.{0}}
    {sY : Y' ⟶ Spec (.of ℂ)} [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y']
    [CompactSpace Y']
    (hY : IsNormalVariety ℂ sY) {n : ℕ} {K K' : Divisor Y'} (hK : K.IsCanonicalDivisor sY n)
    (hK' : K'.IsCanonicalDivisor sY n) {B : RDivisor Y'}
    (h : IsCartierCombination (Divisor.toRDivisor K' + B)) :
    IsCartierCombination (Divisor.toRDivisor K + B) := by
  obtain ⟨m, r, C, hC, hcoef⟩ := h
  obtain ⟨φ, hφ⟩ := MMP.Threefold.Mori.linearlyEquivalent_of_isCanonicalDivisor sY hY hK hK'
  refine ⟨m + 1, Fin.snoc r 1, Fin.snoc C (principalDivisor φ), fun j => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using Divisor.isCartier_principalDivisor φ
    · simpa using hC j
  · simp only [← MMP.Flips.toRDivisor_eq_mapCoeffs] at hcoef ⊢
    refine Finsupp.ext fun Γ => ?_
    have h1 := congrArg (fun D : RDivisor Y' => D.coeff Γ) hcoef
    have h2 := congrArg (fun D : Divisor Y' => ((D.coeff Γ : ℤ) : ℝ)) hφ
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_sub, Int.cast_sub,
      Divisor.coeff_toRDivisor, MMP.Flips.coeff_sum_smul_toRDivisor] at h1 h2
    rw [← DivisorWithCoeffs.coeff_apply, ← DivisorWithCoeffs.coeff_apply,
      MMP.Flips.coeff_sum_smul_toRDivisor, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, DivisorWithCoeffs.coeff_add,
      Divisor.coeff_toRDivisor, one_mul]
    rw [← h1, ← h2]
    ring

/-- The image of the generic point of the prime divisor of a divisor over `Y` is the generic
point of its centre. -/
private theorem isGenericPoint_map_genericPoint {Y' : Scheme.{0}} {sY : Y' ⟶ Spec (.of ℂ)}
    [IsIntegral Y'] (E : ProperDivisorOver ℂ sY) :
    IsGenericPoint (E.f E.E.genericPoint) (E.center : Set Y') := by
  haveI := E.isProper
  rw [IsGenericPoint, ProperDivisorOver.coe_center]
  have hsupp : (E.E.support : Set E.Y) = closure {E.E.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure E.E
  apply le_antisymm
  · exact closure_minimal (Set.singleton_subset_iff.2
      ⟨_, by rw [hsupp]; exact subset_closure rfl, rfl⟩) E.isClosed_image_support
  · rw [hsupp]
    refine (image_closure_subset_closure_image E.f.continuous).trans ?_
    rw [Set.image_singleton]

/-- If `φ` is induced by `θ` at the generic points and `(W, p, q)` is a common resolution, then
`p^* ∘ θ = q^*` on function fields. -/
private theorem functionFieldMap_comp_eq {X Y W : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral W] {φ : X.RationalMap Y} (p : W ⟶ X) (q : W ⟶ Y) [IsDominant p] [IsDominant q]
    (h : X.RationalMap W) (hinv : RationalMap.IsInverse p.toRationalMap h)
    (hcomp : h.compHom q = φ) (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField) :
    (functionFieldMap p).comp θ = functionFieldMap q := by
  have key :=
    Helpers_lem_voc_sections_non_positive.specMap_functionFieldMap_fromFunctionField_of_isInverse'
      φ p q h hinv hcomp
  have e : Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫ Spec.map (CommRingCat.ofHom θ) ≫
      Y.fromSpecStalk (genericPoint Y) =
      Spec.map (CommRingCat.ofHom (functionFieldMap q)) ≫ Y.fromSpecStalk (genericPoint Y) := by
    rw [hθ, key, functionFieldMap_fromSpecStalk]
  rw [← Category.assoc, ← Spec.map_comp, cancel_mono] at e
  have := congrArg (fun f => f.hom) (Spec.map_injective e)
  simpa using this

/-- If `φ` restricts to an isomorphism `f⁻¹(V) ≅ f_Y⁻¹(V)` and `y ∈ f_Y⁻¹(V)`, then the inverse
of `φ` is an isomorphism near `y`. -/
private theorem isIsoNear_of_mem {X Y Z : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Z) (fY : Y ⟶ Z) (φ : X.RationalMap Y) (ψ : Y.RationalMap X)
    (hψ : RationalMap.IsInverse φ ψ) (V : Z.Opens)
    (ι : (f ⁻¹ᵁ V).toScheme ≅ (fY ⁻¹ᵁ V).toScheme) (g : X.PartialMap Y)
    (hg : g.toRationalMap = φ) (hO : f ⁻¹ᵁ V ≤ g.domain)
    (hgι : X.homOfLE hO ≫ g.hom = ι.hom ≫ (fY ⁻¹ᵁ V).ι)
    {y : Y} (hy : y ∈ (fY ⁻¹ᵁ V)) : RationalMap.IsIsoNear ψ {y} := by
  classical
  haveI : Nonempty (fY ⁻¹ᵁ V).toScheme := ⟨⟨y, hy⟩⟩
  haveI : Nonempty (f ⁻¹ᵁ V).toScheme := ⟨ι.inv ⟨y, hy⟩⟩
  have hd₂ : Dense ((fY ⁻¹ᵁ V : Y.Opens) : Set Y) := (fY ⁻¹ᵁ V).isOpen.dense ⟨y, hy⟩
  have hd₁ : Dense ((f ⁻¹ᵁ V : X.Opens) : Set X) :=
    (f ⁻¹ᵁ V).isOpen.dense ⟨(f ⁻¹ᵁ V).ι (ι.inv ⟨y, hy⟩), Subtype.property _⟩
  let e : X.PartialIso Y := ⟨f ⁻¹ᵁ V, hd₁, fY ⁻¹ᵁ V, hd₂, ι⟩
  have he : e.toRationalMap = φ := by
    rw [← hg, Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
    refine ⟨f ⁻¹ᵁ V, hd₁, le_rfl, hO, ?_⟩
    simp only [Scheme.PartialMap.restrict_hom]
    change X.homOfLE (le_refl (f ⁻¹ᵁ V)) ≫ (ι.hom ≫ (fY ⁻¹ᵁ V).ι) = X.homOfLE hO ≫ g.hom
    rw [hgι, Scheme.homOfLE_rfl, Category.id_comp]
  have hinv : RationalMap.IsInverse φ e.symm.toRationalMap := ⟨e, he, rfl⟩
  have hψe : e.symm.toRationalMap = ψ :=
    (MMP.Positivity.IsBirational.existsUnique_isInverse hψ.isBirational).unique hinv hψ
  refine ⟨fY ⁻¹ᵁ V, f ⁻¹ᵁ V, by simpa using hy, ι.symm, e.symm.toPartialMap, hψe, le_rfl, ?_⟩
  change Y.homOfLE (le_refl (fY ⁻¹ᵁ V)) ≫ (ι.symm.hom ≫ (f ⁻¹ᵁ V).ι) = _
  rw [Scheme.homOfLE_rfl, Category.id_comp]

/-- The discrepancy of a divisor does not depend on the canonical divisor used. -/
private theorem isDiscrepancy_eq {Y' : Scheme.{0}} {sY : Y' ⟶ Spec (.of ℂ)} [IsIntegral Y']
    [IsLocallyNoetherian Y'] [IsNormal Y'] [CompactSpace Y'] [LocallyOfFiniteType sY]
    {n : ℕ} {K K' : Divisor Y'} {Γ : RDivisor Y'} {F : Valuation Y'.functionField ℤᵐ⁰}
    {a a' : ℝ} (h : IsDiscrepancy sY n K Γ F a) (h' : IsDiscrepancy sY n K' Γ F a') :
    a = a' := by
  obtain ⟨-, -, -, E, ω, m, r, L, hEF, -, hw⟩ := h
  obtain ⟨-, -, -, E', ω', m', r', L', hEF', -, hw'⟩ := h'
  exact hw.eq hw' (hEF.trans hEF'.symm)

/-- The centre of a divisor over `Y` lies in any closed set containing the image of the generic
point of its prime divisor. -/
public theorem center_subset_of_genericPoint_mem {Y' : Scheme.{0}} {sY : Y' ⟶ Spec (.of ℂ)}
    [IsIntegral Y'] (E : ProperDivisorOver ℂ sY) {S : Set Y'} (hS : IsClosed S)
    (h : E.f E.E.genericPoint ∈ S) : (E.center : Set Y') ⊆ S := by
  rw [ProperDivisorOver.coe_center]
  rintro _ ⟨x, hx, rfl⟩
  have hsuppE : (E.E.support : Set E.Y) = closure {E.E.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure E.E
  rw [hsuppE] at hx
  have h1 : E.f x ∈ closure {E.f E.E.genericPoint} := by
    have := image_closure_subset_closure_image E.f.continuous ⟨x, hx, rfl⟩
    rwa [Set.image_singleton] at this
  exact closure_minimal (Set.singleton_subset_iff.2 h) hS h1

/-- If `a ∘ θ = b` with `a` injective and `b` surjective, a valuation whose pull-back along `b`
is the pull-back of `ν` along `θ` pulls back along `a` to `ν`. -/
public theorem valuation_comap_eq_of_comp_eq {K L M : Type*} [Field K] [Field L] [Field M]
    (θ : K →+* L) (a : L →+* M) (b : K →+* M) (hab : a.comp θ = b)
    (ha : Function.Injective a) (hb : Function.Surjective b)
    {v : Valuation M ℤᵐ⁰} {ν : Valuation L ℤᵐ⁰} (h : v.comap b = ν.comap θ) :
    v.comap a = ν := by
  refine Valuation.ext fun x => ?_
  obtain ⟨t, ht⟩ := hb (a x)
  obtain rfl : θ t = x := ha (by rw [← RingHom.comp_apply, hab, ht])
  have h1 := congrArg (fun w : Valuation K ℤᵐ⁰ => w t) h
  simp only [Valuation.comap_apply] at h1 ⊢
  rwa [← RingHom.comp_apply, hab]

/-- Let `φ : X ⤏ Y` be a step of the minimal model program for `K + Δ`, with `K` and `K_Y`
canonical divisors of `X` and `Y`. If `K_Y + φ_* Δ` is `ℝ`-Cartier, so is `φ_* K + φ_* Δ`. -/
public theorem IsMMPStep.isCartierCombination_transformDivisor_add
    {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y} (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    {KY : Divisor Y} (hK : K.IsCanonicalDivisor sX n) (hKY : KY.IsCanonicalDivisor sY n)
    (hC : IsCartierCombination
      (Divisor.toRDivisor KY + Mori.RationalMap.transformDivisor φ Δ)) :
    IsCartierCombination (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
      Mori.RationalMap.transformDivisor φ Δ) := by
  classical
  have hc := h.isContractionOfExtremalRay
  have hXn : IsNormalVariety ℂ sX := hc.isNormalVariety_source
  have hYn : IsNormalVariety ℂ sY := h.isNormalVariety
  have hbc := h.isBirationalContractionOver
  haveI : AlgebraicGeometry.IsQuasiProjectiveVariety ℂ sU :=
    h.isProjectiveVariety_base.isQuasiProjectiveVariety
  have hπs : π ≫ sU = sX := hc.comp_eq_source
  have hπYs : (fY ≫ πZ) ≫ sU = sY := by
    rw [Category.assoc, hc.comp_eq_target, h.comp_eq]
  obtain ⟨W₀, p₀, q₀, hpq₀, -, hWln₀, hWn₀, hWc₀, -⟩ :=
    MMP.Mori.RationalMap.IsBirational.exists_isCommonResolution_isRelativelyAmpleCartier_neg sU
      hXn hYn hbc.isGrothendieckProjective hbc.isGrothendieckProjective_target hπs hπYs
      hbc.isBirational hbc.isOver
  haveI := hWln₀
  haveI := hWn₀
  haveI := hWc₀
  have hW₀ : IsNormalVariety ℂ (p₀ ≫ sX) := hpq₀.isNormalVariety
  haveI : IsIntegral W₀ := hW₀.1.toIsIntegral
  haveI : LocallyOfFiniteType (p₀ ≫ sX) := hW₀.1.toLocallyOfFiniteType
  have hWq₀ : IsNormalVariety ℂ (q₀ ≫ sY) := by rwa [hpq₀.comp_eq_comp]
  haveI : LocallyOfFiniteType (q₀ ≫ sY) := hWq₀.1.toLocallyOfFiniteType
  obtain ⟨-, ωY₀, -, -, -, hKY₀, hcanY₀, -⟩ :=
    exists_forms_of_isCommonResolution'' hXn hYn hbc hpq₀ hK
  have hcanφK : (show Divisor Y from Mori.RationalMap.transformDivisor φ K).IsCanonicalDivisor
      sY n := hKY₀ ▸ hcanY₀
  exact isCartierCombination_of_isCanonicalDivisor hYn hcanφK hKY hC

end Helpers

/-- Let `φ : X ⤏ Y` be a step of the minimal model program for `K + Δ` over `U`, where `K` is a
canonical divisor of `X`, let `ψ` be an inverse of `φ`, let `θ : ℂ(Y) → ℂ(X)` be the
identification of function fields induced by `φ`, and let `ν` be a divisor of `ℂ(X)`. Let `E` be a
divisor over `Y` realizing `ν ∘ θ`, with centre `E.center` having generic point `y`, and suppose
`ψ` is not an isomorphism near `y`. If `a = a_ℓ(ν, X, Δ)` and `b = a_ℓ(ν, Y, φ_* Δ)`, computed
with a canonical divisor `K_Y` of `Y`, then `a < b`. -/
@[mmp "lem_bcv_scaling_step_discrepancy_strict"]
public theorem IsMMPStep.lt_of_isLogDiscrepancy_of_not_isIsoNear
    {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y} (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    {ψ : Y.RationalMap X} (hψ : RationalMap.IsInverse φ ψ)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {ν : Valuation X.functionField ℤᵐ⁰} (E : Flips.ProperDivisorOver ℂ sY)
    (hE : E.valuation = ν.comap θ) {y : Y} (hy : IsGenericPoint y (E.center : Set Y))
    (hψy : ¬ RationalMap.IsIsoNear ψ {y})
    {KY : Divisor Y} {a b : ℝ} (ha : Flips.IsLogDiscrepancy sX n K Δ ν a)
    (hb : Flips.IsLogDiscrepancy sY n KY (RationalMap.transformDivisor φ Δ) (ν.comap θ) b) :
    a < b := by
  classical
  obtain ⟨a₀, ha₀, rfl⟩ := ha
  obtain ⟨b₀, hb₀, rfl⟩ := hb
  have hXn : IsNormalVariety ℂ sX := h.isContractionOfExtremalRay.isNormalVariety_source
  have hYn : IsNormalVariety ℂ sY := h.isNormalVariety
  have hbc := h.isBirationalContractionOver
  have hK : K.IsCanonicalDivisor sX n := ha₀.1
  haveI : AlgebraicGeometry.IsQuasiProjectiveVariety ℂ sU :=
    h.isProjectiveVariety_base.isQuasiProjectiveVariety
  have hCart := h.isCartierCombination_transformDivisor_add hK hb₀.1 hb₀.2.1
  obtain ⟨W, p, q, hpq, hsm, hh, hWln, hWn, hWc, pD, qD, ZE, hpD, hqD, hEeff, hsupp, hfiso,
    hfYiso, ι, g, hg, hO, hgι⟩ := h.exists_isCommonResolution hCart
  haveI := hWln
  haveI := hWn
  haveI := hWc
  have hW : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : LocallyOfFiniteType (p ≫ sX) := hW.1.toLocallyOfFiniteType
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rwa [hss]
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hfy : fY y ∈ (ZE : Set Z) := by
    by_contra hnot
    exact hψy (isIsoNear_of_mem f fY φ ψ hψ ZE.compl ι g hg hO hgι (y := y) hnot)
  obtain ⟨D₁, hD₁v, hn₁, hb₁, hp₁, hD₁Y⟩ :=
    ProperDivisorOver.exists_comap_functionFieldMap_valuation_eq hYn.1 q hWq.1
      hpq.isBirationalMorphism_snd E
  have hcen : q (D₁.f D₁.E.genericPoint) = y := by
    have := MMP.Positivity.DivisorOver.map_genericPoint_eq_of_valuation_eq hYn.1
      (D := (⟨D₁.Y, D₁.f ≫ q, hn₁, hb₁, D₁.E⟩ : DivisorOver ℂ sY)) (D' := E.toDivisorOver) hD₁Y
    rw [hy.eq (isGenericPoint_map_genericPoint E)]
    exact this
  have hwsupp : D₁.f D₁.E.genericPoint ∈ (((pD - qD).supp : Set W)) := by
    rw [hsupp]
    show (p ≫ f) (D₁.f D₁.E.genericPoint) ∈ (ZE : Set Z)
    rw [hh]
    show fY (q (D₁.f D₁.E.genericPoint)) ∈ (ZE : Set Z)
    rw [hcen]
    exact hfy
  have hcenter : (D₁.center : Set W) ⊆ (((pD - qD).supp : Set W)) :=
    center_subset_of_genericPoint_mem D₁ (pD - qD).supp.isClosed hwsupp
  obtain ⟨D₂, hD₂v, hD₂c⟩ := exists_properDivisorOver_of_eq'' hss D₁
  obtain ⟨m₁, r₁, L₁, L₁', hL₁, hD₁eq, hpb₁, hG₁⟩ := id hpD
  obtain ⟨m₂, r₂, L₂, L₂', hL₂, hD₂eq, hpb₂, hG₂⟩ := id hqD
  have hL₁c : ∀ j, (L₁' j).IsCartier := fun j =>
    Divisor.IsPullback.isCartier (hpb₁ j).2 (hL₁ j)
  have hL₂c : ∀ j, (L₂' j).IsCartier := fun j =>
    Divisor.IsPullback.isCartier (hpb₂ j).2 (hL₂ j)
  obtain ⟨μ, hμ⟩ := exists_isMultiplicityAlong'' (G := pD - qD) (r := Fin.append r₁ (-r₂))
    (L := Fin.append L₁' L₂') (F := D₁.valuation) (E := D₂) hW
    (by rw [← hD₂v]; exact hasNonemptyCenter_valuation'' D₂) hD₂v
    (Fin.addCases (fun j => by simpa using hL₁c j) (fun j => by simpa using hL₂c j)) (by
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.neg_apply, neg_smul,
        Finset.sum_neg_distrib, ← hG₁, ← hG₂]
      exact sub_eq_add_neg _ _)
  haveI : IsNoetherian W := ⟨⟩
  haveI : LocallyOfFinitePresentation (p ≫ sX) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  haveI hWsm : Smooth (p ≫ sX) := (MMP.Mori.isSmoothScheme_iff _).mp hsm
  haveI : IsSmoothVariety ℂ (p ≫ sX) := @IsSmoothVariety.mk ℂ _ W (p ≫ sX) hW.1 hWsm
  have hμpos : 0 < μ :=
    IsMultiplicityAlong.pos_of_center_subset_supp (sX := p ≫ sX) hμ hEeff
      (by rw [hD₂c]; exact hcenter)
  obtain ⟨h', hinv, hcomp⟩ := hpq.exists_isInverse_compHom
  have hθp : (functionFieldMap p).comp θ = functionFieldMap q :=
    functionFieldMap_comp_eq p q h' hinv hcomp θ hθ
  have hD₁ν : D₁.valuation.comap (functionFieldMap q) = ν.comap θ := hD₁v.trans hE
  have hνW : D₁.valuation.comap (functionFieldMap p) = ν :=
    valuation_comap_eq_of_comp_eq θ _ _ hθp
      hpq.isBirationalMorphism_fst.functionFieldMap_bijective.1
      hpq.isBirationalMorphism_snd.functionFieldMap_bijective.2 hD₁ν
  obtain ⟨ωX, ωY, hωX0, hωY0, hKX, hKY, hcanY, hωpq⟩ :=
    exists_forms_of_isCommonResolution'' hXn hYn hbc hpq hK
  subst hKX
  rw [← hKY] at hqD
  have hX' : IsLogDiscrepancy sX n (divisorOfForm ωX) Δ
      (D₁.valuation.comap (functionFieldMap p)) (1 + a₀) := by
    rw [hνW]
    exact ⟨a₀, ha₀, rfl⟩
  obtain ⟨a₃, h3, e3⟩ :=
    (MMP.Mori.IsCommonResolution.isLogDiscrepancy_iff_isLogDiscrepancy_add hXn hYn hpq hωX0 hωY0
      hK hcanY hωpq hpD hqD hμ (1 + a₀)).mp hX'
  rw [hD₁ν] at h3
  linarith [isDiscrepancy_eq hb₀ h3]

end MMP.BCHM
