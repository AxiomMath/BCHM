module
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.IsoNear
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepSequenceComposite
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepSequenceTransform
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepCommonResolution
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CommonResolutionLogDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.PositiveMultiplicityCentre
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.OpenIsoDiscrepancy
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardValuation
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepPrimeDivisors
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyExistence
public import MMP.AlgebraicGeometry.Divisor.Negativity.ProperBirational

/-!
# Non-isomorphisms near a subset persist along steps of the minimal model program

Let `X₀ = X ⤏ X₁ ⤏ ⋯ ⤏ X_N` be a finite sequence of steps `φᵢ : Xᵢ ⤏ Xᵢ₊₁` of the
`(K_X + Δ)`-minimal model program over `U`, and let `Z ⊆ Xᵢ` be a subset such that `φᵢ` is not
an isomorphism near `Z`. Then for every `j` with `i < j ≤ N` the composite
`ψᵢⱼ = φ_{j-1} ∘ ⋯ ∘ φᵢ` is not an isomorphism near `Z` either.

Since `φᵢ` is not an isomorphism near `Z`, there is a divisor `ν` over `Xᵢ` whose centre meets
`Z` and whose log discrepancy strictly increases under `φᵢ`; log discrepancies never decrease
under the later steps, so `a_ℓ(ν, Xᵢ, Δᵢ) < a_ℓ(ν, Xⱼ, Δⱼ)`. If `ψᵢⱼ` restricted to an
isomorphism `O ≅ O'` of opens with `Z ⊆ O`, the generic point of the centre of `ν` would lie in
`O`, and `ψᵢⱼ` would identify `(O, Δᵢ|_O)` with `(O', Δⱼ|_{O'})`, forcing the two log
discrepancies to agree.

## Main results

* `MMPSequence.not_isIsoNear_composite`: if `φᵢ` is not an isomorphism near `Z`, then neither is
  `ψᵢⱼ`, for `i < j ≤ N`.

## Implementation notes

* The models are indexed from `0`, as in `MMPSequence`: the indices `1 ≤ i ≤ N` and
  `i < j ≤ N + 1` of [BCHM] become `i < j ≤ N`, the step `φᵢ` is `S.φ i` and the composite
  `ψᵢⱼ` is `S.composite i j`.
* [BCHM] takes `Z = Sᵢ`, the transform on `Xᵢ` of a prime divisor `S` of `X` whose transforms are
  all prime divisors. The argument uses only that `φᵢ` is not an isomorphism near `Z`, so the
  statement is made for an arbitrary subset `Z ⊆ Xᵢ`; the statement of [BCHM] is the case
  `Z = Sᵢ` (the support of the prime divisor `Sᵢ`).
* The base field is `ℂ`, as in [BCHM]: the argument uses a smooth common resolution of the step
  `φᵢ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/
open CategoryTheory AlgebraicGeometry
open scoped WithZero

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Fourfold

section Aux

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_aux' {X' Y' : Scheme.{u}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{u}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- `toRDivisor` is injective. -/
private theorem toRDivisor_injective_aux' {X' : Scheme.{u}} {D D' : Divisor X'}
    (h : Divisor.toRDivisor D = Divisor.toRDivisor D') : D = D' := by
  refine Finsupp.ext fun P => ?_
  have h2 : ((D.coeff P : ℤ) : ℝ) = ((D'.coeff P : ℤ) : ℝ) := by
    have := congrArg (fun E : RDivisor X' => E.coeff P) h
    simpa only [Divisor.coeff_toRDivisor] using this
  exact Int.cast_injective h2

section Forms

open MMP.Flips

variable {k : Type u} [Field k] [PerfectField k] {X' Y' : Scheme.{u}} {sX' : X' ⟶ Spec (.of k)}
  [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType sX']
  [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y'] [CompactSpace Y']

open MMP.Positivity in
/-- For a proper birational morphism `f : Y → X` of normal varieties of dimension `n` and a
canonical divisor `K_Y` of `Y`, there is a nonzero rational top form `ω` on `X` with
`div_Y(f^*ω) = K_Y` and `div_X(ω) = f_* K_Y`. -/
private theorem exists_divisorOfForm_eq_transformDivisor_aux' (hX : IsNormalVariety k sX')
    {f : Y' ⟶ X'} [LocallyOfFiniteType (f ≫ sX')] (hY : IsNormalVariety k (f ≫ sX')) [IsProper f]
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
normal varieties of dimension `n` over a perfect field, `(W, p, q)` a common resolution and `K`
a canonical divisor of `X`. Then there are nonzero rational top forms `ω_X`, `ω_Y` with
`K = div ω_X`, `φ_* K = div ω_Y` a canonical divisor of `Y`, and
`div (p^* ω_X) = div (q^* ω_Y)`. -/
private theorem exists_forms_of_isCommonResolution_aux' {U W : Scheme.{u}} {sY : Y' ⟶ Spec (.of k)}
    [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    {p : W ⟶ X'} {q : W ⟶ Y'} [LocallyOfFiniteType (p ≫ sX')] [LocallyOfFiniteType (q ≫ sY)]
    (hX : IsNormalVariety k sX') (hY : IsNormalVariety k sY) {π : X' ⟶ U} {πY : Y' ⟶ U}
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
  have hWp : IsNormalVariety k (p ≫ sX') := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX' := hpq.comp_eq_comp
  have hWq : IsNormalVariety k (q ≫ sY) := by rwa [hss]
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
  obtain ⟨ωY, hωY0, hωYdiv, hωYpb⟩ := exists_divisorOfForm_eq_transformDivisor_aux' hY hWq
    hpq.isBirationalMorphism_snd hnY hKWq
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sY hY hnY
  have hcanY : (divisorOfForm ωY).IsCanonicalDivisor sY n :=
    hK₀.of_linearlyEquivalent (by
      simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hωY0)
  have hKY : divisorOfForm ωY = Mori.RationalMap.transformDivisor φ K := by
    apply toRDivisor_injective_aux'
    have h1 := hpq.transformDivisor_snd_eq hX hY hφ
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX' p ω)))
    rw [transformDivisor_toRDivisor_aux', transformDivisor_toRDivisor_aux', hpush, hKω] at h1
    rw [hωYdiv, h1, transformDivisor_toRDivisor_aux']
  exact ⟨ω, ωY, hω0, hωY0, hKω, hKY, hcanY, hωYpb.symm⟩

end Forms

section Presentation

open MMP.Flips

/-- The valuation `ord_E` of a divisor `(Y, f, E)` over `X` has nonempty centre on `X`. -/
private theorem hasNonemptyCenter_valuation_aux' {k : Type u} [Field k] {X' : Scheme.{u}}
    {sX' : X' ⟶ Spec (.of k)} [IsIntegral X'] (E : ProperDivisorOver k sX') :
    HasNonemptyCenter k sX' E.valuation := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  refine ⟨⟨E.Y, E.f ≫ sX', E.isNormalVariety, E.E,
    functionFieldAlgEquiv sX' E.f E.isBirationalMorphism.functionFieldMap_bijective, ?_⟩, E, rfl⟩
  rfl

variable {k : Type u} [Field k] {X' : Scheme.{u}} {sX' : X' ⟶ Spec (.of k)}
  [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType sX']

/-- Every presentation `G = ∑ r_j L_j` by Cartier divisors and every divisor `E` over `X`
realizing `F` compute some multiplicity `mult_F(G)`: the pull-backs of the `L_j` to `E.Y` exist. -/
private theorem exists_isMultiplicityAlong_aux' {G : RDivisor X'} {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor X'} {F : Valuation X'.functionField ℤᵐ⁰} {E : ProperDivisorOver k sX'}
    (hX : IsNormalVariety k sX') (hF : HasNonemptyCenter k sX' F) (hE : E.valuation = F)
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

/-- The discrepancy of a divisor over `X` does not depend on the canonical divisor chosen. -/
private theorem isDiscrepancy_eq_of_canonical [PerfectField k] {n : ℕ} {K K' : Divisor X'}
    {D : RDivisor X'} {F : Valuation X'.functionField ℤᵐ⁰} {a a' : ℝ}
    (h : IsDiscrepancy sX' n K D F a) (h' : IsDiscrepancy sX' n K' D F a') : a = a' := by
  obtain ⟨-, -, -, E₁, ω₁, m₁, r₁, L₁, hE₁, -, hw₁⟩ := h
  obtain ⟨-, -, -, E₂, ω₂, m₂, r₂, L₂, hE₂, -, hw₂⟩ := h'
  exact hw₁.eq hw₂ (hE₁.trans hE₂.symm)

/-- The log discrepancy of a divisor over `X` does not depend on the canonical divisor chosen. -/
private theorem isLogDiscrepancy_eq_of_canonical [PerfectField k] {n : ℕ} {K K' : Divisor X'}
    {D : RDivisor X'} {F : Valuation X'.functionField ℤᵐ⁰} {b b' : ℝ}
    (h : IsLogDiscrepancy sX' n K D F b) (h' : IsLogDiscrepancy sX' n K' D F b') : b = b' := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨a', ha', rfl⟩ := h'
  rw [isDiscrepancy_eq_of_canonical ha ha']

/-- A log discrepancy computed with some canonical divisor is the log discrepancy computed with
any canonical divisor `K'` for which `K' + D` is `ℝ`-Cartier. -/
private theorem isLogDiscrepancy_of_canonical [PerfectField k] {n : ℕ} {K K' : Divisor X'}
    {D : RDivisor X'} {F : Valuation X'.functionField ℤᵐ⁰} {b : ℝ}
    (hX : IsNormalVariety k sX') (h : IsLogDiscrepancy sX' n K D F b)
    (hK' : K'.IsCanonicalDivisor sX' n) (hK'D : IsCartierCombination (Divisor.toRDivisor K' + D)) :
    IsLogDiscrepancy sX' n K' D F b := by
  obtain ⟨a, ⟨-, -, ⟨-, E, hE⟩, -⟩, -⟩ := id h
  obtain ⟨b', hb'⟩ := MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor
    hX hK' hK'D E
  rw [hE] at hb'
  rw [isLogDiscrepancy_eq_of_canonical h hb']
  exact hb'

end Presentation

section Comp

open MMP.Flips

private theorem fromFunctionField_comp_partialMap {X Y Z : Scheme.{0}} [IsIntegral X]
    [IsIntegral Y] (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      f.fromFunctionField) :
    (f.comp g).fromFunctionField = Spec.map (CommRingCat.ofHom θ) ≫ g.fromFunctionField := by
  have hB : genericPoint Y ∈ g.domain :=
    Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense g.dense_domain
  have hD : genericPoint X ∈ (f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain) :=
    Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense (f.comp g).dense_domain
  have hA : genericPoint X ∈ f.domain :=
    Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense f.dense_domain
  rw [Helpers_lem_voc_sections_non_positive.partialMap_fromFunctionField_eq' (f.comp g) hD,
    Helpers_lem_voc_sections_non_positive.partialMap_fromFunctionField_eq' g hB]
  have key : (f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain).fromSpecStalkOfMem (genericPoint X) hD ≫
      (f.domain.ι.isoImage (f.hom ⁻¹ᵁ g.domain)).inv ≫ f.hom ∣_ g.domain =
      Spec.map (CommRingCat.ofHom θ) ≫ g.domain.fromSpecStalkOfMem (genericPoint Y) hB := by
    rw [← cancel_mono g.domain.ι]
    simp only [Category.assoc, morphismRestrict_ι, Scheme.Opens.fromSpecStalkOfMem_ι]
    rw [hθ, Helpers_lem_voc_sections_non_positive.partialMap_fromFunctionField_eq' f hA]
    have e1 := Scheme.Hom.isoImage_inv_ι f.domain.ι (f.hom ⁻¹ᵁ g.domain)
    have hAB : (f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain).fromSpecStalkOfMem (genericPoint X) hD ≫
        (Scheme.Hom.isoImage f.domain.ι (f.hom ⁻¹ᵁ g.domain)).inv ≫ (f.hom ⁻¹ᵁ g.domain).ι =
        f.domain.fromSpecStalkOfMem (genericPoint X) hA := by
      rw [← cancel_mono f.domain.ι]
      simp only [Category.assoc]
      rw [e1]
      exact (Scheme.Opens.fromSpecStalkOfMem_ι (f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain) _ hD).trans
        (Scheme.Opens.fromSpecStalkOfMem_ι f.domain _ hA).symm
    simpa only [Category.assoc] using congrArg (· ≫ f.hom) hAB
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.hom) key).trans (Category.assoc _ _ _))

/-- The point `Spec k(X) ⟶ Z` of a composite `g ∘ f` is `Spec k(X) ⟶ Spec k(Y) ⟶ Z`. -/
private theorem fromFunctionField_comp {X Y Z : Scheme.{0}} [IsIntegral X]
    [IsIntegral Y] (f : X.RationalMap Y) [f.IsDominant] (g : Y.RationalMap Z)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      f.fromFunctionField) :
    (f.comp g).fromFunctionField = Spec.map (CommRingCat.ofHom θ) ≫ g.fromFunctionField := by
  have hg : g = g.representative.toRationalMap := g.toRationalMap_representative.symm
  rw [hg, Scheme.RationalMap.comp_def, Scheme.RationalMap.fromFunctionField_toRationalMap,
    Scheme.RationalMap.fromFunctionField_toRationalMap]
  refine fromFunctionField_comp_partialMap f.representative _ θ ?_
  rw [hθ, ← Scheme.RationalMap.fromFunctionField_toRationalMap, f.toRationalMap_representative]

/-- The point `Spec k(X) ⟶ X` of the identity map is the generic point. -/
private theorem fromFunctionField_id {X : Scheme.{0}} [IsIntegral X] :
    (Scheme.RationalMap.id X).fromFunctionField = X.fromSpecStalk (genericPoint X) := by
  have h1 := MMP.Flips.RationalMap.fromFunctionField_compHom (Scheme.RationalMap.id X) (𝟙 X)
  rw [Scheme.RationalMap.id_compHom,
    Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom'] at h1
  simpa using h1.symm

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ : RDivisor X}

/-- Each step of a sequence is a dominant rational map. -/
private theorem phi_isDominant (S : MMPSequence sX sU π d K Δ) {m : ℕ} (hm : m < S.N) :
    (S.φ m).IsDominant := by
  have hb : Mori.RationalMap.IsBirational (S.φ m) := by
    rcases (S.isMMPStep m hm).divisorial_or_flip with ⟨-, -, h⟩ | h
    · exact h.1
    · exact h.isFlip.isModificationOf.1
  obtain ⟨e, he⟩ := hb
  rw [← he]
  haveI : IsDominant e.toPartialMap.hom := by
    change IsDominant (e.iso.hom ≫ e.target.ι)
    haveI : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
    infer_instance
  exact inferInstanceAs (e.toPartialMap.toRationalMap.IsDominant)

/-- The composite of a sequence of steps starts with the first step. -/
private theorem composite_succ (S : MMPSequence sX sU π d K Δ) {i j : ℕ} (hij : i < j)
    (hj : j ≤ S.N) :
    haveI := phi_isDominant S (lt_of_lt_of_le hij hj)
    S.composite i j hij.le hj = (S.φ i).comp (S.composite (i+1) j hij hj) := by
  unfold MMPSequence.composite
  rw [Nat.decreasingInduction_succ_left]

private theorem composite_self (S : MMPSequence sX sU π d K Δ) {j : ℕ} (hj : j ≤ S.N) :
    S.composite j j le_rfl hj = Scheme.RationalMap.id _ := by
  unfold MMPSequence.composite
  rw [Nat.decreasingInduction_self]

/-- The ring homomorphisms inducing a composite are composites of those inducing the first step
and the rest. -/
private theorem composite_theta_succ (S : MMPSequence sX sU π d K Δ) {i j : ℕ} (hij : i < j)
    (hj : j ≤ S.N) (θi : (S.Y i).functionField →+* (modelSeq X S.Y i).functionField)
    (hθi : Spec.map (CommRingCat.ofHom θi) ≫ (S.Y i).fromSpecStalk (genericPoint (S.Y i)) =
      (S.φ i).fromFunctionField)
    (Θ' : (modelSeq X S.Y j).functionField →+* (S.Y i).functionField)
    (hΘ' : Spec.map (CommRingCat.ofHom Θ') ≫
      (modelSeq X S.Y j).fromSpecStalk (genericPoint (modelSeq X S.Y j)) =
      (S.composite (i+1) j hij hj).fromFunctionField) :
    Spec.map (CommRingCat.ofHom (θi.comp Θ')) ≫
      (modelSeq X S.Y j).fromSpecStalk (genericPoint (modelSeq X S.Y j)) =
      (S.composite i j hij.le hj).fromFunctionField := by
  haveI := phi_isDominant S (lt_of_lt_of_le hij hj)
  have h1 := fromFunctionField_comp (S.φ i) (S.composite (i+1) j hij hj) θi hθi
  rw [composite_succ S hij hj, h1, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact congrArg (fun m => Spec.map (CommRingCat.ofHom θi) ≫ m) hΘ'

end Comp

section Step

open MMP.Flips

variable {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
  {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
  {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
  {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
  {φ : X.RationalMap Y}

/-- **A step of the minimal model program on a common resolution.** For a step `φ : X ⤏ Y` of
the `(K + Δ)`-minimal model program with `Y` `ℚ`-factorial, `φ_* K` is a canonical divisor of
`Y`; the log discrepancy of a divisor does not decrease along `φ` (it increases by
`mult_ν(E) ≥ 0`); and if `φ` is not an isomorphism near `T ⊆ X`, there is a divisor over `X`
whose centre meets `T` and whose log discrepancy increases strictly. -/
private theorem step_core (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    (hQ : IsQFactorial sY) (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField) :
    Divisor.IsCanonicalDivisor sY n (Mori.RationalMap.transformDivisor φ K) ∧
    (∀ (v : Valuation X.functionField ℤᵐ⁰) (b : ℝ), IsLogDiscrepancy sX n K Δ v b →
      ∃ μ : ℝ, 0 ≤ μ ∧ IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
        (Mori.RationalMap.transformDivisor φ Δ) (v.comap θ) (b + μ)) ∧
    (∀ T : Set X, ¬ Mori.RationalMap.IsIsoNear φ T → ∃ D : ProperDivisorOver ℂ sX,
      (∃ x ∈ T, x ∈ (D.center : Set X)) ∧ ∀ b : ℝ, IsLogDiscrepancy sX n K Δ D.valuation b →
        ∃ μ : ℝ, 0 < μ ∧ IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
          (Mori.RationalMap.transformDivisor φ Δ) (D.valuation.comap θ) (b + μ)) := by
  classical
  have hXn : IsNormalVariety ℂ sX := h.isContractionOfExtremalRay.isNormalVariety_source
  have hYn : IsNormalVariety ℂ sY := h.isNormalVariety
  have hK : K.IsCanonicalDivisor sX n := h.isLogCanonical.2.1
  obtain ⟨W, p, q, hpq, hsm, hfpq, hWl, hWnorm, hWc, pD, qD, ZE, hpD, hqD, heff, hsupp, hfiso,
    hfYiso, ι, g, hg, hO, hgO⟩ := h.exists_isCommonResolution (hQ.isCartierCombination _)
  haveI := hWl
  haveI := hWnorm
  haveI := hWc
  have hWv : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWv.1.toIsIntegral
  haveI : LocallyOfFiniteType (p ≫ sX) := hWv.1.toLocallyOfFiniteType
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  haveI : LocallyOfFiniteType (q ≫ sY) := by rw [hss]; infer_instance
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  obtain ⟨ωX, ωY, hωX0, hωY0, hωXK, hKY, hKYc, hωpq⟩ :=
    exists_forms_of_isCommonResolution_aux' hXn hYn h.isBirationalContractionOver hpq hK
  subst hωXK
  obtain ⟨hh, hinv, hq⟩ := hpq.exists_isInverse_compHom
  have hqD' : IsRCartierPullback q (Divisor.toRDivisor (divisorOfForm ωY) +
      Mori.RationalMap.transformDivisor φ Δ) qD := by rwa [hKY]
  have hcan : Divisor.IsCanonicalDivisor sY n
      (Mori.RationalMap.transformDivisor φ (divisorOfForm ωX)) := by
    rwa [← hKY]
  have key : ∀ (D₁ : ProperDivisorOver ℂ (p ≫ sX)) (v : Valuation X.functionField ℤᵐ⁰),
      D₁.valuation.comap (functionFieldMap p) = v →
      ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor W) (μ : ℝ),
        IsMultiplicityAlong (p ≫ sX) (pD - qD) r L D₁.valuation D₁ μ ∧ 0 ≤ μ ∧
        ∀ b : ℝ, IsLogDiscrepancy sX n (divisorOfForm ωX) Δ v b →
          IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ (divisorOfForm ωX))
            (Mori.RationalMap.transformDivisor φ Δ) (v.comap θ) (b + μ) := by
    intro D₁ v hDν
    have hDθ : D₁.valuation.comap (functionFieldMap q) = v.comap θ := by
      ext y
      have hy := Helpers_lem_voc_sections_non_positive.functionFieldMap_apply_eq_of_ht φ p q hh
        hinv hq θ hθ y
      rw [← hDν]
      change D₁.valuation (functionFieldMap q y) = D₁.valuation (functionFieldMap p (θ y))
      rw [hy]
    obtain ⟨m₁, r₁, L₁, L₁', hL₁, hD₁eq, hpb₁, hG₁⟩ := id hpD
    obtain ⟨m₂, r₂, L₂, L₂', hL₂, hD₂eq, hpb₂, hG₂⟩ := id hqD'
    have hL₁c : ∀ j, (L₁' j).IsCartier := fun j => by
      obtain ⟨hB, hp⟩ := hpb₁ j
      rw [← Divisor.IsPullback.pullback_eq (hL₁ j) hp]
      exact Divisor.IsCartier.isCartier_pullback (hL₁ j) p hB
    have hL₂c : ∀ j, (L₂' j).IsCartier := fun j => by
      obtain ⟨hB, hp⟩ := hpb₂ j
      rw [← Divisor.IsPullback.pullback_eq (hL₂ j) hp]
      exact Divisor.IsCartier.isCartier_pullback (hL₂ j) q hB
    obtain ⟨μ, hμ⟩ := exists_isMultiplicityAlong_aux' (G := pD - qD) (r := Fin.append r₁ (-r₂))
      (L := Fin.append L₁' L₂') (E := D₁) hWv (hasNonemptyCenter_valuation_aux' D₁) rfl
      (Fin.addCases (fun j => by simpa using hL₁c j) (fun j => by simpa using hL₂c j)) (by
        simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.neg_apply, neg_smul,
          Finset.sum_neg_distrib, ← hG₁, ← hG₂]
        exact sub_eq_add_neg _ _)
    refine ⟨_, _, _, μ, hμ, hμ.nonneg (DivisorWithCoeffs.isEffective_iff_nonneg.1 heff), ?_⟩
    intro b hb
    have hb2 : IsLogDiscrepancy sX n (divisorOfForm ωX) Δ
        (D₁.valuation.comap (functionFieldMap p)) b := by
      rwa [hDν]
    have h3 := (MMP.Mori.IsCommonResolution.isLogDiscrepancy_iff_isLogDiscrepancy_add hXn hYn hpq
      hωX0 hωY0 hK hKYc hωpq hpD hqD' hμ b).mp hb2
    rwa [hDθ, hKY] at h3
  refine ⟨hcan, ?_, ?_⟩
  · intro v b hb
    obtain ⟨a, ⟨-, -, -, E₀, -, -, -, -, hE₀, -, -⟩, -⟩ := id hb
    obtain ⟨D₁, hD₁, -⟩ := ProperDivisorOver.exists_comap_functionFieldMap_valuation_eq hXn.1 p
      hWv.1 hpq.isBirationalMorphism_fst E₀
    obtain ⟨m, r, L, μ, -, hμ0, hlog⟩ := key D₁ v (hD₁.trans hE₀)
    exact ⟨μ, hμ0, hlog b hb⟩
  · intro T hT
    have hex : ∃ x ∈ T, f x ∈ (ZE : Set Z) := by
      by_contra hcon
      push Not at hcon
      exact hT ⟨f ⁻¹ᵁ ZE.compl, fY ⁻¹ᵁ ZE.compl, fun x hx => hcon x hx, ι, g, hg, hO, hgO⟩
    obtain ⟨x, hxT, hxZE⟩ := hex
    have hsurj : Function.Surjective p := by
      refine Set.range_eq_univ.1 ?_
      rw [← p.isClosedMap.isClosed_range.closure_eq]
      exact (IsDominant.denseRange (f := p)).closure_range
    obtain ⟨w, rfl⟩ := hsurj x
    have hwsupp : w ∈ ((pD - qD).supp : Set W) := by
      rw [hsupp]; exact hxZE
    obtain ⟨P₀, hP₀, hwP₀⟩ := DivisorWithCoeffs.mem_supp_iff.1 hwsupp
    let E_W : ProperDivisorOver ℂ (p ≫ sX) :=
      ⟨DivisorOver.ofPrimeDivisor ℂ hWv P₀, (inferInstance : IsProper (𝟙 W))⟩
    have hEval : E_W.valuation = P₀.divisorialValuation := Valuation.ext fun g => by
      change P₀.divisorialValuation (functionFieldMap (𝟙 W) g) = _
      rw [functionFieldMap_id_apply]
    let D : ProperDivisorOver ℂ sX :=
      ⟨⟨W, p, hWv, hpq.isBirationalMorphism_fst, P₀⟩, (inferInstance : IsProper p)⟩
    have hDν : E_W.valuation.comap (functionFieldMap p) = D.valuation := by
      rw [hEval]; rfl
    refine ⟨D, ⟨p w, hxT, ?_⟩, ?_⟩
    · rw [ProperDivisorOver.coe_center]
      exact ⟨w, hwP₀, rfl⟩
    · intro b hb
      obtain ⟨m, r, L, μ, hμ, hμ0, hlog⟩ := key E_W D.valuation hDν
      haveI : IsSmoothVariety ℂ (p ≫ sX) := by
        haveI : Smooth (p ≫ sX) := (MMP.Mori.isSmoothScheme_iff _).mp hsm
        haveI := hWv.1
        exact ⟨⟩
      have hcenter : (E_W.center : Set W) ⊆ ((pD - qD).supp : Set W) := by
        rw [ProperDivisorOver.coe_center]
        rintro _ ⟨y, hy, rfl⟩
        exact DivisorWithCoeffs.mem_supp_iff.2 ⟨P₀, hP₀, hy⟩
      exact ⟨μ, IsMultiplicityAlong.pos_of_center_subset_supp hμ heff hcenter, hlog b hb⟩

/-- A ring isomorphism `θ : k(Y) → k(X)` inducing `m : Spec k(X) ⟶ Y`, read off a pair
`p : A ⟶ X`, `q : A ⟶ Y` inducing isomorphisms of function fields along which `m` is `q`. -/
private theorem exists_ringHom_of_specMap' {X Y A : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral A] (m : Spec X.functionField ⟶ Y) (p : A ⟶ X) (q : A ⟶ Y) [IsDominant p]
    [IsDominant q] (hp : Function.Bijective (functionFieldMap p))
    (hq : Function.Bijective (functionFieldMap q))
    (hA : Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫ m =
      A.fromSpecStalk (genericPoint A) ≫ q) :
    ∃ θ : Y.functionField →+* X.functionField, Function.Bijective θ ∧
      Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) = m := by
  let ep := RingEquiv.ofBijective (functionFieldMap p) hp
  let θ : Y.functionField →+* X.functionField := ep.symm.toRingHom.comp (functionFieldMap q)
  have hθ' : (functionFieldMap p).comp θ = functionFieldMap q :=
    RingHom.ext fun s => ep.apply_symm_apply _
  have : IsIso (CommRingCat.ofHom (functionFieldMap p)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hp
  refine ⟨θ, ep.symm.bijective.comp hq, ?_⟩
  rw [← cancel_epi (Spec.map (CommRingCat.ofHom (functionFieldMap p))), hA, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, hθ']
  exact functionFieldMap_fromSpecStalk q

/-- The function fields of the source and target of a step are identified through the step: there
is a ring isomorphism `θ : k(Y) → k(X)` inducing `φ` at the generic points. -/
private theorem exists_theta (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    (hQ : IsQFactorial sY) :
    ∃ θ : Y.functionField →+* X.functionField, Function.Bijective θ ∧
      Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
        φ.fromFunctionField := by
  obtain ⟨W, p, q, hpq, -, -, hWl, hWnorm, hWc, -⟩ :=
    h.exists_isCommonResolution (hQ.isCartierCombination _)
  haveI := hWl
  haveI := hWnorm
  haveI := hWc
  have hWv : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWv.1.toIsIntegral
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  obtain ⟨hh, hinv, hq⟩ := hpq.exists_isInverse_compHom
  exact exists_ringHom_of_specMap' φ.fromFunctionField p q
    hpq.isBirationalMorphism_fst.functionFieldMap_bijective
    hpq.isBirationalMorphism_snd.functionFieldMap_bijective
    (Helpers_lem_voc_sections_non_positive.specMap_functionFieldMap_fromFunctionField_of_isInverse'
      φ p q hh hinv hq)

/-- The push-forward of a canonical divisor along a step is canonical. -/
private theorem canonical_transport (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    (hQ : IsQFactorial sY) {K' : Divisor X} (hK' : Divisor.IsCanonicalDivisor sX n K') :
    Divisor.IsCanonicalDivisor sY n (Mori.RationalMap.transformDivisor φ K') := by
  have hc := h.isContractionOfExtremalRay
  have hXn : IsNormalVariety ℂ sX := hc.isNormalVariety_source
  have hYn : IsNormalVariety ℂ sY := h.isNormalVariety
  have hbc := h.isBirationalContractionOver
  obtain ⟨W, p, q, hpq, -, -, hWl, hWnorm, hWc, -⟩ :=
    h.exists_isCommonResolution (hQ.isCartierCombination _)
  haveI := hWl
  haveI := hWnorm
  haveI := hWc
  have hWv : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWv.1.toIsIntegral
  haveI : LocallyOfFiniteType (p ≫ sX) := hWv.1.toLocallyOfFiniteType
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  haveI : LocallyOfFiniteType (q ≫ sY) := by rw [hss]; infer_instance
  obtain ⟨ωX, ωY, -, -, -, hKY, hKYc, -⟩ :=
    exists_forms_of_isCommonResolution_aux' hXn hYn hbc hpq hK'
  rw [← hKY]
  exact hKYc

/-- A step is a map over `ℂ`: at the generic point, `φ` followed by `s_Y` is `s_X`. -/
private theorem step_over (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ) :
    φ.fromFunctionField ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX := by
  have hc := h.isContractionOfExtremalRay
  have hbc := h.isBirationalContractionOver
  have hπs : π ≫ sU = sX := hc.comp_eq_source
  have hπYs : (fY ≫ πZ) ≫ sU = sY := by
    rw [Category.assoc, hc.comp_eq_target, h.comp_eq]
  have hUp := h.isProjectiveVariety_base
  haveI : IsSeparated sU := inferInstance
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  have hover : φ.compHom sY = sX.toRationalMap :=
    calc φ.compHom sY = φ.compHom ((fY ≫ πZ) ≫ sU) := by rw [hπYs]
      _ = (φ.compHom (fY ≫ πZ)).compHom sU :=
        (Helpers_lem_bsl_nef_not_contracted.compHom_comp_eq φ (fY ≫ πZ) sU).symm
      _ = π.toRationalMap.compHom sU := by rw [hbc.isOver]
      _ = (π ≫ sU).toRationalMap := by
        rw [← Scheme.RationalMap.compHom_toRationalMap]
        rfl
      _ = sX.toRationalMap := by rw [hπs]
  have h1 := congrArg Scheme.RationalMap.fromFunctionField hover
  rw [MMP.Flips.RationalMap.fromFunctionField_compHom,
    Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom'] at h1
  exact h1

end Step

section Local

private theorem divisorialValuation_primeDivisorMap'' {Y V : Scheme.{0}} [IsIntegral Y]
    [IsIntegral V] [IsLocallyNoetherian Y] [IsLocallyNoetherian V] [IsNormal Y] [IsNormal V]
    (j : V ⟶ Y) [IsOpenImmersion j] [IsDominant j] (E' : Mori.PrimeDivisor V) :
    Mori.PrimeDivisor.divisorialValuation (OpenWeilRestriction.primeDivisorMap j E') =
      E'.divisorialValuation.comap (functionFieldMap j) := by
  ext g
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [Valuation.comap_apply, Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ hg,
    Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ((map_ne_zero _).2 hg),
    MMP.Positivity.ord_functionFieldMap_of_isIso j E' _
      (OpenWeilRestriction.genericPoint_primeDivisorMap j E').symm]

private theorem isDominant_fromSpecStalkOfMem {X' : Scheme.{0}} [IsIntegral X'] (O : X'.Opens)
    (hηO : genericPoint X' ∈ O) : IsDominant (O.fromSpecStalkOfMem (genericPoint X') hηO) := by
  obtain ⟨c, hc⟩ : ∃ c, X'.fromSpecStalk (genericPoint X') c = genericPoint X' :=
    ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  have e : O.ι ((O.fromSpecStalkOfMem (genericPoint X') hηO) c) = genericPoint X' := by
    rw [← Scheme.Hom.comp_apply, Scheme.Opens.fromSpecStalkOfMem_ι, hc]
  refine ⟨Dense.mono (Set.singleton_subset_iff.mpr ⟨c, rfl⟩) ?_⟩
  rw [dense_iff_closure_eq, O.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,
    Set.image_singleton, e, (genericPoint_spec X').def]
  simp

/-- The ring map `θ` restricted to a local isomorphism. -/
private theorem theta_restrict {X' Y' : Scheme.{0}} [IsIntegral X'] [IsIntegral Y']
    {φ : X'.RationalMap Y'} (θ : Y'.functionField →+* X'.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y'.fromSpecStalk (genericPoint Y') =
      φ.fromFunctionField)
    {O : X'.Opens} {O' : Y'.Opens} (ι : O.toScheme ≅ O'.toScheme)
    (hι : ∃ g : X'.PartialMap Y', g.toRationalMap = φ ∧
      ∃ hO : O ≤ g.domain, X'.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι)
    (hηO : genericPoint X' ∈ O) :
    Spec.map (CommRingCat.ofHom θ) ≫ Y'.fromSpecStalk (genericPoint Y') =
      O.fromSpecStalkOfMem (genericPoint X') hηO ≫ (ι.hom ≫ O'.ι) := by
  obtain ⟨g, hg, hO, hgO⟩ := hι
  have hηg : genericPoint X' ∈ g.domain := hO hηO
  rw [hθ, ← hg, Scheme.RationalMap.fromFunctionField_toRationalMap]
  have h1 : O.fromSpecStalkOfMem (genericPoint X') hηO ≫ X'.homOfLE hO =
      g.domain.fromSpecStalkOfMem (genericPoint X') hηg := by
    rw [← cancel_mono g.domain.ι]
    simp
  rw [← hgO, ← Category.assoc, h1]
  rfl

private theorem iota_comp_eq {X' Y' : Scheme.{0}} [IsIntegral X'] [IsIntegral Y']
    {sX' : X' ⟶ Spec (.of ℂ)} {sY' : Y' ⟶ Spec (.of ℂ)}
    (θ : Y'.functionField →+* X'.functionField) {O : X'.Opens} {O' : Y'.Opens}
    (ι : O.toScheme ≅ O'.toScheme) (hηO : genericPoint X' ∈ O)
    (hθf : Spec.map (CommRingCat.ofHom θ) ≫ Y'.fromSpecStalk (genericPoint Y') =
      O.fromSpecStalkOfMem (genericPoint X') hηO ≫ (ι.hom ≫ O'.ι))
    (hover : Spec.map (CommRingCat.ofHom θ) ≫ Y'.fromSpecStalk (genericPoint Y') ≫ sY' =
      X'.fromSpecStalk (genericPoint X') ≫ sX') :
    ι.hom ≫ O'.ι ≫ sY' = O.ι ≫ sX' := by
  haveI := isDominant_fromSpecStalkOfMem O hηO
  refine ext_of_isDominant (O.fromSpecStalkOfMem (genericPoint X') hηO) ?_
  have h1 : O.fromSpecStalkOfMem (genericPoint X') hηO ≫ ι.hom ≫ O'.ι ≫ sY' =
      Spec.map (CommRingCat.ofHom θ) ≫ Y'.fromSpecStalk (genericPoint Y') ≫ sY' := by
    calc _ = (O.fromSpecStalkOfMem (genericPoint X') hηO ≫ (ι.hom ≫ O'.ι)) ≫ sY' := by
          simp only [Category.assoc]
      _ = _ := by rw [← hθf, Category.assoc]
  rw [h1, hover, ← Scheme.Opens.fromSpecStalkOfMem_ι O _ hηO, Category.assoc]

/-- On a normal variety, a prime divisor is determined by its valuation. -/
private theorem primeDivisor_eq_of_divisorialValuation_eq' {X' : Scheme.{0}}
    {sX' : X' ⟶ Spec (.of ℂ)} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    (hX : Mori.IsNormalVariety ℂ sX') {P P' : Mori.PrimeDivisor X'}
    (h : P.divisorialValuation = P'.divisorialValuation) : P = P' := by
  have hv : ∀ P : Mori.PrimeDivisor X',
      (Mori.DivisorOver.ofPrimeDivisor ℂ hX P).valuation = P.divisorialValuation :=
    fun P => Valuation.ext fun t => by
      change P.divisorialValuation (functionFieldMap (𝟙 X') t) = _
      rw [Mori.functionFieldMap_id_apply]
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    (MMP.Positivity.DivisorOver.map_genericPoint_eq_of_valuation_eq
      (D := Mori.DivisorOver.ofPrimeDivisor ℂ hX P)
      (D' := Mori.DivisorOver.ofPrimeDivisor ℂ hX P') hX.1 (by rw [hv, hv, h]))

private theorem eq_primeDivisorMap {X' Y' : Scheme.{0}} {sX' : X' ⟶ Spec (.of ℂ)}
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y']
    (hX : Mori.IsNormalVariety ℂ sX')
    (Θ : Y'.functionField →+* X'.functionField) (hΘs : Function.Surjective Θ)
    {O : X'.Opens} {O' : Y'.Opens} (ι : O.toScheme ≅ O'.toScheme) (hηO : genericPoint X' ∈ O)
    (hθf : Spec.map (CommRingCat.ofHom Θ) ≫ Y'.fromSpecStalk (genericPoint Y') =
      O.fromSpecStalkOfMem (genericPoint X') hηO ≫ (ι.hom ≫ O'.ι))
    [IsIntegral O.toScheme] [IsDominant O.ι] [IsDominant (ι.hom ≫ O'.ι)]
    (P : Mori.PrimeDivisor O.toScheme) (P₀ : Mori.PrimeDivisor X')
    (h : P₀.divisorialValuation.comap Θ =
      Mori.PrimeDivisor.divisorialValuation
        (OpenWeilRestriction.primeDivisorMap (ι.hom ≫ O'.ι) P)) :
    P₀ = OpenWeilRestriction.primeDivisorMap O.ι P := by
  have hff : (functionFieldMap O.ι).comp Θ = functionFieldMap (ι.hom ≫ O'.ι) :=
    functionFieldMap_ι_comp_eq Θ O hηO (ι.hom ≫ O'.ι) hθf
  have h1 := divisorialValuation_primeDivisorMap'' O.ι P
  have h2 := divisorialValuation_primeDivisorMap'' (ι.hom ≫ O'.ι) P
  have h3 : P₀.divisorialValuation.comap Θ =
      (Mori.PrimeDivisor.divisorialValuation (OpenWeilRestriction.primeDivisorMap O.ι P)).comap
        Θ := by
    rw [h, h2, h1, ← hff]
    exact (Valuation.comap_comp P.divisorialValuation Θ (functionFieldMap O.ι)).symm
  have h4 : P₀.divisorialValuation =
      Mori.PrimeDivisor.divisorialValuation (OpenWeilRestriction.primeDivisorMap O.ι P) :=
    Valuation.ext fun t => by
      obtain ⟨s, rfl⟩ := hΘs t
      exact congrArg (fun w : Valuation Y'.functionField _ => w s) h3
  exact primeDivisor_eq_of_divisorialValuation_eq' hX h4

private theorem coeff_primeDivisorMap_eq {X' Y' : Scheme.{0}} {sX' : X' ⟶ Spec (.of ℂ)}
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y']
    (hX : Mori.IsNormalVariety ℂ sX')
    (Θ : Y'.functionField →+* X'.functionField) (hΘs : Function.Surjective Θ)
    {O : X'.Opens} {O' : Y'.Opens} (ι : O.toScheme ≅ O'.toScheme) (hηO : genericPoint X' ∈ O)
    (hθf : Spec.map (CommRingCat.ofHom Θ) ≫ Y'.fromSpecStalk (genericPoint Y') =
      O.fromSpecStalkOfMem (genericPoint X') hηO ≫ (ι.hom ≫ O'.ι))
    [IsIntegral O.toScheme] [IsDominant O.ι] [IsDominant (ι.hom ≫ O'.ι)]
    {R : Type} [AddCommMonoid R] (A : DivisorWithCoeffs R X') (B : DivisorWithCoeffs R Y')
    (h : ∀ Q : Mori.PrimeDivisor Y', ∃ P₀ : Mori.PrimeDivisor X',
      P₀.divisorialValuation.comap Θ = Q.divisorialValuation ∧ B Q = A P₀)
    (P : Mori.PrimeDivisor O.toScheme) :
    DivisorWithCoeffs.coeff B (OpenWeilRestriction.primeDivisorMap (ι.hom ≫ O'.ι) P) =
      DivisorWithCoeffs.coeff A (OpenWeilRestriction.primeDivisorMap O.ι P) := by
  obtain ⟨P₀, hv, hc⟩ := h (OpenWeilRestriction.primeDivisorMap (ι.hom ≫ O'.ι) P)
  rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply, hc,
    eq_primeDivisorMap hX Θ hΘs ι hηO hθf P P₀ hv]

/-- Two ring maps inducing the same point of the function field coincide. -/
private theorem theta_unique {X' Y' : Scheme.{0}} [IsIntegral X'] [IsIntegral Y']
    (Θ₁ Θ₂ : Y'.functionField →+* X'.functionField)
    (m : Spec X'.functionField ⟶ Y')
    (h₁ : Spec.map (CommRingCat.ofHom Θ₁) ≫ Y'.fromSpecStalk (genericPoint Y') = m)
    (h₂ : Spec.map (CommRingCat.ofHom Θ₂) ≫ Y'.fromSpecStalk (genericPoint Y') = m) :
    Θ₁ = Θ₂ :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono _).mp (h₁.trans h₂.symm)))

end Local

section Coeff

open Classical in
/-- The coefficients of a push-forward: the coefficient at `E` collects the coefficients of the
prime divisors whose transform is `E`. -/
private theorem coeff_transformDivisor_aux' {X' Y' : Scheme.{u}} {R : Type*} [AddCommMonoid R]
    (φ : X'.RationalMap Y') (D : DivisorWithCoeffs R X') (E : Mori.PrimeDivisor Y') :
    Mori.RationalMap.transformDivisor φ D E =
      D.sum fun P r => if Mori.RationalMap.transformPrimeDivisor φ P = some E then r else 0 := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' =>
    rw [map_add, Finsupp.add_apply, h, h', Finsupp.sum_add_index'] <;> intros <;> split_ifs <;>
      simp
  | single P r =>
    rw [Finsupp.sum_single_index (by split_ifs <;> rfl),
      Mori.RationalMap.transformDivisor_single]
    rcases hP : Mori.RationalMap.transformPrimeDivisor φ P with _ | E'
    · simp
    · by_cases hE : E' = E
      · subst hE; simp
      · simp [Finsupp.single_apply, hE]

/-- If `P` is the only prime divisor whose transform is `Q`, the coefficient of `φ_* D` at `Q` is
the coefficient of `D` at `P`. -/
private theorem transformDivisor_apply_of_existsUnique' {X' Y' : Scheme.{u}} {R : Type*}
    [AddCommMonoid R] (φ : X'.RationalMap Y') (D : DivisorWithCoeffs R X')
    {Q : Mori.PrimeDivisor Y'} {P : Mori.PrimeDivisor X'}
    (hP : Mori.RationalMap.transformPrimeDivisor φ P = some Q)
    (hu : ∀ P', Mori.RationalMap.transformPrimeDivisor φ P' = some Q → P' = P) :
    Mori.RationalMap.transformDivisor φ D Q = D P := by
  classical
  rw [coeff_transformDivisor_aux']
  rw [Finsupp.sum, Finset.sum_eq_single P]
  · simp [hP]
  · intro P' _ hne
    have : ¬ Mori.RationalMap.transformPrimeDivisor φ P' = some Q := fun h => hne (hu P' h)
    simp [this]
  · intro hP0
    simp only [Finsupp.mem_support_iff, not_not] at hP0
    simp [hP0]

private lemma isSeparated_of_isVariety'' {X' : Scheme.{0}}
    {sX' : X' ⟶ Spec (.of ℂ)} (hX : AlgebraicGeometry.IsVariety ℂ sX') : X'.IsSeparated := by
  haveI : IsSeparated sX' := hX.toIsSeparated
  have : IsSeparated (X' ↘ ⊤_ Scheme) := by
    rw [show (X' ↘ ⊤_ Scheme) = sX' ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  exact ⟨this⟩

end Coeff

section Chain

open MMP.Flips

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ : RDivisor X}

/-- The `ℝ`-divisors `Δᵢ` of a sequence of steps are the transforms of `Δ`. -/
private theorem transform_eq_divisorSeq (S : MMPSequence sX sU π d K Δ) :
    ∀ k, k ≤ S.N → S.transform Δ k = divisorSeq Δ S.ΔY k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := transform_eq_divisorSeq S k (by omega)
    change Mori.RationalMap.transformDivisor (S.φ k) (S.transform Δ k) = S.ΔY k
    rw [ih]
    exact (S.ΔY_eq k hk).symm

/-- The transforms of the canonical divisor `K` are canonical divisors. -/
private theorem isCanonicalDivisor_transform (S : MMPSequence sX sU π d K Δ) :
    ∀ k, k ≤ S.N → Divisor.IsCanonicalDivisor (modelStr sX S.sY k) d (S.transform K k)
  | 0, _ => S.isLogCanonical.2.1
  | k + 1, hk => by
    have ih := isCanonicalDivisor_transform S k (by omega)
    haveI : LocallyOfFiniteType (S.sY k) := S.locallyOfFiniteType (k + 1)
    exact canonical_transport (S.isMMPStep k hk) (S.isQFactorial (k + 1) hk) ih

/-- Along the steps `i, …, j - 1` the log discrepancy of a divisor does not decrease. -/
private theorem chain_claim (S : MMPSequence sX sU π d K Δ)
    (θ : ∀ k, k < S.N → (S.Y k).functionField →+* (modelSeq X S.Y k).functionField)
    (hθb : ∀ k (hk : k < S.N), Function.Bijective (θ k hk))
    (hθ : ∀ k (hk : k < S.N), Spec.map (CommRingCat.ofHom (θ k hk)) ≫
      (S.Y k).fromSpecStalk (genericPoint (S.Y k)) = (S.φ k).fromFunctionField)
    {j : ℕ} (hj : j ≤ S.N) :
    ∀ (m i : ℕ) (hi : i + m = j),
    ∃ Θ : (modelSeq X S.Y j).functionField →+* (modelSeq X S.Y i).functionField,
      Function.Bijective Θ ∧
      Spec.map (CommRingCat.ofHom Θ) ≫
        (modelSeq X S.Y j).fromSpecStalk (genericPoint (modelSeq X S.Y j)) =
        (S.composite i j (by omega) hj).fromFunctionField ∧
      Spec.map (CommRingCat.ofHom Θ) ≫
        (modelSeq X S.Y j).fromSpecStalk (genericPoint (modelSeq X S.Y j)) ≫
          modelStr sX S.sY j =
        (modelSeq X S.Y i).fromSpecStalk (genericPoint (modelSeq X S.Y i)) ≫
          modelStr sX S.sY i ∧
      (∀ (v : Valuation (modelSeq X S.Y i).functionField ℤᵐ⁰) (b : ℝ),
        (∃ K' : Divisor (modelSeq X S.Y i),
          IsLogDiscrepancy (modelStr sX S.sY i) d K' (divisorSeq Δ S.ΔY i) v b) →
        ∃ b' : ℝ, b ≤ b' ∧ ∃ K'' : Divisor (modelSeq X S.Y j),
          IsLogDiscrepancy (modelStr sX S.sY j) d K'' (divisorSeq Δ S.ΔY j) (v.comap Θ) b') ∧
      ∀ Q : Mori.PrimeDivisor (modelSeq X S.Y j), ∃ P : Mori.PrimeDivisor (modelSeq X S.Y i),
        P.divisorialValuation.comap Θ = Q.divisorialValuation ∧
        ∀ {R : Type} [AddCommMonoid R] (D : DivisorWithCoeffs R X),
          S.transform D j Q = S.transform D i P
  | 0, i, hi => by
    obtain rfl : i = j := by omega
    refine ⟨RingHom.id _, Function.bijective_id, ?_, ?_, ?_, ?_⟩
    · rw [composite_self S hj, fromFunctionField_id, CommRingCat.ofHom_id, Spec.map_id,
        Category.id_comp]
    · rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    · intro v b hb
      exact ⟨b, le_rfl, by rwa [Valuation.comap_id]⟩
    · intro Q
      exact ⟨Q, Valuation.comap_id _, fun D => rfl⟩
  | m + 1, i, hi => by
    have hij : i < j := by omega
    have hiN : i < S.N := lt_of_lt_of_le hij hj
    obtain ⟨Θ', hΘ'b, hΘ'1, hΘ'0, hΘ'2, hΘ'3⟩ := chain_claim S θ hθb hθ hj m (i + 1) (by omega)
    refine ⟨(θ i hiN).comp Θ', (hθb i hiN).comp hΘ'b,
      composite_theta_succ S hij hj (θ i hiN) (hθ i hiN) Θ' hΘ'1, ?_, ?_, ?_⟩
    · -- the map is over `ℂ`
      have hstep := S.isMMPStep i hiN
      haveI : LocallyOfFiniteType (S.sY i) := S.locallyOfFiniteType (i + 1)
      have h1 := step_over hstep
      have e : Spec.map (CommRingCat.ofHom ((θ i hiN).comp Θ')) =
          Spec.map (CommRingCat.ofHom (θ i hiN)) ≫ Spec.map (CommRingCat.ofHom Θ') :=
        (congrArg Spec.map (CommRingCat.ofHom_comp Θ' (θ i hiN))).trans (Spec.map_comp _ _)
      rw [e, Category.assoc]
      have h2 := congrArg (fun m => Spec.map (CommRingCat.ofHom (θ i hiN)) ≫ m) hΘ'0
      refine h2.trans ?_
      have h3 : Spec.map (CommRingCat.ofHom (θ i hiN)) ≫
          (S.Y i).fromSpecStalk (genericPoint (S.Y i)) ≫ S.sY i =
          (S.φ i).fromFunctionField ≫ S.sY i := by
        rw [← Category.assoc, hθ i hiN]
      exact h3.trans h1
    swap
    · intro Q
      obtain ⟨P', hP'val, hP'coef⟩ := hΘ'3 Q
      have hstep := S.isMMPStep i hiN
      obtain ⟨P, hP, hu⟩ := IsMMPStep.existsUnique_transformPrimeDivisor_eq_some hstep P'
      haveI : (S.Y i).IsSeparated := isSeparated_of_isVariety'' hstep.isNormalVariety.1
      refine ⟨P, ?_, fun {R} _ D => ?_⟩
      · have h1 := RationalMap.IsBirational.divisorialValuation_comap_eq
          hstep.isBirationalContractionOver.isBirational (θ i hiN) (hθ i hiN) hP
        have e : P.divisorialValuation.comap ((θ i hiN).comp Θ') =
            (P.divisorialValuation.comap (θ i hiN)).comap Θ' :=
          Valuation.comap_comp _ Θ' (θ i hiN)
        rw [e, h1]
        exact hP'val
      · have h1 : S.transform D (i + 1) =
            Mori.RationalMap.transformDivisor (S.φ i) (S.transform D i) := rfl
        calc S.transform D j Q = S.transform D (i + 1) P' := hP'coef D
          _ = S.transform D i P := by
            rw [h1]
            exact transformDivisor_apply_of_existsUnique' (S.φ i) _ hP hu
    intro v b hb
    obtain ⟨K', hK'⟩ := hb
    haveI : LocallyOfFiniteType (S.sY i) := S.locallyOfFiniteType (i + 1)
    have hstep := S.isMMPStep i hiN
    have hKi : Divisor.IsCanonicalDivisor (modelStr sX S.sY i) d (divisorSeq K S.KY i) :=
      hstep.isLogCanonical.2.1
    have hcc : IsCartierCombination
        (Divisor.toRDivisor (divisorSeq K S.KY i) + divisorSeq Δ S.ΔY i) :=
      (S.isQFactorial i (by omega)).isCartierCombination _
    have hb0 := isLogDiscrepancy_of_canonical (S.isNormalVariety i (by omega)) hK' hKi hcc
    obtain ⟨-, hle, -⟩ := step_core hstep (S.isQFactorial (i + 1) hiN) (θ i hiN) (hθ i hiN)
    obtain ⟨μ, hμ, hb1⟩ := hle v b hb0
    have hΔ : Mori.RationalMap.transformDivisor (S.φ i) (divisorSeq Δ S.ΔY i) =
        divisorSeq Δ S.ΔY (i + 1) := (S.ΔY_eq i hiN).symm
    rw [hΔ] at hb1
    obtain ⟨b', hb', K'', hK''⟩ := hΘ'2 (v.comap (θ i hiN)) (b + μ) ⟨_, hb1⟩
    refine ⟨b', by linarith, K'', ?_⟩
    have e : v.comap ((θ i hiN).comp Θ') = (v.comap (θ i hiN)).comap Θ' :=
      Valuation.comap_comp v Θ' (θ i hiN)
    rw [e]
    exact hK''

/-- The isomorphisms of function fields induced by the steps of a sequence. -/
private theorem exists_theta_seq (S : MMPSequence sX sU π d K Δ) :
    ∃ θ : ∀ k, k < S.N → (S.Y k).functionField →+* (modelSeq X S.Y k).functionField,
      (∀ k (hk : k < S.N), Function.Bijective (θ k hk)) ∧
      ∀ k (hk : k < S.N), Spec.map (CommRingCat.ofHom (θ k hk)) ≫
        (S.Y k).fromSpecStalk (genericPoint (S.Y k)) = (S.φ k).fromFunctionField := by
  have hθex : ∀ k (hk : k < S.N),
      ∃ θ : (S.Y k).functionField →+* (modelSeq X S.Y k).functionField, Function.Bijective θ ∧
        Spec.map (CommRingCat.ofHom θ) ≫ (S.Y k).fromSpecStalk (genericPoint (S.Y k)) =
          (S.φ k).fromFunctionField := by
    intro k hk
    haveI : LocallyOfFiniteType (S.sY k) := S.locallyOfFiniteType (k + 1)
    exact exists_theta (S.isMMPStep k hk) (S.isQFactorial (k + 1) hk)
  choose θ hθb hθ using hθex
  exact ⟨θ, hθb, hθ⟩

/-- If `Z ⊆ O` and the centre of a divisor over `X'` meets `Z`, the generic point of the centre
lies in `O`. -/
private theorem isGenericPoint_center_mem_open {X' : Scheme.{0}} {sX' : X' ⟶ Spec (.of ℂ)}
    [IsIntegral X'] (D : ProperDivisorOver ℂ sX') {O : X'.Opens} {Z : Set X'} (hZO : Z ⊆ O)
    {x₀ : X'} (hx₀Z : x₀ ∈ Z) (hx₀D : x₀ ∈ (D.center : Set X')) :
    IsGenericPoint (D.f D.E.genericPoint) (D.center : Set X') ∧ D.f D.E.genericPoint ∈ O := by
  have hDcen : (D.center : Set X') = closure {D.f D.E.genericPoint} := by
    rw [MMP.Flips.ProperDivisorOver.center_eq_toDivisorOver_center]
    exact D.toDivisorOver.center_eq_closure_genericPoint
  refine ⟨by rw [hDcen]; exact isGenericPoint_closure, ?_⟩
  have hsp : D.f D.E.genericPoint ⤳ x₀ := specializes_iff_mem_closure.mpr (hDcen ▸ hx₀D)
  exact hsp.mem_open O.2 (hZO hx₀Z)

end Chain

end Aux

/-- **Non-isomorphisms near a subset persist.** Let `S` be a finite sequence of steps
`φₖ : Xₖ ⤏ Xₖ₊₁` of the `(K + Δ)`-minimal model program over `U`, over `ℂ`, and let `Z ⊆ Xᵢ`
be a subset such that `φᵢ` is not an isomorphism near `Z`. Then for every `j` with `i < j ≤ N`
the composite `ψᵢⱼ : Xᵢ ⤏ Xⱼ` is not an isomorphism near `Z`. -/
@[mmp "lem_bcv_valuation"]
public theorem MMPSequence.not_isIsoNear_composite
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (S : MMPSequence sX sU π d K Δ) {i j : ℕ} (hij : i < j) (hj : j ≤ S.N)
    {Z : Set (modelSeq X S.Y i)} (hZ : ¬ RationalMap.IsIsoNear (S.φ i) Z) :
    ¬ RationalMap.IsIsoNear (S.composite i j hij.le hj) Z := by
  classical
  intro hiso
  obtain ⟨O, O', hZO, ι, g, hg, hOg, hgO⟩ := hiso
  have hiN : i < S.N := lt_of_lt_of_le hij hj
  haveI : LocallyOfFiniteType (S.sY i) := S.locallyOfFiniteType (i + 1)
  obtain ⟨θ, hθb, hθ⟩ := exists_theta_seq S
  obtain ⟨m, hm⟩ : ∃ m, i + m = j := ⟨j - i, by omega⟩
  obtain ⟨Θ, hΘb, hΘc, hΘo, -, hΘcoef⟩ := chain_claim S θ hθb hθ hj m i hm
  obtain ⟨Θ', -, hΘ'c, -, hΘ'LD, -⟩ :=
    chain_claim S θ hθb hθ hj (m - 1) (i + 1) (by omega)
  have hΘeq : Θ = (θ i hiN).comp Θ' :=
    theta_unique Θ _ _ hΘc (composite_theta_succ S hij hj (θ i hiN) (hθ i hiN) Θ' hΘ'c)
  -- the strict increase at the first step
  have hstep := S.isMMPStep i hiN
  obtain ⟨-, -, hstrict⟩ :=
    step_core hstep (S.isQFactorial (i + 1) hiN) (θ i hiN) (hθ i hiN)
  obtain ⟨D, ⟨x₀, hx₀Z, hx₀D⟩, hD⟩ := hstrict Z hZ
  have hXi : IsNormalVariety ℂ (modelStr sX S.sY i) := S.isNormalVariety i hiN.le
  have hXj : IsNormalVariety ℂ (modelStr sX S.sY j) := S.isNormalVariety j hj
  have hKi : Divisor.IsCanonicalDivisor (modelStr sX S.sY i) d (divisorSeq K S.KY i) :=
    hstep.isLogCanonical.2.1
  have hcc : MMP.Flips.IsCartierCombination
      (Divisor.toRDivisor (divisorSeq K S.KY i) + divisorSeq Δ S.ΔY i) :=
    (S.isQFactorial i hiN.le).isCartierCombination _
  obtain ⟨b₀, hb₀⟩ :=
    MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor hXi hKi
      hcc D
  obtain ⟨μ, hμ, hb₁⟩ := hD b₀ hb₀
  rw [← S.ΔY_eq i hiN] at hb₁
  obtain ⟨b', hb', K'', hK''⟩ := hΘ'LD (D.valuation.comap (θ i hiN)) (b₀ + μ) ⟨_, hb₁⟩
  have hlt : b₀ < b' := by linarith
  have hv : D.valuation.comap Θ = (D.valuation.comap (θ i hiN)).comap Θ' := by
    rw [hΘeq]; exact Valuation.comap_comp D.valuation Θ' (θ i hiN)
  have hK3 : MMP.Flips.IsLogDiscrepancy (modelStr sX S.sY j) d K'' (divisorSeq Δ S.ΔY j)
      (D.valuation.comap Θ) b' := by
    rwa [hv]
  have hKX : Divisor.IsCanonicalDivisor (modelStr sX S.sY i) d (S.transform K i) :=
    isCanonicalDivisor_transform S i hiN.le
  have hKY : Divisor.IsCanonicalDivisor (modelStr sX S.sY j) d (S.transform K j) :=
    isCanonicalDivisor_transform S j hj
  have hKXcc : MMP.Flips.IsCartierCombination
      (Divisor.toRDivisor (S.transform K i) + divisorSeq Δ S.ΔY i) :=
    (S.isQFactorial i hiN.le).isCartierCombination _
  have hKYcc : MMP.Flips.IsCartierCombination
      (Divisor.toRDivisor (S.transform K j) + divisorSeq Δ S.ΔY j) :=
    (S.isQFactorial j hj).isCartierCombination _
  obtain ⟨a₁, ha₁, hba₁⟩ := isLogDiscrepancy_of_canonical hXi hb₀ hKX hKXcc
  obtain ⟨a₂, ha₂, hba₂⟩ := isLogDiscrepancy_of_canonical hXj hK3 hKY hKYcc
  obtain ⟨-, E, hE⟩ : MMP.Flips.HasNonemptyCenter ℂ (modelStr sX S.sY j) (D.valuation.comap Θ) :=
    ha₂.2.2.1
  obtain ⟨hx, hxO⟩ := isGenericPoint_center_mem_open D hZO hx₀Z hx₀D
  have hηO : genericPoint (modelSeq X S.Y i) ∈ O :=
    (genericPoint_specializes _).mem_open O.2 hxO
  haveI : Nonempty O := ⟨⟨_, hxO⟩⟩
  haveI : Nonempty O' := ⟨ι.hom ⟨_, hxO⟩⟩
  haveI : IsDominant O.ι := Opens.isDominant_ι_of_nonempty O
  haveI : IsDominant (ι.hom ≫ O'.ι) :=
    ⟨(ι.hom ≫ O'.ι).isOpenEmbedding.isOpen_range.dense ⟨_, ⟨⟨_, hxO⟩, rfl⟩⟩⟩
  have hθf := theta_restrict Θ hΘc ι ⟨g, hg, hOg, hgO⟩ hηO
  have hιk := iota_comp_eq Θ ι hηO hθf hΘo
  have hK : ∀ P : Mori.PrimeDivisor O.toScheme,
      DivisorWithCoeffs.coeff (S.transform K j)
        (OpenWeilRestriction.primeDivisorMap (ι.hom ≫ O'.ι) P) =
      DivisorWithCoeffs.coeff (S.transform K i) (OpenWeilRestriction.primeDivisorMap O.ι P) := by
    intro P
    exact coeff_primeDivisorMap_eq hXi Θ hΘb.2 ι hηO hθf _ _
      (fun Q => (hΘcoef Q).imp fun _ hP => ⟨hP.1, hP.2 K⟩) P
  have hΔ : ∀ P : Mori.PrimeDivisor O.toScheme,
      DivisorWithCoeffs.coeff (divisorSeq Δ S.ΔY j)
        (OpenWeilRestriction.primeDivisorMap (ι.hom ≫ O'.ι) P) =
      DivisorWithCoeffs.coeff (divisorSeq Δ S.ΔY i)
        (OpenWeilRestriction.primeDivisorMap O.ι P) := by
    intro P
    rw [← transform_eq_divisorSeq S j hj, ← transform_eq_divisorSeq S i hiN.le]
    exact coeff_primeDivisorMap_eq hXi Θ hΘb.2 ι hηO hθf _ _
      (fun Q => (hΘcoef Q).imp fun _ hP => ⟨hP.1, hP.2 Δ⟩) P
  have key := MMP.Flips.ProperDivisorOver.isDiscrepancy_iff_of_restrict_eq_iso hXi hXj Θ hΘc ι
    ⟨g, hg, hOg, hgO⟩ hιk hKX hKY hKXcc hKYcc hK hΔ D E hE hx hxO a₁
  have h1 := key.mp ha₁
  rw [hE] at h1
  have h2 := isDiscrepancy_eq_of_canonical h1 ha₂
  linarith

end MMP.BCHM
