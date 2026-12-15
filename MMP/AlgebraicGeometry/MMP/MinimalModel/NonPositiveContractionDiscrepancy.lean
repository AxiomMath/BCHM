module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.MMP.Contraction.NonPositiveContraction
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CommonResolutionLogDiscrepancy
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Divisor.Canonical.CrepantPullback
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Divisor.Canonical.DivisorOfForm
public import MMP.AlgebraicGeometry.Singularities.DivisorOverRealization
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Non-positive birational contractions do not decrease log discrepancies

Let `φ : X ⤏ Y` be a birational contraction over `U` which is `(K_X + Δ)`-non-positive, and put
`Γ = φ_* Δ`. For every divisor `F` of `k(X) = k(Y)` with nonempty center on `X` and on `Y`, the
log discrepancies satisfy `a_ℓ(F, X, Δ) ≤ a_ℓ(F, Y, Γ)`: on a common resolution `(W, p, q)` the
difference `a_ℓ(F, Y, Γ) - a_ℓ(F, X, Δ)` is a coefficient of the pull-back of the effective
`ℝ`-Cartier divisor `p^*(K_X + Δ) - q^*(K_Y + Γ)`.

## Main results

* `BCHM.RationalMap.IsNonPositive.le_of_isLogDiscrepancy`: `a_ℓ(F, X, Δ) ≤ a_ℓ(F, Y, Γ)`.

## Implementation notes

The function fields are identified through the field homomorphism `θ : k(Y) → k(X)` induced by
`φ`, characterized by `Spec θ` followed by the generic point of `Y` being the generic point of
`φ`, `AlgebraicGeometry.Scheme.RationalMap.fromFunctionField`. A divisor `F` of `k(X)` is then
the divisor `F ∘ θ` of `k(Y)`.

Log discrepancies are the predicate `Flips.IsLogDiscrepancy` on their value; the statement
compares any two values. Each value already carries that `F` has nonempty center on the variety,
that the variety is normal, that `K + Δ` is `ℝ`-Cartier, and the canonical divisor it is computed
with. The canonical divisor `K_Y` of `Y` is arbitrary, not necessarily `φ_* K_X`: log
discrepancies do not depend on the canonical divisor chosen.

[BCHM] works over `ℂ` with projective morphisms of quasi-projective varieties and a log pair
`(X, Δ)`. Here `k` is any perfect field, over which log discrepancies are well defined; neither
the projectivity over `U`, nor quasi-projectivity, nor the effectivity of `Δ` enters the argument,
and these hypotheses are omitted.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Aux

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{u}} (φ : X'.RationalMap Y')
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
      rw [Divisor.toRDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- The valuation `ord_E` of a divisor `(Y, f, E)` over `X` has nonempty centre on `X`. -/
private theorem hasNonemptyCenter_valuation_aux {k : Type u} [Field k] {X' : Scheme.{u}}
    {sX' : X' ⟶ Spec (.of k)} [IsIntegral X'] (E : ProperDivisorOver k sX') :
    HasNonemptyCenter k sX' E.valuation := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  refine ⟨⟨E.Y, E.f ≫ sX', E.isNormalVariety, E.E,
    functionFieldAlgEquiv sX' E.f E.isBirationalMorphism.functionFieldMap_bijective, ?_⟩, E, rfl⟩
  rfl

section Presentation

variable {k : Type u} [Field k] {X' : Scheme.{u}} {sX' : X' ⟶ Spec (.of k)}
  [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType sX']

/-- Every presentation `G = ∑ r_j L_j` by Cartier divisors and every divisor `E` over `X`
realizing `F` compute some multiplicity `mult_F(G)`: the pull-backs of the `L_j` to `E.Y` exist. -/
private theorem exists_isMultiplicityAlong_aux {G : RDivisor X'} {m : ℕ} {r : Fin m → ℝ}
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

end Presentation

section Forms

variable {k : Type u} [Field k] [PerfectField k] {X' Y' : Scheme.{u}} {sX' : X' ⟶ Spec (.of k)}
  [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType sX']
  [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y'] [CompactSpace Y']

open MMP.Positivity in
/-- For a proper birational morphism `f : Y → X` of normal varieties of dimension `n` and a
canonical divisor `K_Y` of `Y`, there is a nonzero rational top form `ω` on `X` with
`div_Y(f^*ω) = K_Y` and `div_X(ω) = f_* K_Y`. -/
private theorem exists_divisorOfForm_eq_transformDivisor_aux (hX : IsNormalVariety k sX')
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
normal varieties of dimension `n` over a perfect field, `(W, p, q)` a common resolution and `K` a
canonical divisor of `X`. Then there are nonzero rational top forms `ω_X`, `ω_Y` with
`K = div ω_X`, `φ_* K = div ω_Y` a canonical divisor of `Y`, and
`div (p^* ω_X) = div (q^* ω_Y)`. -/
private theorem exists_forms_of_isCommonResolution_aux {U W : Scheme.{u}} {sY : Y' ⟶ Spec (.of k)}
    [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    {p : W ⟶ X'} {q : W ⟶ Y'} [LocallyOfFiniteType (p ≫ sX')] [LocallyOfFiniteType (q ≫ sY)]
    (hX : IsNormalVariety k sX') (hY : IsNormalVariety k sY) {π : X' ⟶ U} {πY : Y' ⟶ U}
    {φ : X'.RationalMap Y'} (hφ : IsBirationalContractionOver π πY φ)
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
  obtain ⟨ωY, hωY0, hωYdiv, hωYpb⟩ := exists_divisorOfForm_eq_transformDivisor_aux hY hWq
    hpq.isBirationalMorphism_snd hnY hKWq
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sY hY hnY
  have hcanY : (divisorOfForm ωY).IsCanonicalDivisor sY n :=
    hK₀.of_linearlyEquivalent (by
      simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hωY0)
  have hKY : divisorOfForm ωY = Mori.RationalMap.transformDivisor φ K := by
    apply Divisor.toRDivisor_injective
    have h1 := hpq.transformDivisor_snd_eq hX hY hφ
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX' p ω)))
    rw [transformDivisor_toRDivisor_aux, transformDivisor_toRDivisor_aux, hpush, hKω] at h1
    rw [hωYdiv, h1, transformDivisor_toRDivisor_aux]
  exact ⟨ω, ωY, hω0, hωY0, hKω, hKY, hcanY, hωYpb.symm⟩

end Forms

/-- A pull-back of a Cartier divisor along a dominant morphism is Cartier. -/
private theorem isCartier_of_isPullback_aux {W X' : Scheme.{u}} [IsLocallyNoetherian X']
    [IsNormal X'] [CompactSpace X'] [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    [CompactSpace W] (f : W ⟶ X') [IsDominant f] {L : Divisor X'} (hL : L.IsCartier)
    {L' : Divisor W} (h : ∃ hB, L.IsPullback f hB L') : L'.IsCartier := by
  obtain ⟨hB, hp⟩ := h
  rw [← Divisor.IsPullback.pullback_eq hL hp]
  exact Divisor.IsCartier.isCartier_pullback hL f hB

/-- A valuation of `k(W)` restricted along `q` is its restriction along `p` composed with `θ`. -/
private theorem comap_functionFieldMap_eq_aux {X' Y' W : Scheme.{u}} [IsIntegral X']
    [IsIntegral Y'] [IsIntegral W] (φ : X'.RationalMap Y') (p : W ⟶ X') (q : W ⟶ Y')
    (h : X'.RationalMap W) [IsDominant p] [IsDominant q]
    (hinv : MMP.Mori.RationalMap.IsInverse p.toRationalMap h) (hcomp : h.compHom q = φ)
    (θ : Y'.functionField →+* X'.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y'.fromSpecStalk (genericPoint Y') =
      φ.fromFunctionField)
    (v : Valuation W.functionField ℤᵐ⁰) :
    v.comap (functionFieldMap q) = (v.comap (functionFieldMap p)).comap θ := by
  ext y
  have hy := Helpers_lem_voc_sections_non_positive.functionFieldMap_apply_eq_of_ht φ p q h hinv
    hcomp θ hθ y
  change v (functionFieldMap q y) = v (functionFieldMap p (θ y))
  rw [hy]

end Aux

variable {k : Type u} [Field k] {X Y U : Scheme.{u}}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- **Non-positive maps do not decrease log discrepancies.** Let `φ : X ⤏ Y` be a birational
contraction over `U` which is `(K_X + Δ)`-non-positive, `θ : k(Y) → k(X)` the identification of
function fields induced by `φ`, and `F` a divisor of `k(X)` with nonempty center on `X` and on
`Y`. Then `a_ℓ(F, X, Δ) ≤ a_ℓ(F, Y, φ_* Δ)`, for log discrepancies computed with any canonical
divisors `K_X`, `K_Y`. -/
@[mmp "lem_bcv_model_nonpositive_discrepancy"]
public theorem IsNonPositive.le_of_isLogDiscrepancy [PerfectField k]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [LocallyOfFiniteType sX]
    [LocallyOfFiniteType sY] {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y}
    {n n' : ℕ} {K : Divisor X} {KY : Divisor Y} {Δ : RDivisor X}
    (hφ : IsNonPositive sX sY π πY φ (Divisor.toRDivisor K + Δ))
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {F : Valuation X.functionField ℤᵐ⁰} {b b' : ℝ}
    (hb : IsLogDiscrepancy sX n K Δ F b)
    (hb' : IsLogDiscrepancy sY n' KY (Mori.RationalMap.transformDivisor φ Δ) (F.comap θ) b') :
    b ≤ b' := by
  classical
  have hbc := hφ.isBirationalContractionOver
  obtain ⟨W, p, q, hpq, hWl, hWnor, pD, qD, hpD, hqD, hE0, -⟩ := hφ.exists_commonResolution
  haveI := hWl
  haveI := hWnor
  obtain ⟨a, ⟨hK, hKΔ, hcen, E₀, ω₀, m₀, r₀, L₀, hE₀, -, hw₀⟩, -⟩ := id hb
  have hXn : IsNormalVariety k sX := hw₀.1
  obtain ⟨a', ⟨-, -, -, E₁, ω₁, m₁', r₁', L₁'', hE₁, -, hw₁⟩, hb₁⟩ := id hb'
  have hYn : IsNormalVariety k sY := hw₁.1
  have hWv : IsNormalVariety k (p ≫ sX) := hpq.isNormalVariety
  have hqs : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety k (q ≫ sY) := by rwa [hqs]
  haveI : IsIntegral W := hWv.1.toIsIntegral
  haveI : LocallyOfFiniteType (p ≫ sX) := hWv.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  haveI : QuasiCompact (p ≫ sX) := hWv.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  obtain ⟨h', hinv, hq⟩ := hpq.exists_isInverse_compHom
  obtain ⟨ωX, ωY, hωX0, hωY0, hωXK, hKY, hKYc, hωpq⟩ :=
    exists_forms_of_isCommonResolution_aux hXn hYn hbc hpq hK
  subst hωXK
  have hsumY : Divisor.toRDivisor (divisorOfForm ωY) + Mori.RationalMap.transformDivisor φ Δ =
      Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor (divisorOfForm ωX) + Δ) := by
    rw [map_add, transformDivisor_toRDivisor_aux, hKY]
  have hqD' : IsRCartierPullback q (Divisor.toRDivisor (divisorOfForm ωY) +
      Mori.RationalMap.transformDivisor φ Δ) qD := by
    rwa [hsumY]
  obtain ⟨D₁, hD₁, -⟩ :=
    ProperDivisorOver.exists_comap_functionFieldMap_valuation_eq hXn.1 p hWv.1
      hpq.isBirationalMorphism_fst E₀
  have hDν : D₁.valuation.comap (functionFieldMap p) = F := hD₁.trans hE₀
  have hDθ : D₁.valuation.comap (functionFieldMap q) = F.comap θ := by
    rw [← hDν]
    exact comap_functionFieldMap_eq_aux φ p q h' hinv hq θ hθ _
  have hcenW : HasNonemptyCenter k (p ≫ sX) D₁.valuation := hasNonemptyCenter_valuation_aux D₁
  obtain ⟨m₁, r₁, L₁, L₁', hL₁, hD₁eq, hpb₁, hG₁⟩ := id hpD
  obtain ⟨m₂, r₂, L₂, L₂', hL₂, hD₂eq, hpb₂, hG₂⟩ := id hqD'
  have hL₁c : ∀ j, (L₁' j).IsCartier := fun j => isCartier_of_isPullback_aux p (hL₁ j) (hpb₁ j)
  have hL₂c : ∀ j, (L₂' j).IsCartier := fun j => isCartier_of_isPullback_aux q (hL₂ j) (hpb₂ j)
  obtain ⟨μ, hμ⟩ := exists_isMultiplicityAlong_aux (G := pD - qD) (r := Fin.append r₁ (-r₂))
    (L := Fin.append L₁' L₂') (E := D₁) hWv hcenW rfl
    (Fin.addCases (fun j => by simpa using hL₁c j) (fun j => by simpa using hL₂c j)) (by
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.neg_apply, neg_smul,
        Finset.sum_neg_distrib, ← hG₁, ← hG₂]
      exact sub_eq_add_neg _ _)
  have hμ0 : 0 ≤ μ := hμ.nonneg hE0
  have hb2 : IsLogDiscrepancy sX n (divisorOfForm ωX) Δ
      (D₁.valuation.comap (functionFieldMap p)) b := by
    rwa [hDν]
  have h3 := (MMP.Mori.IsCommonResolution.isLogDiscrepancy_iff_isLogDiscrepancy_add hXn hYn hpq
    hωX0 hωY0 hK hKYc hωpq hpD hqD' hμ b).mp hb2
  rw [hDθ] at h3
  obtain ⟨a₂, ⟨-, -, -, E₂, ω₂, m₂', r₂', L₂'', hE₂, -, hw₂⟩, hb₂⟩ := h3
  have hnn : n' = n := by exact_mod_cast hw₁.2.1.symm.trans hw₂.2.1
  subst hnn
  have := hw₁.eq hw₂ (hE₁.trans hE₂.symm)
  linarith

end MMP.BCHM.RationalMap
