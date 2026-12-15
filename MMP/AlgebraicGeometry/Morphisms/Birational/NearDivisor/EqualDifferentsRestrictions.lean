module
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.MMP.Termination.InducedMap
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallBirationalMap
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResiduePoleOrder
public import MMP.AlgebraicGeometry.Divisor.Canonical.OrdFormBijective
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.TopForms

/-!
# Equal differents give equal restrictions of the adjoint divisors

Let `U` be a normal projective variety over a field `k` of characteristic zero,
`π_k : Y_k ⟶ U` (`k = 1, 2`) projective morphisms from `ℚ`-factorial normal varieties and
`χ : Y₁ ⤏ Y₂` a small birational map over `U`. Let `T₁` be a normal prime divisor of `Y₁` whose
transform `T₂ = χ_* T₁` is a normal prime divisor, and suppose that the induced map
`σ = χ_{T₁} : T₁ ⤏ T₂` is an isomorphism. Let `Γ₂` be an `ℝ`-divisor on `Y₂` with
`coeff_{T₂} Γ₂ = 1`, put `Γ₁ = (χ⁻¹)_* Γ₂`, and suppose
`σ^* Diff_{T₂}(Γ₂ - T₂) = Diff_{T₁}(Γ₁ - T₁)`. Let `ω`, `ρ₁`, `ρ₂` be nonzero rational top forms
on `Y₂`, `T₁`, `T₂` with `ρ₂ = Res_{T₂} ω`, `ρ₁ = Res_{T₁} ω` (with `ω` regarded as a form on
`Y₁` through `χ`) and `ρ₁ = σ^* ρ₂`. Then the divisors `D_k = div_{Y_k}(ω) + Γ_k` have
restrictions `G_k` to `T_k` with `G₁ = σ^* G₂`.

Indeed `coeff_{T₁} Γ₁ = 1`, since `T₂` is the only prime divisor of `Y₂` sent to `T₁` by
`χ⁻¹`, and `coeff_{T_k} div_{Y_k}(ω) = -1` because `ω` has a residue along `T_k`. So `D_k` is an
`ℝ`-Cartier divisor (`Y_k` is `ℚ`-factorial) with coefficient zero along `T_k`; it has a
restriction `G_k`, and `G_k = div_{T_k}(ρ_k) + Diff_{T_k}(Γ_k - T_k)`. As `σ` is an
isomorphism, `σ^* div_{T₂}(ρ₂) = div_{T₁}(σ^* ρ₂) = div_{T₁}(ρ₁)`, whence `σ^* G₂ = G₁`.

## Main results

* `BCHM.RationalMap.IsSmallBirationalMapOver.exists_isRestriction_eq_transformDivisor`: the
  restrictions `G₁` of `div_{Y₁}(ω) + Γ₁` and `G₂` of `div_{Y₂}(ω) + Γ₂` satisfy `G₁ = σ^* G₂`.

## Implementation notes

The prime divisors `T_k` are schemes through the reduced closed subschemes
(`AlgebraicGeometry.Scheme.IdealSheafData.subscheme`) of their ideal sheaves, and `T₂ = χ_* T₁` is
`Mori.RationalMap.transformPrimeDivisor χ T₁ = some T₂`. That the induced map
`BCHM.RationalMap.inducedMap` is an isomorphism means that it is represented by an isomorphism
`e : T₁ ≅ T₂` of schemes. The pull-back `σ^* Θ` of an `ℝ`-divisor along this isomorphism is the
transform `(σ⁻¹)_* Θ` by the inverse of `e`, and the pull-back `σ^* ρ` of a rational form is its
image under the map of top forms induced by the extension of function fields `k(T₂) → k(T₁)` of
`e`. For this map to be `k`-linear, `e` is assumed to be compatible with the structure morphisms of
`T₁` and `T₂` over `k`; this follows from `χ` being a map over `U`. The inverse `χ⁻¹` is a
rational map `ψ` with `Mori.RationalMap.IsInverse χ ψ`.

The identification of function fields along `χ` is a `k`-linear ring map `θ : k(Y₂) → k(Y₁)`
inducing `χ` at the generic points, and `ω` regarded as a form on `Y₁` is the form `ω₁` which is
the image of `ω` under the map of top forms induced by `θ`.

The dimension of `Y_k` is written `n + 1`; the forms have degree `n + 1` on `Y_k` and `n` on
`T_k`. The differents are predicates (`Mori.RDivisor.IsFormIndependentDifferent`), so the
hypothesis on them is given by divisors `Θ_k` satisfying them together with `σ^* Θ₂ = Θ₁`. The
restrictions are `Mori.RDivisor.IsRestriction`, taken along the closed immersions
`AlgebraicGeometry.Scheme.IdealSheafData.subschemeι`. [BCHM] works over `ℂ`; any field of
characteristic zero will do. The separatedness of `Y₂`, a consequence of its projectivity over the
projective variety `U`, is an instance argument, needed to form the induced map.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap.IsSmallBirationalMapOver

open MMP.Mori

/-- The divisor of a rational top form is transported along an isomorphism: if `e : A ≅ B` is an
isomorphism over `k` and `ρ_A = e^* ρ_B` then `(e⁻¹)_* div_B(ρ_B) = div_A(ρ_A)`. -/
private theorem transformDivisor_inv_formDivisor_of_iso
    {k : Type u} [Field k] [PerfectField k] {A B : Scheme.{u}}
    [IsIntegral A] [IsLocallyNoetherian A] [IsNormal A] [CompactSpace A]
    [IsIntegral B] [IsLocallyNoetherian B] [IsNormal B] [CompactSpace B]
    {sB : B ⟶ Spec (.of k)} {sA : A ⟶ Spec (.of k)} [LocallyOfFiniteType sB]
    [LocallyOfFiniteType sA]
    (hA : IsNormalVariety k sA) (hB : IsNormalVariety k sB)
    (e : A ≅ B) (hek : e.hom ≫ sB = sA) {n : ℕ} (hnA : topologicalKrullDim A = n)
    (hnB : topologicalKrullDim B = n)
    {ρB : RationalTopForms sB n} {ρA : RationalTopForms sA n} (hρA : ρA ≠ 0)
    (hρ : letI := functionFieldAlgebra sB
      letI := functionFieldAlgebra sA
      letI := functionFieldMapAlgebra e.hom
      haveI : IsScalarTower k B.functionField A.functionField := by
        have h := isScalarTower_functionFieldMap sB e.hom
        rwa [hek] at h
      topFormsMap k B.functionField A.functionField n ρB = ρA) :
    Mori.RationalMap.transformDivisor e.inv.toRationalMap
        (Divisor.toRDivisor (formDivisor sB ρB)) =
      Divisor.toRDivisor (formDivisor sA ρA) := by
  classical
  subst hek
  haveI : IsIso e.hom := inferInstance
  haveI : IsDominant e.hom := inferInstance
  have hinv : e.inv ≫ e.hom ≫ sB = sB := by simp
  have hX : IsNormalVariety k (e.inv ≫ e.hom ≫ sB) := by
    rw [hinv]; exact hB
  have hbirat : IsBirationalMorphism e.inv := isBirationalMorphism_of_isIso e.inv
  refine Finsupp.ext fun Q => ?_
  obtain ⟨E, hEQ, -, hD⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply
    hA hX hbirat Q
  rw [hD]
  change (Divisor.toRDivisor (formDivisor sB ρB)).coeff E =
    (Divisor.toRDivisor (formDivisor (e.hom ≫ sB) ρA)).coeff Q
  rw [Divisor.coeff_toRDivisor, Divisor.coeff_toRDivisor]
  congr 1
  change E.ordForm (ρB.toPluriForms sB) = Q.ordForm (ρA.toPluriForms (e.hom ≫ sB))
  have hpull := MMP.ProgramBaseChange.pullbackRationalPluriForms_toPluriForms_eq sB e.hom hnB hnA
    ρB ρA hρ.symm hρA
  have heq : e.hom Q.genericPoint = E.genericPoint := by
    rw [← hEQ]
    exact (congrArg (fun p => e.hom p) rfl).trans (by simp)
  rw [← hpull]
  exact (MMP.Mori.PrimeDivisor.ordForm_pullbackRationalPluriForms_of_isIso
    e.hom (isBirationalMorphism_of_isIso e.hom).functionFieldMap_bijective Q E heq
    (ρB.toPluriForms sB)).symm

/-- The `1`-canonical form of the zero top form is zero. -/
private theorem toPluriForms_zero' {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} {n : ℕ} : (0 : RationalTopForms sX n).toPluriForms sX = 0 := by
  letI := functionFieldAlgebra sX
  exact (PiTensorProduct.tprod X.functionField
    (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k])).map_coord_zero
      (0 : Fin 1) rfl

/-- A prime divisor of a variety of dimension `n + 1` has dimension `n`. -/
private theorem topologicalKrullDim_primeDivisor_subscheme {k : Type u} [Field k] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsIntegral Y] [LocallyOfFiniteType sY] [IsLocallyNoetherian Y]
    [IsNormal Y] {n : ℕ} (hdim : topologicalKrullDim Y = (n + 1 : ℕ)) (E : Mori.PrimeDivisor Y) :
    topologicalKrullDim E.idealSheaf.subscheme = n := by
  rw [E.idealSheaf.subschemeι.isClosedEmbedding.toIsEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq,
    E.idealSheaf.range_subschemeι]
  change topologicalKrullDim (E.support : Set Y) = n
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  have h := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sY E.genericPoint
  rw [E.coheight_genericPoint, hdim] at h
  refine ENat.WithBot.add_one_cancel.mp ?_
  convert h using 1
  push_cast
  rfl

/-- **Equal differents give equal restrictions of the adjoint divisors**. Let `π_k : Y_k ⟶ U` be
projective morphisms from `ℚ`-factorial normal varieties of dimension `n + 1` to a normal
projective variety over a field `k` of characteristic zero, `χ : Y₁ ⤏ Y₂` a small birational map
over `U` with inverse `ψ`, and `T₁` a normal prime divisor of `Y₁` with normal transform
`T₂ = χ_* T₁`, such that the induced map `σ : T₁ ⤏ T₂` is an isomorphism `e`. Let `Γ₂` be an
`ℝ`-divisor on `Y₂` with `coeff_{T₂} Γ₂ = 1`, with `Θ₂ = Diff_{T₂}(Γ₂ - T₂)`,
`Θ₁ = Diff_{T₁}(ψ_* Γ₂ - T₁)` and `σ^* Θ₂ = Θ₁`. Let `ω ≠ 0` be a rational top form on `Y₂`, `ω₁`
the same form on `Y₁` through the identification `θ : k(Y₂) → k(Y₁)` of function fields along `χ`,
and `ρ_k ≠ 0` rational top forms on `T_k` with `ρ₂ = Res_{T₂} ω`, `ρ₁ = Res_{T₁} ω₁` and
`σ^* ρ₂ = ρ₁`. Then there are a restriction `G₁` of `div_{Y₁}(ω₁) + ψ_* Γ₂` to `T₁` and a
restriction `G₂` of `div_{Y₂}(ω) + Γ₂` to `T₂` with `G₁ = σ^* G₂`. -/
@[mmp "lem_bsl_morphism_near_divisor_restrictions"]
public theorem exists_isRestriction_eq_transformDivisor
    {k : Type u} [Field k] [CharZero k] {U Y₁ Y₂ : Scheme.{u}}
    {sU : U ⟶ Spec (.of k)} {s₁ : Y₁ ⟶ Spec (.of k)} {s₂ : Y₂ ⟶ Spec (.of k)}
    [IsIntegral Y₁] [IsLocallyNoetherian Y₁] [IsNormal Y₁] [CompactSpace Y₁]
    [LocallyOfFiniteType s₁]
    [IsIntegral Y₂] [IsLocallyNoetherian Y₂] [IsNormal Y₂] [CompactSpace Y₂]
    [LocallyOfFiniteType s₂] [Y₂.IsSeparated]
    (hUn : IsNormalVariety k sU) (hUp : Mori.IsProjectiveVariety k sU)
    {π₁ : Y₁ ⟶ U} {π₂ : Y₂ ⟶ U} (hπ₁ : IsGrothendieckProjective π₁)
    (hπ₂ : IsGrothendieckProjective π₂) (hs₁ : π₁ ≫ sU = s₁) (hs₂ : π₂ ≫ sU = s₂)
    (hY₁ : Fourfold.IsQFactorial s₁) (hY₂ : Fourfold.IsQFactorial s₂)
    {n : ℕ} (hn₁ : topologicalKrullDim Y₁ = (n + 1 : ℕ))
    (hn₂ : topologicalKrullDim Y₂ = (n + 1 : ℕ))
    {χ : Y₁.RationalMap Y₂} (hχ : IsSmallBirationalMapOver π₁ π₂ χ)
    {ψ : Y₂.RationalMap Y₁} (hψ : Mori.RationalMap.IsInverse χ ψ)
    {T₁ : Mori.PrimeDivisor Y₁} {T₂ : Mori.PrimeDivisor Y₂}
    (hT : Mori.RationalMap.transformPrimeDivisor χ T₁ = some T₂)
    [IsIntegral T₁.idealSheaf.subscheme] [IsLocallyNoetherian T₁.idealSheaf.subscheme]
    [CompactSpace T₁.idealSheaf.subscheme] [IsNormal T₁.idealSheaf.subscheme]
    [IsIntegral T₂.idealSheaf.subscheme] [IsLocallyNoetherian T₂.idealSheaf.subscheme]
    [CompactSpace T₂.idealSheaf.subscheme] [IsNormal T₂.idealSheaf.subscheme]
    (e : T₁.idealSheaf.subscheme ≅ T₂.idealSheaf.subscheme)
    (he : e.hom.toRationalMap = inducedMap χ hT)
    (hek : e.hom ≫ T₂.idealSheaf.subschemeι ≫ s₂ = T₁.idealSheaf.subschemeι ≫ s₁)
    {Γ₂ : RDivisor Y₂} (hΓ₂ : Γ₂.coeff T₂ = 1)
    {Θ₁ : RDivisor T₁.idealSheaf.subscheme} {Θ₂ : RDivisor T₂.idealSheaf.subscheme}
    (hΘ₂ : RDivisor.IsFormIndependentDifferent s₂ T₂.idealSheaf.subschemeι T₂ n
      (Γ₂ - Finsupp.single T₂ 1) Θ₂)
    (hΘ₁ : RDivisor.IsFormIndependentDifferent s₁ T₁.idealSheaf.subschemeι T₁ n
      (Mori.RationalMap.transformDivisor ψ Γ₂ - Finsupp.single T₁ 1) Θ₁)
    (hΘ : Mori.RationalMap.transformDivisor e.inv.toRationalMap Θ₂ = Θ₁)
    (θ : Y₂.functionField →+* Y₁.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y₂.fromSpecStalk (genericPoint Y₂) =
      χ.fromFunctionField)
    (hθk : letI := functionFieldAlgebra s₁; letI := functionFieldAlgebra s₂
      θ.comp (algebraMap k Y₂.functionField) = algebraMap k Y₁.functionField)
    {ω : RationalTopForms s₂ (n + 1)} {ω₁ : RationalTopForms s₁ (n + 1)}
    (hω₁ : letI := functionFieldAlgebra s₁; letI := functionFieldAlgebra s₂; letI := θ.toAlgebra
      haveI : IsScalarTower k Y₂.functionField Y₁.functionField := .of_algebraMap_eq' hθk.symm
      topFormsMap k Y₂.functionField Y₁.functionField (n + 1) ω = ω₁)
    {ρ₁ : RationalTopForms (T₁.idealSheaf.subschemeι ≫ s₁) n}
    {ρ₂ : RationalTopForms (T₂.idealSheaf.subschemeι ≫ s₂) n}
    (hω : ω ≠ 0) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hres₂ : IsTopFormResidue s₂ T₂.idealSheaf.subschemeι ω ρ₂)
    (hres₁ : IsTopFormResidue s₁ T₁.idealSheaf.subschemeι ω₁ ρ₁)
    (hρ : letI := functionFieldAlgebra (T₂.idealSheaf.subschemeι ≫ s₂)
      letI := functionFieldAlgebra (T₁.idealSheaf.subschemeι ≫ s₁)
      letI := functionFieldMapAlgebra e.hom
      haveI : IsScalarTower k T₂.idealSheaf.subscheme.functionField
          T₁.idealSheaf.subscheme.functionField := by
        have h := isScalarTower_functionFieldMap (T₂.idealSheaf.subschemeι ≫ s₂) e.hom
        rwa [hek] at h
      topFormsMap k T₂.idealSheaf.subscheme.functionField T₁.idealSheaf.subscheme.functionField
        n ρ₂ = ρ₁) :
    ∃ (G₁ : RDivisor T₁.idealSheaf.subscheme) (G₂ : RDivisor T₂.idealSheaf.subscheme),
      RDivisor.IsRestriction T₁.idealSheaf.subschemeι T₁
        (Divisor.toRDivisor (formDivisor s₁ ω₁) + Mori.RationalMap.transformDivisor ψ Γ₂) G₁ ∧
      RDivisor.IsRestriction T₂.idealSheaf.subschemeι T₂
        (Divisor.toRDivisor (formDivisor s₂ ω) + Γ₂) G₂ ∧
      Mori.RationalMap.transformDivisor e.inv.toRationalMap G₂ = G₁ := by
  classical
  haveI : IsProper π₁ := IsProjective.isProper hπ₁
  haveI : IsProper π₂ := IsProjective.isProper hπ₂
  haveI : IsSeparated sU := hUn.1.toIsSeparated
  haveI : IsSeparated s₁ := by rw [← hs₁]; infer_instance
  haveI : IsSeparated s₂ := by rw [← hs₂]; infer_instance
  have hV₁ : IsNormalVariety k (T₁.idealSheaf.subschemeι ≫ s₁) :=
    ⟨(Mori.isVariety_iff k _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
      inferInstance⟩
  have hV₂ : IsNormalVariety k (T₂.idealSheaf.subschemeι ≫ s₂) :=
    ⟨(Mori.isVariety_iff k _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
      inferInstance⟩
  have hdim₁ := topologicalKrullDim_primeDivisor_subscheme s₁ hn₁ T₁
  have hdim₂ := topologicalKrullDim_primeDivisor_subscheme s₂ hn₂ T₂
  have hT₁ : (formDivisor s₁ ω₁).coeff T₁ = -1 :=
    hres₁.coeff_formDivisor_eq_neg_one (P := T₁) rfl
  have hω₁ : ω₁ ≠ 0 := by
    rintro rfl
    have h0 : (formDivisor s₁ (0 : RationalTopForms s₁ (n + 1))).coeff T₁ = 0 := by
      change T₁.ordForm ((0 : RationalTopForms s₁ (n + 1)).toPluriForms s₁) = 0
      rw [toPluriForms_zero']
      simp
    rw [h0] at hT₁
    norm_num at hT₁
  have key := transformDivisor_inv_formDivisor_of_iso hV₁ hV₂ e hek hdim₁ hdim₂ hρ₁ hρ
  have hR₂ : RDivisor.IsRestriction T₂.idealSheaf.subschemeι T₂
      (Divisor.toRDivisor (formDivisor s₂ ω) + Finsupp.single T₂ 1 + (Γ₂ - Finsupp.single T₂ 1))
      (Θ₂ + Divisor.toRDivisor (formDivisor (T₂.idealSheaf.subschemeι ≫ s₂) ρ₂)) :=
    hΘ₂.2 ω ρ₂ hω hρ₂ hres₂ (hY₂.isCartierCombination _)
  have hR₁ : RDivisor.IsRestriction T₁.idealSheaf.subschemeι T₁
      (Divisor.toRDivisor (formDivisor s₁ ω₁) + Finsupp.single T₁ 1 +
        (Mori.RationalMap.transformDivisor ψ Γ₂ - Finsupp.single T₁ 1))
      (Θ₁ + Divisor.toRDivisor (formDivisor (T₁.idealSheaf.subschemeι ≫ s₁) ρ₁)) :=
    hΘ₁.2 ω₁ ρ₁ hω₁ hρ₁ hres₁ (hY₁.isCartierCombination _)
  have habel : ∀ {X : Scheme.{u}} (a b c : RDivisor X), a + b = a + c + (b - c) := by
    intros; abel
  refine ⟨Θ₁ + Divisor.toRDivisor (formDivisor (T₁.idealSheaf.subschemeι ≫ s₁) ρ₁),
    Θ₂ + Divisor.toRDivisor (formDivisor (T₂.idealSheaf.subschemeι ≫ s₂) ρ₂), ?_, ?_, ?_⟩
  · rw [habel _ _ (Finsupp.single T₁ 1)]; exact hR₁
  · rw [habel _ _ (Finsupp.single T₂ 1)]; exact hR₂
  · rw [map_add, hΘ, key]

end MMP.BCHM.RationalMap.IsSmallBirationalMapOver
