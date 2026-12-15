module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveOfLogDiscrepancy
public import MMP.AlgebraicGeometry.Morphisms.Birational.SmallLiftPushforward
public import MMP.AlgebraicGeometry.Positivity.NefPullback
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionComp
public import MMP.AlgebraicGeometry.Morphisms.Birational.FromFunctionFieldComp
public import MMP.AlgebraicGeometry.Morphisms.Birational.BirationalFunctionField

/-!
# Lifting a weak log canonical model to a small modification of its target

Let `π : X ⟶ U` be a morphism of normal projective varieties, `(X, Δ)` a log canonical pair and
`ψ : X ⤏ Z` a weak log canonical model of `K_X + Δ` over `U`, with structure morphism
`π_Z : Z ⟶ U` and `Γ = ψ_* Δ`. Let `ν : Z' ⟶ Z` be a projective birational morphism from a normal
variety such that `ν(Q')` is a prime divisor of `Z` for every prime divisor `Q'` of `Z'`, and put
`K_{Z'} = ν⁻¹_* K_Z` and `Γ' = ν⁻¹_* Γ`. If `K_{Z'} + Γ' = ν^*(K_Z + Γ)`, then
`ψ' = ν⁻¹ ∘ ψ : X ⤏ Z'` is a weak log canonical model of `K_X + Δ` over `U`, for the structure
morphism `π_Z ∘ ν`.

## Main results

* `BCHM.RationalMap.IsWeakLogCanonicalModel.of_compHom`: the lift `ψ'` of a weak log canonical
  model `ψ` along a crepant small modification `ν : Z' ⟶ Z` is a weak log canonical model.

## Implementation notes

The varieties are over `ℂ`, so the schemes live in `Scheme.{0}`, with structure morphisms `sX`,
`sZ`, `sZ'`, `sU` and `π`, `π_Z`, `ν` morphisms over `ℂ`.

The composite `ψ' = ν⁻¹ ∘ ψ` is any rational map `ψ' : X ⤏ Z'` with `ν ∘ ψ' = ψ`, that is
`ψ'.compHom ν = ψ`. Since `ν` is an isomorphism over a dense open subset of `Z` and `ψ` is
dominant, such a `ψ'` exists and is unique, and it is `ν⁻¹ ∘ ψ`.

That `ν(Q')` is a prime divisor of `Z` is the statement that the birational transform
`Mori.RationalMap.transformPrimeDivisor` of `Q'` under `ν` is a prime divisor: `ν` is proper, so
`ν(Q')` is closed. Then `ν_*` is a bijection between the prime divisors of `Z'` and those of `Z`,
with inverse the strict transform `ν⁻¹_*` (`Flips.birationalInverseTransform`); hence the
canonical divisor `K_{Z'}` with `ν_* K_{Z'} = K_Z` is `ν⁻¹_* K_Z`, and
`K_{Z'} + Γ' = ν⁻¹_* (K_Z + Γ)`. In `BCHM.RationalMap.IsWeakLogCanonicalModel`, `K_Z + Γ` is
written `ψ_* (K_X + Δ)`, so the crepancy hypothesis reads
`ν^* (ψ_* (K_X + Δ)) = ν⁻¹_* (ψ_* (K_X + Δ))`, the pull-back being the relation
`Flips.IsRCartierPullback`.

The projectivity of `X` and `Z'` follows from that of `U` and of `π` and `ν`, so it is not
assumed separately; normality of `U` is not used.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

/-- Two morphisms with the same composite with `g`, both landing over the biregular locus of `g`,
are equal. -/
private theorem eq_of_comp_eq_of_mem_biregularLocus_lift {W Y Z : Scheme.{0}} (g : Y ⟶ Z)
    {a b : W ⟶ Y} {h : W ⟶ Z} (ha' : a ≫ g = h) (hb' : b ≫ g = h)
    (hh : ∀ w, h w ∈ biregularLocus g) : a = b := by
  have : IsIso (g ∣_ biregularLocus g) := isBiregular_biregularLocus g
  have hab : a ≫ g = b ≫ g := ha'.trans hb'.symm
  have ha : ∀ w, g (a w) ∈ biregularLocus g := fun w => by
    rw [← Scheme.Hom.comp_apply, ha']; exact hh w
  have hb : ∀ w, g (b w) ∈ biregularLocus g := fun w => by
    rw [← Scheme.Hom.comp_apply, hb']; exact hh w
  have hra : Set.range a ⊆ Set.range (g ⁻¹ᵁ biregularLocus g).ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ha w
  have hrb : Set.range b ⊆ Set.range (g ⁻¹ᵁ biregularLocus g).ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hb w
  rw [← IsOpenImmersion.lift_fac (g ⁻¹ᵁ biregularLocus g).ι a hra,
    ← IsOpenImmersion.lift_fac (g ⁻¹ᵁ biregularLocus g).ι b hrb]
  congr 1
  rw [← cancel_mono (g ∣_ biregularLocus g), ← cancel_mono (biregularLocus g).ι]
  simp only [Category.assoc, morphismRestrict_ι]
  rw [IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac_assoc, hab]

/-- Composing a rational map with a composite of morphisms is composing twice. -/
private theorem compHom_comp_lift {X Y Z T : Scheme.{0}} [IsIntegral X] (h : X.RationalMap Y)
    (p : Y ⟶ Z) (q : Z ⟶ T) : h.compHom (p ≫ q) = (h.compHom p).compHom q := by
  refine Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_
  rw [MMP.Flips.RationalMap.fromFunctionField_compHom,
    MMP.Flips.RationalMap.fromFunctionField_compHom,
    MMP.Flips.RationalMap.fromFunctionField_compHom, Category.assoc]

/-- The lift `ψ'` with `ν ∘ ψ' = ψ` is `ψ` followed by the chosen inverse of `ν`. -/
private theorem eq_comp_inverse_of_compHom_eq {X Z Z' : Scheme.{0}} [IsIntegral X] [IsIntegral Z]
    [IsLocallyNoetherian Z] [IsNormal Z] [IsIntegral Z'] {ν : Z' ⟶ Z} [IsProper ν]
    (hν : IsBirationalMorphism ν) {ψ : X.RationalMap Z} [ψ.IsDominant]
    (hψb : Mori.RationalMap.IsBirational ψ) {ψ' : X.RationalMap Z'} (h : ψ'.compHom ν = ψ) :
    ψ' = ψ.comp (Mori.RationalMap.IsBirational.inverse hν) := by
  obtain ⟨θ, hθ⟩ := hψb.exists_functionField_ringHom
  refine Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_
  rw [Scheme.RationalMap.fromFunctionField_comp ψ _ _ hθ]
  refine eq_of_comp_eq_of_mem_biregularLocus_lift ν (h := ψ.fromFunctionField) ?_ ?_ ?_
  · rw [← MMP.Flips.RationalMap.fromFunctionField_compHom, h]
  · rw [Category.assoc, ← MMP.Flips.RationalMap.fromFunctionField_compHom,
      Mori.RationalMap.IsInverse.compHom_eq_id hν.isInverse_inverse,
      show Scheme.RationalMap.id Z = Scheme.Hom.toRationalMap (𝟙 Z) from rfl,
      MMP.Flips.RationalMap.fromFunctionField_hom, Category.comp_id, hθ]
  · intro w
    have hη : genericPoint Z ∈ biregularLocus ν :=
      MMP.Spreading.mem_biregularLocus_of_coheight_le_one_of_isNormal ν hν (y := genericPoint Z)
        (by
          have : Order.coheight (genericPoint Z) = 0 := Order.coheight_eq_zero.mpr
            fun b _ => Scheme.le_iff_specializes.mpr (genericPoint_specializes b)
          rw [this]; exact zero_le_one)
    rw [← hθ]
    have hy : (Spec.map (CommRingCat.ofHom θ) ≫ Z.fromSpecStalk (genericPoint Z)) w ∈
        Set.range (Z.fromSpecStalk (genericPoint Z)) := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hy
    exact hy.mem_open (biregularLocus ν).2 hη

/-- The identity rational map followed by a morphism is that morphism. -/
private theorem id_compHom_lift {Y T : Scheme.{0}} [IsIntegral Y] (p : Y ⟶ T) :
    (Scheme.RationalMap.id Y).compHom p = p.toRationalMap := by
  refine Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_
  rw [MMP.Flips.RationalMap.fromFunctionField_compHom,
    show Scheme.RationalMap.id Y = Scheme.Hom.toRationalMap (𝟙 Y) from rfl,
    MMP.Flips.RationalMap.fromFunctionField_hom, MMP.Flips.RationalMap.fromFunctionField_hom,
    Category.comp_id]

/-- A birational map is dominant. -/
private theorem isDominant_of_isBirational_lift {X Y : Scheme.{0}} {φ : X.RationalMap Y}
    (h : Mori.RationalMap.IsBirational φ) : φ.IsDominant := by
  obtain ⟨e, rfl⟩ := h
  exact (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr e.isDominant_toPartialMap_hom

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_lift {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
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

open MMP.Positivity in
/-- For a proper birational morphism `f : Y → X` of normal varieties of dimension `n` and a
canonical divisor `K_Y` of `Y`, there is a nonzero rational top form `ω` on `X` with
`div_Y(f^*ω) = K_Y` and `div_X(ω) = f_* K_Y`. -/
private theorem exists_divisorOfForm_eq_transformDivisor_lift {X' Y' : Scheme.{0}}
    {sX' : X' ⟶ Spec (.of ℂ)} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    [CompactSpace X'] [LocallyOfFiniteType sX'] [IsIntegral Y'] [IsLocallyNoetherian Y']
    [IsNormal Y'] [CompactSpace Y'] (hX : IsNormalVariety ℂ sX')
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

/-- The strict transform of `D` along a proper birational morphism has, along a prime divisor
`E` over `P`, the coefficient of `D` along `P`. -/
private theorem coeff_birationalInverseTransform_of_map_eq_lift
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : IsNormalVariety ℂ sX) {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X)
    {f : Y ⟶ X} [IsProper f] (hY : IsNormalVariety ℂ (f ≫ sX)) (hf : IsBirationalMorphism f)
    (E : Mori.PrimeDivisor Y) (P : Mori.PrimeDivisor X) (hEP : f E.genericPoint = P.genericPoint) :
    (birationalInverseTransform f hf D) E = D P := by
  have htr := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hEP
  have huniq : ∀ Q' : Mori.PrimeDivisor X,
      Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) Q' =
        some E → Q' = P := by
    intro Q' h'
    obtain ⟨E', hE', -, -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hX hY hf Q'
    have h'' := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hE'
    rw [h'] at h''
    obtain rfl := Option.some.inj h''
    exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective (hE'.symm.trans hEP)
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq htr huniq D

/-- `ν_* ν⁻¹_* D = D` for a proper birational morphism of normal varieties. -/
private theorem transformDivisor_birationalInverseTransform_lift
    {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : IsNormalVariety ℂ sX) {f : Y ⟶ X} [IsProper f] (hY : IsNormalVariety ℂ (f ≫ sX))
    (hf : IsBirationalMorphism f) (D : Divisor X) :
    Mori.RationalMap.transformDivisor (X := Y) f.toRationalMap (birationalInverseTransform f hf D) =
      D := by
  refine Finsupp.ext fun P => ?_
  obtain ⟨E, hEP, -, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hX hY hf P
  change (Mori.RationalMap.transformDivisor (X := Y) f.toRationalMap
    (birationalInverseTransform f hf D)) P = D P
  rw [htr]
  exact coeff_birationalInverseTransform_of_map_eq_lift hX D hY hf E P hEP

open scoped WithZero in
/-- A log discrepancy over a crepant strict transform is a log discrepancy over the original
pair: if `K_{Z'} + Γ' = ν^* (K_Z + Γ)` along a proper birational morphism `ν : Z' ⟶ Z` of normal
varieties, a valuation `V` of `k(Z')` with log discrepancy `b` over `(Z', Γ')` has the same log
discrepancy over `(Z, Γ)`, as a valuation of `k(Z)` through `ν^*`. -/
private theorem isLogDiscrepancy_of_isRCartierPullback_lift
    {Z Z' : Scheme.{0}} {sZ : Z ⟶ Spec (.of ℂ)} {ν : Z' ⟶ Z} [IsProper ν]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] [LocallyOfFiniteType sZ]
    [IsIntegral Z'] [IsLocallyNoetherian Z'] [IsNormal Z'] [CompactSpace Z']
    [LocallyOfFiniteType (ν ≫ sZ)]
    (hZ : IsNormalVariety ℂ sZ) (hZ' : IsNormalVariety ℂ (ν ≫ sZ)) (hν : IsBirationalMorphism ν)
    {n : ℕ} {KZ : Divisor Z} {Γ : RDivisor Z}
    (hKΓ : IsCartierCombination (Divisor.toRDivisor KZ + Γ))
    (hcrep : IsRCartierPullback ν (Divisor.toRDivisor KZ + Γ)
      (Divisor.toRDivisor (birationalInverseTransform ν hν KZ) +
        birationalInverseTransform ν hν Γ))
    {V : Valuation Z'.functionField ℤᵐ⁰} {b : ℝ}
    (hb : IsLogDiscrepancy (ν ≫ sZ) n (birationalInverseTransform ν hν KZ)
      (birationalInverseTransform ν hν Γ) V b) :
    haveI : IsDominant ν := hν.isDominant
    IsLogDiscrepancy sZ n KZ Γ (V.comap (functionFieldMap ν)) b := by
  haveI : IsDominant ν := hν.isDominant
  obtain ⟨a', hdisc, rfl⟩ := hb
  have hdisc' := hdisc
  obtain ⟨hK', hK'Γ', hcen, E, ω, m, r, L, hEV, hωK', hw⟩ := hdisc
  have hn : topologicalKrullDim Z' = n := hK'.topologicalKrullDim_eq
  have hnZ : topologicalKrullDim Z = n := by
    haveI := hZ.1
    haveI := hZ'.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sZ (ν ≫ sZ) hν).trans hn
  obtain ⟨τ, hτ0, hτdiv, hτpull⟩ :=
    exists_divisorOfForm_eq_transformDivisor_lift hZ hZ' hν hnZ hK'
  rw [transformDivisor_birationalInverseTransform_lift hZ hZ' hν] at hτdiv
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sZ hZ hnZ
  have hKZ : KZ.IsCanonicalDivisor sZ n := by
    rw [← hτdiv]
    exact hK₀.of_linearlyEquivalent (by
      simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hZ hK₀ hτ0)
  have key := (isDiscrepancy_comap_functionFieldMap_iff hZ hτ0 (by rw [hτdiv]; exact hKZ)
    (by rw [hτdiv]; exact hKΓ) ν hZ' hν (D_Y := birationalInverseTransform ν hν Γ)
    (by rw [hτdiv, hτpull]; exact hcrep) (by rw [hτpull]; exact hK') E a').2
    (by rw [hτpull, hEV]; exact hdisc')
  rw [hτdiv, hEV] at key
  exact ⟨a', key, rfl⟩

/-- Two identifications of function fields, compatible with `ψ = ψ' ≫ ν` and `ψ'`, differ by
`ν^*`. -/
private theorem eq_comp_functionFieldMap_of_compHom_eq_lift {X Z Z' : Scheme.{0}} [IsIntegral X]
    [IsIntegral Z] [IsIntegral Z'] {ν : Z' ⟶ Z} [IsDominant ν] {ψ : X.RationalMap Z}
    {ψ' : X.RationalMap Z'} (hψ' : ψ'.compHom ν = ψ) {θ : Z.functionField →+* X.functionField}
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Z.fromSpecStalk (genericPoint Z) = ψ.fromFunctionField)
    {θ' : Z'.functionField →+* X.functionField}
    (hθ' : Spec.map (CommRingCat.ofHom θ') ≫ Z'.fromSpecStalk (genericPoint Z') =
      ψ'.fromFunctionField) :
    θ = θ'.comp (functionFieldMap ν) := by
  have h1 : Spec.map (CommRingCat.ofHom θ) ≫ Z.fromSpecStalk (genericPoint Z) =
      Spec.map (CommRingCat.ofHom (θ'.comp (functionFieldMap ν))) ≫
        Z.fromSpecStalk (genericPoint Z) := by
    have hc : Spec.map (CommRingCat.ofHom θ') ≫ Mori.specFunctionFieldMap ν =
        Spec.map (CommRingCat.ofHom (θ'.comp (functionFieldMap ν))) :=
      (Spec.map_comp (CommRingCat.ofHom (functionFieldMap ν)) (CommRingCat.ofHom θ')).symm
    rw [hθ, ← hψ', MMP.Flips.RationalMap.fromFunctionField_compHom, ← hθ', Category.assoc,
      ← Mori.specFunctionFieldMap_comp_fromSpecStalk ν, ← Category.assoc, hc]
  exact congrArg CommRingCat.Hom.hom
    (Spec.map_injective ((cancel_mono (Z.fromSpecStalk (genericPoint Z))).1 h1))

/-- The inverse of a proper birational morphism `ν : Z' ⟶ Z` of normal varieties, with `ν(Q')` a
prime divisor for every prime divisor `Q'`, is a birational contraction over `U`. -/
private theorem isBirationalContractionOver_inverse_lift {Z Z' U : Scheme.{0}}
    {sZ : Z ⟶ Spec (.of ℂ)} {ν : Z' ⟶ Z} {πZ : Z ⟶ U} [IsProper ν]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [IsIntegral Z']
    (hZn : IsNormalVariety ℂ sZ) (hZ'v : AlgebraicGeometry.IsVariety ℂ (ν ≫ sZ))
    (hν : IsBirationalMorphism ν) (hπZ : IsProjective πZ) (hνπ : IsProjective (ν ≫ πZ))
    (hνQ' : ∀ Q' : Mori.PrimeDivisor Z', ∃ Q : Mori.PrimeDivisor Z,
      Q.genericPoint = ν Q'.genericPoint) :
    IsBirationalContractionOver πZ (ν ≫ πZ) (Mori.RationalMap.IsBirational.inverse hν) := by
  haveI : IsSeparated (Z ↘ ⊤_ Scheme) :=
    Helpers_thm_bqp_klt_compactification.isSeparated_terminal_of' hZn
  have hover : Flips.RationalMap.IsOver πZ (ν ≫ πZ) (Mori.RationalMap.IsBirational.inverse hν) := by
    unfold Flips.RationalMap.IsOver
    rw [compHom_comp_lift, Mori.RationalMap.IsInverse.compHom_eq_id hν.isInverse_inverse,
      id_compHom_lift]
  refine ⟨hπZ, hνπ, hν.isBirational_inverse, hover,
    isMorphismInCodimOne_of_isOver_of_isGrothendieckProjective hZn hνπ hover, ?_⟩
  intro F hF
  obtain ⟨Q, hQ⟩ := hνQ' F
  exact hF Q (Flips.transformPrimeDivisor_inverse_of_map_genericPoint_eq hZn ν hZ'v hν hQ.symm)

/-- Under a crepant small modification `ν : Z' ⟶ Z`, the composite `ψ ≫ ν⁻¹` is
`(K + Δ)`-non-positive. -/
private theorem isNonPositive_comp_inverse_lift
    {X Z Z' U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)} {ν : Z' ⟶ Z} {π : X ⟶ U} {πZ : Z ⟶ U}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] [LocallyOfFiniteType sZ]
    [Z.IsSeparated] [IsIntegral Z'] [IsLocallyNoetherian Z'] [IsNormal Z'] [CompactSpace Z']
    [LocallyOfFiniteType (ν ≫ sZ)] [QuasiCompact (ν ≫ sZ)] [IsProper ν] [IsDominant ν]
    [Mori.IsQuasiProjectiveVariety ℂ sU]
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {ψ : X.RationalMap Z} [ψ.IsDominant]
    (hπs : π ≫ sU = sX) (hπZs : πZ ≫ sU = sZ)
    (hZn : IsNormalVariety ℂ sZ) (hZ'n : IsNormalVariety ℂ (ν ≫ sZ))
    (hXq : Mori.IsQuasiProjectiveVariety ℂ sX) (hZ'q : Mori.IsQuasiProjectiveVariety ℂ (ν ≫ sZ))
    (hν : IsBirationalMorphism ν)
    (hνQ' : ∀ Q' : Mori.PrimeDivisor Z', ∃ Q : Mori.PrimeDivisor Z,
      Q.genericPoint = ν Q'.genericPoint)
    (hψnp : IsNonPositive sX sZ π πZ ψ (Divisor.toRDivisor K + Δ))
    (hnefZ : IsRelativelyNef ℂ sZ πZ
      (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ)))
    (hcrep : IsRCartierPullback ν
      (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ))
      (birationalInverseTransform ν hν
        (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ))))
    (hbc'' : IsBirationalContractionOver π (ν ≫ πZ)
      (ψ.comp (Mori.RationalMap.IsBirational.inverse hν)))
    (hnef : IsRelativelyNef ℂ (ν ≫ sZ) (ν ≫ πZ)
      (Mori.RationalMap.transformDivisor (ψ.comp (Mori.RationalMap.IsBirational.inverse hν))
        (Divisor.toRDivisor K + Δ)))
    (hK : K.IsCanonicalDivisor sX n) (hΔ : IsLogPair sX Δ)
    {θ : Z.functionField →+* X.functionField}
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Z.fromSpecStalk (genericPoint Z) = ψ.fromFunctionField)
    {θ' : Z'.functionField →+* X.functionField}
    (hθ' : Spec.map (CommRingCat.ofHom θ') ≫ Z'.fromSpecStalk (genericPoint Z') =
      (ψ.comp (Mori.RationalMap.IsBirational.inverse hν)).fromFunctionField)
    (hθθ' : θ = θ'.comp (functionFieldMap ν)) :
    IsNonPositive sX (ν ≫ sZ) π (ν ≫ πZ)
      (ψ.comp (Mori.RationalMap.IsBirational.inverse hν)) (Divisor.toRDivisor K + Δ) := by
  classical
  haveI : IsSeparated (Z ↘ ⊤_ Scheme) :=
    Helpers_thm_bqp_klt_compactification.isSeparated_terminal_of' hZn
  refine (isNonPositive_iff_forall_isExceptional_isLogDiscrepancy_le sU hXq hZ'q hπs
    (by rw [Category.assoc, hπZs]) hbc'' hK hΔ hnef θ' hθ').2 ?_
  intro F _ a b ha hb
  rw [transformDivisor_comp_inverse_eq_birationalInverseTransform (R := ℤ) ψ hν hνQ' K,
    transformDivisor_comp_inverse_eq_birationalInverseTransform (R := ℝ) ψ hν hνQ' Δ] at hb
  have e1 : Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor ψ K) +
        Mori.RationalMap.transformDivisor ψ Δ := by
    rw [map_add, transformDivisor_toRDivisor_lift]
  have hKΓ : IsCartierCombination (Divisor.toRDivisor (Mori.RationalMap.transformDivisor ψ K) +
      Mori.RationalMap.transformDivisor ψ Δ) := by
    obtain ⟨m, r, L, hL, hD, -⟩ := id hnefZ
    refine ⟨m, r, L, hL, ?_⟩
    rw [e1] at hD
    simpa only [toRDivisor_eq_mapCoeffs] using hD
  have hbi : ∀ D : Divisor Z, birationalInverseTransform ν hν (Divisor.toRDivisor D) =
      Divisor.toRDivisor (birationalInverseTransform ν hν D) := fun D =>
    transformDivisor_toRDivisor_lift _ D
  have hcrep' : IsRCartierPullback ν
      (Divisor.toRDivisor (Mori.RationalMap.transformDivisor ψ K) +
        Mori.RationalMap.transformDivisor ψ Δ)
      (Divisor.toRDivisor (birationalInverseTransform ν hν
        (Mori.RationalMap.transformDivisor ψ K)) +
        birationalInverseTransform ν hν (Mori.RationalMap.transformDivisor ψ Δ)) := by
    rwa [e1, map_add, hbi] at hcrep
  have hb'' := isLogDiscrepancy_of_isRCartierPullback_lift hZn hZ'n hν hKΓ hcrep' hb
  have hv : (F.divisorialValuation.comap θ').comap (functionFieldMap ν) =
      F.divisorialValuation.comap θ := by
    rw [hθθ']
    rfl
  rw [hv] at hb''
  exact hψnp.le_of_isLogDiscrepancy θ hθ ha hb''

/-- The body of `IsWeakLogCanonicalModel.of_compHom`, once the projectivity and finiteness
instances have been established. -/
private theorem isWeakLogCanonicalModel_of_compHom_lift
    {X Z Z' U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)} {ν : Z' ⟶ Z}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] [LocallyOfFiniteType sZ]
    [Z.IsSeparated] [IsIntegral Z'] [IsLocallyNoetherian Z'] [IsNormal Z'] [CompactSpace Z']
    [LocallyOfFiniteType (ν ≫ sZ)] [QuasiCompact (ν ≫ sZ)] [IsProper ν]
    [U.IsSeparated] [CompactSpace U] [Mori.IsQuasiProjectiveVariety ℂ sU]
    {π : X ⟶ U} {πZ : Z ⟶ U} (hπs : π ≫ sU = sX) (hπZs : πZ ≫ sU = sZ)
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {ψ : X.RationalMap Z}
    (hψ : IsWeakLogCanonicalModel sX sZ π πZ n K Δ ψ) (hνp : IsGrothendieckProjective ν)
    (hν : IsBirationalMorphism ν)
    (hνQ : ∀ Q' : Mori.PrimeDivisor Z', ∃ Q : Mori.PrimeDivisor Z,
      Mori.RationalMap.transformPrimeDivisor (X := Z') ν.toRationalMap Q' = some Q)
    (hcrep : IsRCartierPullback ν
      (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ))
      (birationalInverseTransform ν hν
        (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ))))
    (hZn : IsNormalVariety ℂ sZ) (hZ'n : IsNormalVariety ℂ (ν ≫ sZ))
    (hXp : Mori.IsProjectiveVariety ℂ sX) (hZ'p : Mori.IsProjectiveVariety ℂ (ν ≫ sZ))
    {ψ' : X.RationalMap Z'} (hψ' : ψ'.compHom ν = ψ) :
    IsWeakLogCanonicalModel sX (ν ≫ sZ) π (ν ≫ πZ) n K Δ ψ' := by
  classical
  have hψbc := hψ.isNonPositive.isBirationalContractionOver
  have hXn : IsNormalVariety ℂ sX := hψ.isLogCanonical.1.1
  have hπZ : IsProjective πZ := hψbc.isGrothendieckProjective_target
  have hνπ : IsProjective (ν ≫ πZ) := MMP.isProjective_comp hνp hπZ
  have hψb : Mori.RationalMap.IsBirational ψ := hψbc.isBirational
  haveI hψdom : ψ.IsDominant := isDominant_of_isBirational_lift hψb
  have hψ'eq := eq_comp_inverse_of_compHom_eq hν hψb hψ'
  subst hψ'eq
  haveI : IsDominant ν := hν.isDominant
  haveI : IsSeparated (Z ↘ ⊤_ Scheme) :=
    Helpers_thm_bqp_klt_compactification.isSeparated_terminal_of' hZn
  have hνQ' : ∀ Q' : Mori.PrimeDivisor Z', ∃ Q : Mori.PrimeDivisor Z,
      Q.genericPoint = ν Q'.genericPoint := fun Q' => by
    obtain ⟨Q, hQ⟩ := hνQ Q'
    exact ⟨Q, ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff ν Q' Q).1 hQ).symm⟩
  have hbc'' := hψbc.comp
    (isBirationalContractionOver_inverse_lift hZn hZ'n.1 hν hπZ hνπ hνQ') hXn
  have hnef : IsRelativelyNef ℂ (ν ≫ sZ) (ν ≫ πZ)
      (Mori.RationalMap.transformDivisor (ψ.comp (Mori.RationalMap.IsBirational.inverse hν))
        (Divisor.toRDivisor K + Δ)) := by
    rw [transformDivisor_comp_inverse_eq_birationalInverseTransform (R := ℝ) ψ hν hνQ']
    exact IsRCartierPullback.isRelativelyNef_of_isRelativelyNef (h := ν) rfl rfl hcrep
      hψ.isRelativelyNef
  haveI hZ'q : Mori.IsQuasiProjectiveVariety ℂ (ν ≫ sZ) :=
    IsProjectiveVariety.isQuasiProjectiveVariety ℂ _
  haveI hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    IsProjectiveVariety.isQuasiProjectiveVariety ℂ _
  have hK : K.IsCanonicalDivisor sX n := hψ.isLogCanonical.2.1
  have hΔ : IsLogPair sX Δ :=
    ⟨hXn, DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => (hψ.isLogCanonical.1.2 P).1, n, K,
      hK, hψ.isLogCanonical.2.2.1⟩
  obtain ⟨θ, hθ⟩ := hψb.exists_functionField_ringHom
  obtain ⟨θ', hθ'⟩ := hbc''.isBirational.exists_functionField_ringHom
  exact ⟨hψ.isLogCanonical, hZ'q,
    isNonPositive_comp_inverse_lift hπs hπZs hZn hZ'n hXq hZ'q hν hνQ' hψ.isNonPositive
      hψ.isRelativelyNef hcrep hbc'' hnef hK hΔ hθ hθ'
      (eq_comp_functionFieldMap_of_compHom_eq_lift hψ' hθ hθ'), hnef⟩

/-- **Lifting a weak log canonical model to a small modification of its target.** Let
`π : X ⟶ U` be a morphism to a projective variety `U` over `ℂ` and `ψ : X ⤏ Z` a weak log
canonical model of `K + Δ` over `U` (for `π_Z : Z ⟶ U`). Let `ν : Z' ⟶ Z` be a projective
birational morphism from a normal variety `Z'` such that `ν(Q')` is a prime divisor of `Z` for
every prime divisor `Q'` of `Z'`, and suppose that `ν⁻¹_* (ψ_* (K + Δ))` is the pull-back
`ν^* (ψ_* (K + Δ))`. Then the lift `ψ' : X ⤏ Z'` of `ψ`, with `ν ∘ ψ' = ψ`, is a weak log
canonical model of `K + Δ` over `U` for `π_Z ∘ ν`. -/
@[mmp "lem_bfm_weak_model_small_lift"]
public theorem IsWeakLogCanonicalModel.of_compHom
    {X Z Z' U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    {sZ' : Z' ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Z] [IsNormal Z]
    [IsIntegral Z'] [IsLocallyNoetherian Z'] [IsNormal Z']
    (hU : Mori.IsProjectiveVariety ℂ sU)
    {π : X ⟶ U} {πZ : Z ⟶ U} (hπs : π ≫ sU = sX) (hπZs : πZ ≫ sU = sZ)
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {ψ : X.RationalMap Z}
    (hψ : IsWeakLogCanonicalModel sX sZ π πZ n K Δ ψ)
    {ν : Z' ⟶ Z} (hνs : ν ≫ sZ = sZ') (hνp : IsGrothendieckProjective ν)
    (hν : IsBirationalMorphism ν)
    (hνQ : ∀ Q' : Mori.PrimeDivisor Z', ∃ Q : Mori.PrimeDivisor Z,
      Mori.RationalMap.transformPrimeDivisor (X := Z') ν.toRationalMap Q' = some Q)
    (hcrep : IsRCartierPullback ν
      (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ))
      (birationalInverseTransform ν hν
        (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Δ))))
    {ψ' : X.RationalMap Z'} (hψ' : ψ'.compHom ν = ψ) :
    IsWeakLogCanonicalModel sX sZ' π (ν ≫ πZ) n K Δ ψ' := by
  classical
  subst hνs
  have hψbc := hψ.isNonPositive.isBirationalContractionOver
  have hZv : AlgebraicGeometry.IsVariety ℂ sZ :=
    ((isQuasiProjectiveVariety_iff ℂ sZ).1 hψ.isQuasiProjectiveVariety_target).1
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI := ((AlgebraicGeometry.isProjectiveVariety_iff ℂ sU).1 hU).1
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : Mori.IsQuasiProjectiveVariety ℂ sU := IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  have hZ'p : Mori.IsProjectiveVariety ℂ (ν ≫ sZ) :=
    Mori.IsProjectiveVariety.of_isProjective hU
      (MMP.isProjective_comp hνp hψbc.isGrothendieckProjective_target)
      (by rw [Category.assoc, hπZs])
  have hZ'v : AlgebraicGeometry.IsVariety ℂ (ν ≫ sZ) :=
    ((AlgebraicGeometry.isProjectiveVariety_iff ℂ _).1 hZ'p).1
  haveI : IsProper ν := hνp.isProper
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (ν ≫ sZ) := hZ'v.toLocallyOfFiniteType
  haveI : QuasiCompact (ν ≫ sZ) := hZ'v.toQuasiCompact
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  haveI : CompactSpace Z' := QuasiCompact.compactSpace_of_compactSpace (ν ≫ sZ)
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : Z.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sZ]; infer_instance⟩
  exact isWeakLogCanonicalModel_of_compHom_lift hπs hπZs hψ hνp hν hνQ hcrep
    ⟨hZv, inferInstance⟩ ⟨hZ'v, inferInstance⟩
    (Mori.IsProjectiveVariety.of_isProjective hU hψbc.isGrothendieckProjective hπs) hZ'p hψ'

end MMP.BCHM.RationalMap
