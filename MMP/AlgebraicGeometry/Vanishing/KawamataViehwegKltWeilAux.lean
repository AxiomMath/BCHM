module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Cohomology.ProperCoherentSections
public import MMP.AlgebraicGeometry.Vanishing.KawamataViehwegRoundUp
public import MMP.AlgebraicGeometry.Vanishing.KawamataViehwegBirational
public import MMP.AlgebraicGeometry.Divisor.PushforwardDivisorialSheafIso
public import MMP.AlgebraicGeometry.Intersection.RIntersectionNumber
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionAlgebraAux
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Singularities.LogCanonicalOneResolution
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
Helpers of card `lem_bnv_kv_klt`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bnv_kv_klt` is a card.
-/

@[expose] public section

namespace Helpers_lem_bnv_kv_klt

open CategoryTheory AlgebraicGeometry
open scoped Stacks.SmallDerivedModel
open MMP.Mori MMP.Flips




/-- A pull-back of a rational combination of Cartier divisors is a `ℚ`-divisor. -/
theorem exists_qdivisor_isRCartierPullback
    {X W : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (g : W ⟶ X) [IsDominant g] {n : ℕ} (r : Fin n → ℚ) (L : Fin n → Divisor X)
    (hL : ∀ j, (L j).IsCartier) :
    ∃ Dq : QDivisor W, IsRCartierPullback g (∑ j, (r j : ℝ) • Divisor.toRDivisor (L j))
      (QDivisor.toRDivisor Dq) := by
  have hex : ∀ j, ∃ (hB : ∀ Z : irreducibleComponents W,
      g (componentGenericPoint W Z) ∉ (L j).supp) (L' : Divisor W), (L j).IsPullback g hB L' :=
    fun j => by
      have hB := MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant g (L j)
      obtain ⟨L', h⟩ := (hL j).exists_isPullback hB
      exact ⟨hB, L', h⟩
  choose hB L' hpb using hex
  refine ⟨∑ j, r j • Divisor.toQDivisor (L' j), ⟨n, fun j => (r j : ℝ), L, L', hL, rfl,
    fun j => ⟨hB j, hpb j⟩, ?_⟩⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine DivisorWithCoeffs.ext' fun F => ?_
  rw [QDivisor.coeff_toRDivisor]
  have h1 := Divisor.coeff_toQDivisor (L' j) F
  have h2 := Divisor.coeff_toRDivisor (L' j) F
  rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at h1 h2
  simp only [DivisorWithCoeffs.coeff_apply, Finsupp.smul_apply, smul_eq_mul, h1, h2]
  push_cast
  rfl

/-- The degree of a principal divisor along a proper curve is zero. -/
theorem degreeOn_principalDivisor_eq_zero {k : Type} [Field k] {X : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {sX : X ⟶ Spec (.of k)}
    [QuasiCompact sX] (C : ProperCurve sX) (φ : (RationalFunctions X)ˣ)
    (h : (principalDivisor φ).IsCartier) :
    (principalDivisor φ).degreeOn k sX C.ι C.dim_le h = 0 := by
  have := h.isInvertibleModule_divisorialSheaf
  have := (Divisor.isCartier_zero (X := X)).isInvertibleModule_divisorialSheaf
  have h1 : (principalDivisor φ).degreeOn k sX C.ι C.dim_le h =
      (0 : Divisor X).degreeOn k sX C.ι C.dim_le Divisor.isCartier_zero :=
    degreeOn_eq_of_iso k sX C.ι C.dim_le
      (Divisor.linearlyEquivalent_principalDivisor_zero φ).divisorialSheafIso
  rw [h1, Divisor.degreeOn_zero' k sX C.ι C.dim_le]



/-- A closed integral curve `i : C ⟶ Z` of a proper `ℂ`-scheme is, up to isomorphism over `Z`, the
proper curve `{x}⁻` of the image `x` of its generic point. -/
theorem exists_properCurve_iso' {Z : Scheme.{0}} (sZ : Z ⟶ Spec (.of ℂ)) [IsProper sZ]
    {C : Scheme.{0}} (i : C ⟶ Z) [IsClosedImmersion i] [IsIntegral C]
    (hC : topologicalKrullDim C = 1) :
    ∃ (C' : ProperCurve sZ) (e : C ≅ C'.scheme), e.hom ≫ C'.ι = i := by
  set x := i (genericPoint C)
  have hcl : closure (Set.range i) = closure ({x} : Set Z) := by
    have h1 : Set.range i = i '' closure ({genericPoint C} : Set C) := by
      rw [(genericPoint_spec C).def, Set.image_univ]
    rw [h1, ← Set.image_singleton]
    exact (closure_image_closure i.continuous)
  have hker : i.ker = (curveSubschemeAtι x).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_eq_vanishingIdeal_closure_range]
    congr 1
    exact TopologicalSpace.Closeds.ext (by
      rw [TopologicalSpace.Closeds.coe_closure, TopologicalSpace.Closeds.coe_closure, hcl])
  haveI := IsClosedImmersion.isIso_lift (curveSubschemeAtι x) i hker.symm
  set e := IsClosedImmersion.lift (curveSubschemeAtι x) i hker.symm.le
  have he : e ≫ curveSubschemeAtι x = i := IsClosedImmersion.lift_fac _ _ _
  have hdim : topologicalKrullDim (curveSubschemeAt x) = 1 := by
    rw [← hC]
    exact ((Scheme.homeoOfIso (asIso e)).isHomeomorph.topologicalKrullDim_eq).symm
  exact ⟨⟨x, isProperCurve_of_isProper sZ hdim⟩, asIso e, he⟩

/-- Intersection numbers are unchanged by an isomorphism of curves over `Z`. -/
theorem intersectionNumber_eq_of_iso_comp'' {Z : Scheme.{0}} [IsLocallyNoetherian Z]
    [IsNormal Z] (sZ : Z ⟶ Spec (.of ℂ)) [QuasiCompact sZ] {C C' : Scheme.{0}} (i : C ⟶ Z)
    (i' : C' ⟶ Z) [IsProper (i ≫ sZ)] [IsProper (i' ≫ sZ)] (hdim : topologicalKrullDim C ≤ 1)
    (hdim' : topologicalKrullDim C' ≤ 1) (e : C ≅ C') (he : e.hom ≫ i' = i) (D : QDivisor Z)
    (hD : D.IsQCartier) :
    D.intersectionNumber ℂ sZ i hdim hD = D.intersectionNumber ℂ sZ i' hdim' hD := by
  have := QuasiCompact.compactSpace_of_compactSpace sZ
  unfold QDivisor.intersectionNumber Divisor.degreeOn
  have := (QDivisor.isCartierDivisor_cartierIndex_smul hD).isCartier_toDivisor
    |>.isInvertibleModule_divisorialSheaf
  rw [MMP.Threefold.Resolution.degreeOn_eq_of_iso_comp ℂ sZ i i' hdim hdim' e he]





/-- On an integral scheme, the restriction of the germ at the generic point of a section over `O`
to `𝒦_X(O)` is the image of the section. -/
theorem rho_germ' {X : Scheme.{0}} [IsIntegral X] (O : X.Opens) (h : genericPoint X ∈ O)
    (s : Γ(X, O)) :
    restrictFunctionField X O (X.presheaf.germ O (genericPoint X) h s) =
      algebraMap Γ(X, O) _ s := by
  funext Z
  have hZ : componentGenericPoint X Z.1 ∈ O := Z.2
  have := Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
    O s h Z.1 hZ
  change ((rationalFunctionsEquivFunctionField X).symm _ ) Z.1 = X.presheaf.germ O _ hZ s
  exact this

/-- The map of function fields of a dominant morphism is computed on germs at the generic point. -/
theorem functionFieldMap_germ' {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (g : X ⟶ Y) [IsDominant g] (U : Y.Opens) (hU : genericPoint Y ∈ U)
    (hU' : genericPoint X ∈ g ⁻¹ᵁ U) (s : Γ(Y, U)) :
    functionFieldMap g (Y.presheaf.germ U (genericPoint Y) hU s) =
      X.presheaf.germ (g ⁻¹ᵁ U) (genericPoint X) hU' (g.app U s) := by
  have hg : g (genericPoint X) ∈ U := hU'
  rw [functionFieldMap, CommRingCat.comp_apply, TopCat.Presheaf.stalkCongr_hom]
  erw [TopCat.Presheaf.germ_stalkSpecializes_apply Y.presheaf hU _]
  erw [Scheme.Hom.germ_stalkMap_apply]

/-- `g_* 𝒪_W(M) ≅ 𝒪_X(N)` for a dominant morphism inducing an isomorphism of function fields,
once the sections agree. -/
theorem nonempty_iso_pushforward_divisorialSheaf_of_forall_mem_iff
    {X W : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] (g : W ⟶ X) [IsDominant g]
    (hbij : Function.Bijective (functionFieldMap g)) (N : Divisor X) (M : Divisor W)
    (h : ∀ (U : X.Opens) (φ : X.functionField),
      restrictFunctionField X U φ ∈ N.divisorialSubmodule U ↔
        restrictFunctionField W (g ⁻¹ᵁ U) (functionFieldMap g φ) ∈
          M.divisorialSubmodule (g ⁻¹ᵁ U)) :
    Nonempty ((Scheme.Modules.pushforward g).obj M.divisorialSheaf ≅ N.divisorialSheaf) := by
  have hC : ∀ (V : X.Opens) (r : Γ(X, V)), ∃ c : X.functionField,
      restrictFunctionField X ((𝟙 X) ⁻¹ᵁ V) c =
        algebraMap Γ(X, (𝟙 X) ⁻¹ᵁ V) _ ((𝟙 X : X ⟶ X).app V r) ∧
      restrictFunctionField W (g ⁻¹ᵁ V)
        (RingEquiv.ofBijective _ hbij c) = algebraMap Γ(W, g ⁻¹ᵁ V) _ (g.app V r) := by
    intro V r
    by_cases hV : genericPoint X ∈ V
    · have hW : genericPoint W ∈ g ⁻¹ᵁ V := by
        change g (genericPoint W) ∈ V
        rwa [MMP.Positivity.map_genericPoint_eq_of_isDominant g]
      refine ⟨X.presheaf.germ V (genericPoint X) hV r, rho_germ' V hV r, ?_⟩
      change restrictFunctionField W (g ⁻¹ᵁ V)
        (functionFieldMap g (X.presheaf.germ V (genericPoint X) hV r)) = _
      rw [functionFieldMap_germ' g V hV hW r]
      exact rho_germ' _ hW _
    · have h1 : genericPoint W ∉ g ⁻¹ᵁ V := fun h => hV (by
        change g (genericPoint W) ∈ V at h
        rwa [MMP.Positivity.map_genericPoint_eq_of_isDominant g] at h)
      haveI := Helpers_lem_voc_section_algebra_non_positive.subsingleton_rationalFunctionsPresheaf_obj
        _ h1
      haveI := Helpers_lem_voc_section_algebra_non_positive.subsingleton_rationalFunctionsPresheaf_obj
        ((𝟙 X) ⁻¹ᵁ V) hV
      exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  obtain ⟨e⟩ := nonempty_iso_pushforward_divisorialSheaf
    (X := X) (Y := W) (S := X) (𝟙 X) g
    (MMP.Positivity.map_genericPoint_eq_of_isDominant g).symm N M
    (RingEquiv.ofBijective _ hbij) hC (fun V c => h V c)
  exact ⟨e.symm ≪≫ (Scheme.Modules.pushforwardId X).app _⟩

/-- Vanishing of the hypercohomology of `ℱ[0]` over `k` is vanishing of the sheaf cohomology. -/
theorem subsingleton_derivedCohomologyOverField_iff_isZero' {k : Type} [Field k]
    {X : Scheme.{0}} (s : X ⟶ Spec (.of k)) (M : X.Modules) (m : ℕ) :
    Subsingleton (Stacks.Duality.derivedCohomologyOverField s
      ((DerivedCategory.singleFunctor X.Modules 0).obj M) (m : ℤ)) ↔
      Limits.IsZero ((Hfunctor X.ringCatSheaf ⊤ m).obj M) := by
  rw [← (Stacks.Duality.cohomologyOverFieldIsoDerivedCohomologyOverField k s M
      m).toLinearEquiv.toEquiv.subsingleton_congr,
    (cohomologyOverFieldAddEquivHgroup k s M m).toEquiv.subsingleton_congr]
  exact ⟨fun _ => AddCommGrpCat.isZero_of_subsingleton _, AddCommGrpCat.subsingleton_of_isZero⟩

/-- **Descent of cohomology vanishing along a map without higher direct images.** -/
theorem subsingleton_cohomologyOverField_of_isZero_rightDerived
    {X W : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ)) (g : W ⟶ X) (M : W.Modules) (F : X.Modules)
    (e : (Scheme.Modules.pushforward g).obj M ≅ F)
    (hR : ∀ q : ℕ, 0 < q → Limits.IsZero (((Scheme.Modules.pushforward g).rightDerived q).obj M))
    (i : ℕ)
    (hW : Subsingleton (Stacks.Duality.derivedCohomologyOverField (g ≫ sX)
      ((DerivedCategory.singleFunctor W.Modules 0).obj M) (i : ℤ))) :
    Subsingleton (cohomologyOverField ℂ sX F i) := by
  have hT := (subsingleton_derivedCohomologyOverField_iff_isZero' (g ≫ sX) M i).1 hW
  have h2 : Limits.IsZero ((Hfunctor X.ringCatSheaf ⊤ i).obj F) :=
    (hT.of_iso
      (Stacks.LeraySections.schemeCohomologyIsoOfVanishingHigherDirectImages g hR i).symm).of_iso
      ((Hfunctor X.ringCatSheaf ⊤ i).mapIso e.symm)
  rw [(cohomologyOverFieldAddEquivHgroup ℂ sX F i).toEquiv.subsingleton_congr]
  exact AddCommGrpCat.subsingleton_of_isZero h2

/-- A `ℚ`-divisor has an integral multiple. -/
theorem exists_pos_smul_mem_range_toQDivisor' {Y : Scheme.{0}} (B : QDivisor Y) :
    ∃ m : ℕ, 0 < m ∧ ∃ B' : Divisor Y, Divisor.toQDivisor B' = ((m : ℤ) • B) := by
  refine ⟨∏ E ∈ B.support, (B E).den, Finset.prod_pos fun E _ => (B E).den_pos, ?_⟩
  refine (QDivisor.mem_range_toQDivisor_iff (((∏ E ∈ B.support, (B E).den : ℕ) : ℤ) • B)).mpr
    fun E => ?_
  by_cases hE : E ∈ B.support
  · obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun E => (B E).den) hE
    refine ⟨t * (B E).num, ?_⟩
    change (((∏ E ∈ B.support, (B E).den : ℕ) : ℤ) • B) E = _
    rw [Finsupp.smul_apply, ht, zsmul_eq_mul]
    push_cast
    rw [mul_comm ((B E).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  · refine ⟨0, ?_⟩
    change (((∏ E ∈ B.support, (B E).den : ℕ) : ℤ) • B) E = _
    rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hE, smul_zero, Int.cast_zero]

/-- The degree identity on a smooth variety: if `A = M + B` as `ℚ`-divisors then
`deg_C 𝒪(A) = (M · C) + ∑ B_E deg_C 𝒪(E)`. -/
theorem degreeOn_eq_intersectionNumber_add_sum {W : Scheme.{0}}
    {sW : W ⟶ Spec (.of ℂ)} [IsLocallyNoetherian W] [IsNormal W] [QuasiCompact sW]
    (hsm : IsSmoothScheme sW) (A : Divisor W) (M B : QDivisor W)
    (hAMB : Divisor.toQDivisor A = M + B) (C : ProperCurve sW) :
    (A.degreeOn ℂ sW C.ι C.dim_le (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm A) :
        ℚ) =
      M.intersectionNumber ℂ sW C.ι C.dim_le (MMP.Fourfold.isQCartier_of_isSmoothScheme hsm M) +
        ∑ E ∈ B.support, B E * (Divisor.degreeOn ℂ sW C.ι C.dim_le
          (Finsupp.single E 1)
            (MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme hsm E) : ℚ) := by
  obtain ⟨m, hm, B', hB'⟩ := exists_pos_smul_mem_range_toQDivisor' B
  have hD : Divisor.toQDivisor ((m : ℤ) • A - B') = (m : ℚ) • M := by
    rw [map_sub, map_zsmul, hB', hAMB, smul_add, add_sub_cancel_right,
      ← Int.cast_smul_eq_zsmul ℚ]
    simp
  have hB'E : ∀ E, (B' E : ℚ) = m * B E := fun E => by
    have := congrArg (fun D : QDivisor W => D.coeff E) hB'
    simp only [Divisor.coeff_toQDivisor] at this
    refine this.trans ?_
    change (((m : ℤ) • B) E) = _
    rw [Finsupp.smul_apply, zsmul_eq_mul]
    push_cast
    rfl
  have hDc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm ((m : ℤ) • A - B')
  rw [QDivisor.intersectionNumber_eq_of_smul ℂ sW C.ι C.dim_le M _ hm _ hDc hD]
  let φ : Divisor W →+ ℤ :=
    { toFun := fun D => D.degreeOn ℂ sW C.ι C.dim_le
        (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D)
      map_zero' := Divisor.degreeOn_zero' ℂ sW C.ι C.dim_le
      map_add' := fun D D' => Divisor.degreeOn_add ℂ sW C.ι C.dim_le D D' _ _ }
  have hφ : ∀ D, D.degreeOn ℂ sW C.ι C.dim_le
      (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D) = φ D := fun _ => rfl
  have hsupp : B'.support ⊆ B.support := fun E hE => by
    rw [Finsupp.mem_support_iff] at hE ⊢
    intro h0
    have := hB'E E
    rw [h0, mul_zero] at this
    exact hE (by exact_mod_cast this)
  have hB'sum : φ B' = ∑ E ∈ B.support, B' E * φ (Finsupp.single E 1) := by
    conv_lhs => rw [← Finsupp.sum_single B',
      Finsupp.sum_of_support_subset B' hsupp _ (fun _ _ => Finsupp.single_zero _)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [← Finsupp.smul_single_one, map_zsmul, smul_eq_mul]
  simp only [hφ]
  rw [map_sub, map_zsmul, hB'sum, smul_eq_mul]
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  simp only [hB'E]
  have : ∑ E ∈ B.support, (m : ℚ) * B E * (φ (Finsupp.single E 1) : ℚ) =
      m * ∑ E ∈ B.support, B E * (φ (Finsupp.single E 1) : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  field_simp
  ring

/-- If the fractional part of a rational number vanishes, it equals its round-up. -/
theorem ceil_sub_self_eq_zero_of_fract_eq_zero {c : ℚ} (h : Int.fract c = 0) :
    (⌈c⌉ : ℚ) - c = 0 := by
  have h1 : c = (⌊c⌋ : ℚ) := by unfold Int.fract at h; linarith
  have h2 : ⌈c⌉ = ⌊c⌋ := by
    conv_lhs => rw [h1]
    exact Int.ceil_intCast _
  rw [h2]
  linarith

/-- A projective variety carries an ample Cartier divisor. -/
theorem exists_isCartier_isAmple' {k : Type} [Field k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsProjectiveVariety k sX]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] :
    ∃ H : Divisor X, ∃ hH : H.IsCartier, H.IsAmple hH := by
  have hX := (AlgebraicGeometry.isProjectiveVariety_iff k sX).1 ‹_›
  haveI : IsIntegral X := hX.1.toIsIntegral
  obtain ⟨-, L, hLinv, hLamp⟩ :=
    Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective sX hX.2.isHQuasiProjective
  have hL : Stacks.Ample.IsAmple X L :=
    Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine sX L hLamp
  obtain ⟨I, hI, -, -, n, hn, ⟨eX⟩⟩ :=
    MMP.Threefold.Resolution.exists_isEffectiveCartierDivisor_of_isAmple L hL isClosed_empty
      (Set.notMem_empty (genericPoint X))
  obtain ⟨H, -, hHc, ⟨eH⟩, -⟩ :=
    MMP.Threefold.Resolution.exists_divisor_of_isEffectiveCartierDivisor I hI
  haveI := hHc.isInvertibleModule_divisorialSheaf
  exact ⟨H, hHc, (Stacks.RelativeVeryAmple.isAmple_congr _ _ (eX ≪≫ eH.symm)).mp
    (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple L n hn hL)⟩

end Helpers_lem_bnv_kv_klt
