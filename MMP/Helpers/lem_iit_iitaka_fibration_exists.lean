module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Morphisms.SteinFactorization
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveFieldExtension
public import MMP.AlgebraicGeometry.Analytic.PluriformIntegrableGauge
public import MMP.AlgebraicGeometry.MMP.Abundance.NumericalDimensionOnePencil
public import MMP.AlgebraicGeometry.ProjectiveSpace.LinearProjection
public import MMP.AlgebraicGeometry.Positivity.FreeDivisorSteinFactorization
public import MMP.AlgebraicGeometry.Positivity.BigCartierCriteria
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.FormOrders

/-!
Helpers of card `lem_iit_iitaka_fibration_exists`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_iit_iitaka_fibration_exists` is a card.
-/

@[expose] public section

namespace Helpers_lem_iit_iitaka_fibration_exists

universe u v

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections
open Stacks.AlgebraicGeometry.ProjDegreeOneRepresents (pullbackTwistOne pullbackSectionOne)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open HomogeneousLocalization





section Free

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]


end Free

section Chart


variable (k : Type u) [Field k] {ι : Type u}

/-- The coordinate `x_v` of `𝐏(k^{(ι)})`, an element of degree one of `Sym_k(k^{(ι)})`. -/
noncomputable abbrev coord (v : ι) : SymmetricAlgebra k (ι →₀ k) :=
  (degreeOneElement k (ι →₀ k) (Finsupp.single v 1) : SymmetricAlgebra k (ι →₀ k))

theorem coord_mem (v : ι) : coord k v ∈ grading k (ι →₀ k) 1 :=
  (degreeOneElement k (ι →₀ k) (Finsupp.single v 1)).2

/-- The degree-zero fraction `x_v / x_{v₀}`. -/
noncomputable def coordRatio (v₀ v : ι) : Away (grading k (ι →₀ k)) (coord k v₀) :=
  Away.mk (grading k (ι →₀ k)) (coord_mem k v₀) 1 (coord k v) (by simpa using coord_mem k v)

/-- The degree-zero part of `Sym_k V` is `k`. -/
theorem exists_algebraMap_eq (z : grading k (ι →₀ k) 0) :
    ∃ r : k, algebraMap k (grading k (ι →₀ k) 0) r = z := by
  have hz := z.2
  simp only [Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.grading,
    SymPow.symmetricPower, pow_zero, Submodule.one_eq_range] at hz
  obtain ⟨r, hr⟩ := hz
  exact ⟨r, Subtype.ext hr⟩

/-- `Sym_k V` is generated over its degree-zero part by the coordinates. -/
theorem adjoin_range_coord :
    Algebra.adjoin (grading k (ι →₀ k) 0) (Set.range (coord k (ι := ι))) = ⊤ := by
  have hsc : ∀ (r : k) (x : SymmetricAlgebra k (ι →₀ k)),
      r • x = (algebraMap k (grading k (ι →₀ k) 0) r) • x := by
    intro r x
    rw [Algebra.smul_def, Algebra.smul_def]
    rfl
  rw [eq_top_iff]
  rintro a -
  induction a using SymmetricAlgebra.induction with
  | ι w =>
    rw [← Finsupp.sum_single w, map_finsuppSum]
    refine Subalgebra.sum_mem _ fun v _ => ?_
    change SymmetricAlgebra.ι k _ (Finsupp.single v (w v)) ∈ _
    have h1 : Finsupp.single v (w v) = w v • Finsupp.single v (1 : k) := by simp
    rw [h1, map_smul, hsc]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self v)) _
  | algebraMap r =>
    exact Subalgebra.algebraMap_mem
      (Algebra.adjoin (grading k (ι →₀ k) 0) (Set.range (coord k (ι := ι))))
      (algebraMap k (grading k (ι →₀ k) 0) r)
  | add x y hx hy => exact add_mem hx hy
  | mul x y hx hy => exact mul_mem hx hy

/-- A monomial `∏ x_v ^ {a_v} / x_{v₀} ^ {∑ a_v}` is the product of the powers of the ratios. -/
theorem away_mk_prod_eq [Fintype ι] (v₀ : ι) (a : ℕ) (ai : ι → ℕ) (hai : ∑ x, ai x = a)
    (h : ∏ i, coord k i ^ ai i ∈ grading k (ι →₀ k) (a • 1)) :
    Away.mk (grading k (ι →₀ k)) (coord_mem k v₀) a (∏ i, coord k i ^ ai i) h =
      ∏ i, coordRatio k v₀ i ^ ai i := by
  apply HomogeneousLocalization.val_injective
  symm
  rw [← HomogeneousLocalization.algebraMap_apply, map_prod]
  simp only [map_pow, HomogeneousLocalization.algebraMap_apply, Away.val_mk, coordRatio,
    Localization.mk_pow, Localization.mk_prod]
  congr 1
  ext
  simp [← hai, Finset.prod_pow_eq_pow_sum]

/-- The chart ring `Sym_k(k^{(ι)})_{(x_{v₀})}` is generated over the degree-zero part by the
ratios `x_v / x_{v₀}`. -/
theorem adjoin_range_coordRatio [Fintype ι] (v₀ : ι) :
    Algebra.adjoin (grading k (ι →₀ k) 0) (Set.range (coordRatio k v₀)) = ⊤ := by
  classical
  rw [eq_top_iff, ← Away.adjoin_mk_prod_pow_eq_top (coord_mem k v₀) ι (coord k)
    (adjoin_range_coord k) (fun _ => 1) (fun i => by simpa using coord_mem k i)]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨a, ai, hai, -, rfl⟩
  rw [SetLike.mem_coe, away_mk_prod_eq k v₀ a ai (by simpa using hai)]
  exact Subalgebra.prod_mem _ fun i _ =>
    Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _

/-- A ring map out of the chart ring which is `k`-linear on the constants sends the chart ring
into the `k`-algebra generated by the images of the ratios. -/
theorem map_mem_adjoin_coordRatio [Fintype ι] (v₀ : ι) {R : Type*} [CommRing R]
    [Algebra k R] (ρ : Away (grading k (ι →₀ k)) (coord k v₀) →+* R)
    (hρ : ∀ r : k, ρ (HomogeneousLocalization.fromZeroRingHom (grading k (ι →₀ k)) _
      (algebraMap k (grading k (ι →₀ k) 0) r)) = algebraMap k R r)
    (a : Away (grading k (ι →₀ k)) (coord k v₀)) :
    ρ a ∈ Algebra.adjoin k (Set.range fun w => ρ (coordRatio k v₀ w)) := by
  have ha : a ∈ Algebra.adjoin (grading k (ι →₀ k) 0) (Set.range (coordRatio k v₀)) := by
    rw [adjoin_range_coordRatio]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨w, rfl⟩
  | algebraMap c =>
    obtain ⟨r, rfl⟩ := exists_algebraMap_eq k c
    erw [hρ r]
    exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem germ_app_app_eq {X A B C : Scheme.{u}} (Φ : X ⟶ A) (T : A ⟶ B) (S : B ⟶ C)
    (s : X ⟶ C) (h : Φ ≫ T ≫ S = s) (x : Γ(B, ⊤)) (z : Γ(C, ⊤)) (hx : x = (S.appTop).hom z)
    (η : X) (hη : η ∈ Φ ⁻¹ᵁ (T ⁻¹ᵁ ⊤)) :
    (X.presheaf.germ (Φ ⁻¹ᵁ (T ⁻¹ᵁ ⊤)) η hη).hom ((Φ.app (T ⁻¹ᵁ ⊤)).hom ((T.app ⊤).hom x)) =
      (X.presheaf.germ ⊤ η trivial).hom ((s.appTop).hom z) := by
  subst h hx
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rfl

/-- The pull-back by a `k`-morphism `Φ` of a constant of the chart ring is the constant. -/
theorem stalkMap_germ_awayToSection_constant [Fintype ι] (v₀ : ι)
    {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (.of k))
    (Φ : X ⟶ projectiveSpaceOfModule k (ι →₀ k))
    (hΦ : Φ ≫ projectiveSpaceOfModuleToSpec k (ι →₀ k) = s)
    (hη : Φ (genericPoint X) ∈ Proj.basicOpen (grading k (ι →₀ k)) (coord k v₀)) (r : k) :
    letI := MMP.Mori.functionFieldAlgebra s
    (Φ.stalkMap (genericPoint X)).hom
      ((projectiveSpaceOfModule k (ι →₀ k)).presheaf.germ
        (Proj.basicOpen (grading k (ι →₀ k)) (coord k v₀)) (Φ (genericPoint X)) hη
        ((Proj.awayToSection (grading k (ι →₀ k)) (coord k v₀)).hom
          (HomogeneousLocalization.fromZeroRingHom (grading k (ι →₀ k)) _
            (algebraMap k (grading k (ι →₀ k) 0) r)))) =
      algebraMap k X.functionField r := by
  letI := MMP.Mori.functionFieldAlgebra s
  have hdeg := coord_mem k v₀
  have hp : projectiveSpaceOfModuleToSpec k (ι →₀ k) =
      Proj.toSpecZero (grading k (ι →₀ k)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (grading k (ι →₀ k) 0))) := rfl
  have hn := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k (grading k (ι →₀ k) 0)))) r
  simp only [ConcreteCategory.comp_apply] at hn
  have hc := Stacks.AlgebraicGeometry.ProjTripleStructureMorphism.toSpecZero_appLE_apply
    (grading k (ι →₀ k)) hdeg one_pos (algebraMap k (grading k (ι →₀ k) 0) r)
  rw [← hc]
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
  rw [TopCat.Presheaf.germ_res_apply, Scheme.Hom.germ_stalkMap_apply]
  have key : algebraMap k X.functionField r =
      (X.presheaf.germ ⊤ (genericPoint X) trivial).hom
        (s.appTop ((Scheme.ΓSpecIso (.of k)).inv.hom r)) := rfl
  rw [key]
  have hΦ' : Φ ≫ Proj.toSpecZero (grading k (ι →₀ k)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (grading k (ι →₀ k) 0))) = s := by
    rw [← hΦ, hp]
  have hn' : (Scheme.ΓSpecIso (.of (grading k (ι →₀ k) 0))).inv.hom
      (algebraMap k (grading k (ι →₀ k) 0) r) =
      (Spec.map (CommRingCat.ofHom (algebraMap k (grading k (ι →₀ k) 0)))).appTop
        ((Scheme.ΓSpecIso (.of k)).inv.hom r) := hn
  exact germ_app_app_eq Φ (Proj.toSpecZero (grading k (ι →₀ k)))
    (Spec.map (CommRingCat.ofHom (algebraMap k (grading k (ι →₀ k) 0)))) s hΦ' _ _ hn'
    (genericPoint X) _

/-- The chart `D₊(x_{v₀})` of `𝐏(k^{(ι)})` is the spectrum of the degree-zero localization, so
`awayToSection` is surjective. -/
theorem surjective_awayToSection [Fintype ι] (v₀ : ι) :
    Function.Surjective (Proj.awayToSection (grading k (ι →₀ k)) (coord k v₀)).hom := by
  have h := ConcreteCategory.bijective_of_isIso
    (Proj.basicOpenIsoAway (grading k (ι →₀ k)) (coord k v₀) (coord_mem k v₀) one_pos).hom
  rw [Proj.basicOpenIsoAway_hom] at h
  exact h.2

/-- If the images in the function field of the chart ratios `x_w / x_{v₀}` lie in a subfield
`E` containing `k`, so does the image of every function on the chart. -/
theorem stalkMap_germ_mem_of_ratios_mem [Fintype ι] (v₀ : ι)
    {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (.of k))
    (Φ : X ⟶ projectiveSpaceOfModule k (ι →₀ k))
    (hΦ : Φ ≫ projectiveSpaceOfModuleToSpec k (ι →₀ k) = s)
    (hη : Φ (genericPoint X) ∈ Proj.basicOpen (grading k (ι →₀ k)) (coord k v₀))
    (E : @IntermediateField k X.functionField _ _ (MMP.Mori.functionFieldAlgebra s))
    (hE : ∀ w : ι, (Φ.stalkMap (genericPoint X)).hom
      ((projectiveSpaceOfModule k (ι →₀ k)).presheaf.germ
        (Proj.basicOpen (grading k (ι →₀ k)) (coord k v₀)) (Φ (genericPoint X)) hη
        ((Proj.awayToSection (grading k (ι →₀ k)) (coord k v₀)).hom (coordRatio k v₀ w))) ∈ E)
    (g : Γ(projectiveSpaceOfModule k (ι →₀ k),
      Proj.basicOpen (grading k (ι →₀ k)) (coord k v₀))) :
    (Φ.stalkMap (genericPoint X)).hom
      ((projectiveSpaceOfModule k (ι →₀ k)).presheaf.germ
        (Proj.basicOpen (grading k (ι →₀ k)) (coord k v₀)) (Φ (genericPoint X)) hη g) ∈ E := by
  letI := MMP.Mori.functionFieldAlgebra s
  obtain ⟨a, rfl⟩ := surjective_awayToSection k v₀ g
  let ρ : Away (grading k (ι →₀ k)) (coord k v₀) →+* X.functionField :=
    ((Φ.stalkMap (genericPoint X)).hom.comp
      ((projectiveSpaceOfModule k (ι →₀ k)).presheaf.germ
        (Proj.basicOpen (grading k (ι →₀ k)) (coord k v₀)) (Φ (genericPoint X)) hη).hom).comp
      (Proj.awayToSection (grading k (ι →₀ k)) (coord k v₀)).hom
  have hρ : ∀ r : k, ρ (HomogeneousLocalization.fromZeroRingHom (grading k (ι →₀ k)) _
      (algebraMap k (grading k (ι →₀ k) 0) r)) = algebraMap k X.functionField r := fun r =>
    stalkMap_germ_awayToSection_constant k v₀ s Φ hΦ hη r
  have := map_mem_adjoin_coordRatio k v₀ ρ hρ a
  refine (Algebra.adjoin_le ?_ : Algebra.adjoin k (Set.range fun w => ρ (coordRatio k v₀ w)) ≤
    E.toSubalgebra) this
  rintro _ ⟨w, rfl⟩
  exact hE w

end Chart

section Image

theorem germ_stalkMap_comp_eq {X Y A : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] (τ : Y ⟶ A) (D : A.Opens)
    (hη : (f ≫ τ) (genericPoint X) ∈ D)
    [Nonempty (τ ⁻¹ᵁ D)] [Nonempty (f ⁻¹ᵁ (τ ⁻¹ᵁ D))] (g : Γ(A, D)) :
    ((f ≫ τ).stalkMap (genericPoint X)).hom
      ((A.presheaf.germ D ((f ≫ τ) (genericPoint X)) hη).hom g) =
    functionFieldMap f (Y.germToFunctionField (τ ⁻¹ᵁ D) ((τ.app D).hom g)) := by
  rw [functionFieldMap_germToFunctionField_app f, Scheme.Hom.germ_stalkMap_apply]
  rw [Scheme.Hom.comp_app]
  rfl

/-- If `τ : Y ⟶ A` is integral and the pull-backs to the function field of `X` of the functions on
an affine open `D ⊆ A` through which `f ≫ τ` passes generically lie in a subfield `E`, then the
image in `K(X)` of every element of `K(Y)` is algebraic over `E`. -/
theorem isAlgebraic_functionFieldMap {k : Type u} [Field k] {X Y A : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (s : X ⟶ Spec (.of k)) (f : X ⟶ Y) [IsDominant f]
    (τ : Y ⟶ A) [IsIntegralHom τ] (D : A.Opens) (hD : IsAffineOpen D)
    (hη : (f ≫ τ) (genericPoint X) ∈ D)
    (E : @IntermediateField k X.functionField _ _ (MMP.Mori.functionFieldAlgebra s))
    (hE : ∀ g : Γ(A, D), ((f ≫ τ).stalkMap (genericPoint X)).hom
      ((A.presheaf.germ D ((f ≫ τ) (genericPoint X)) hη).hom g) ∈ E)
    (z : Y.functionField) :
    letI := MMP.Mori.functionFieldAlgebra s
    IsAlgebraic E (functionFieldMap f z) := by
  letI := MMP.Mori.functionFieldAlgebra s
  have hηY : f (genericPoint X) = genericPoint Y := map_genericPoint_of_isDominant f
  have hW : IsAffineOpen (τ ⁻¹ᵁ D) := IsAffineHom.isAffine_preimage D hD
  have hηW : genericPoint Y ∈ τ ⁻¹ᵁ D := by
    change τ (genericPoint Y) ∈ D
    rw [← hηY]; exact hη
  haveI : Nonempty (τ ⁻¹ᵁ D) := ⟨⟨genericPoint Y, hηW⟩⟩
  haveI : Nonempty (f ⁻¹ᵁ (τ ⁻¹ᵁ D)) := ⟨⟨genericPoint X, hη⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen Y _ hW
  have key : ∀ b : Γ(Y, τ ⁻¹ᵁ D),
      IsAlgebraic E (functionFieldMap f (algebraMap Γ(Y, τ ⁻¹ᵁ D) Y.functionField b)) := by
    intro b
    obtain ⟨p, hp, hp0⟩ := (IsIntegralHom.isIntegral_app τ D hD) b
    let θ0 : Γ(A, D) →+* X.functionField :=
      ((f ≫ τ).stalkMap (genericPoint X)).hom.comp
        (A.presheaf.germ D ((f ≫ τ) (genericPoint X)) hη).hom
    let θE : Γ(A, D) →+* E := θ0.codRestrict E hE
    let ι₀ : Γ(Y, τ ⁻¹ᵁ D) →+* X.functionField :=
      (functionFieldMap f).comp (Y.germToFunctionField (τ ⁻¹ᵁ D)).hom
    have hc : (algebraMap E X.functionField).comp θE = ι₀.comp (τ.app D).hom := by
      refine RingHom.ext fun g => ?_
      exact germ_stalkMap_comp_eq f τ D hη g
    refine IsIntegral.isAlgebraic ⟨p.map θE, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map, hc]
    have := Polynomial.hom_eval₂ p (τ.app D).hom ι₀ b
    rw [hp0, map_zero] at this
    have e : functionFieldMap f (algebraMap Γ(Y, τ ⁻¹ᵁ D) Y.functionField b) = ι₀ b := by
      rfl
    rw [e]
    exact this.symm
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective Γ(Y, τ ⁻¹ᵁ D) z
  rw [map_div₀, div_eq_mul_inv]
  exact (key b).mul (key t).inv

end Image

section ProjSpace

variable (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V]

theorem degreeOne_cover (x : ProjectiveSpectrum.top (grading k V)) :
    ∃ g ∈ grading k V 1, x ∈ ProjectiveSpectrum.basicOpen (grading k V) g := by
  obtain ⟨v, hv⟩ := AlgebraicGeometry.ProjectiveSpaceOfModule.exists_ι_notMem k V x
  exact ⟨_, (Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.degreeOneElement k V v).2,
    hv⟩

theorem isInvertible_twist_one :
    Stacks.Ample.IsInvertibleModule (projectiveSpaceOfModule k V)
      (Stacks.ProjTwistSection.twistingModule (grading k V) 1) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertible_twistingSheaf _
    (Stacks.ProjDegreeOneCover.degreeOneCover_of_forall_exists _ (degreeOne_cover k V)) 1

theorem isAmple_twist_one [FiniteDimensional k V] [Nontrivial V] :
    haveI := isInvertible_twist_one k V
    Stacks.Ample.IsAmple (projectiveSpaceOfModule k V)
      (Stacks.ProjTwistSection.twistingModule (grading k V) 1) := by
  haveI := isInvertible_twist_one k V
  haveI := AlgebraicGeometry.ProjectiveSpaceOfModule.isProper_projectiveSpaceOfModuleToSpec k V
  haveI : CompactSpace (projectiveSpaceOfModule k V) :=
    QuasiCompact.compactSpace_of_compactSpace (projectiveSpaceOfModuleToSpec k V)
  exact (Stacks.AmpleBridge.isAmple_iff_isAmple _ _).mpr
    (Stacks.ProjDegreeOneCover.isAmple_twistingModule_one _ inferInstance (degreeOne_cover k V))

theorem isProjectiveMorphism_projectiveSpaceOfModuleToSpec [FiniteDimensional k V]
    [Nontrivial V] : IsProjectiveMorphism (projectiveSpaceOfModuleToSpec k V) := by
  haveI := AlgebraicGeometry.ProjectiveSpaceOfModule.isProper_projectiveSpaceOfModuleToSpec k V
  haveI := isInvertible_twist_one k V
  refine isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.2 ⟨?_, inferInstance⟩
  refine isHQuasiProjective_of_isQuasiProjective _ (Stacks.Ample.unitModule (Spec (.of k)))
    (Stacks.Ample.isAmple_unitModule_of_isAffine _) ?_
  refine ⟨⟨inferInstance, inferInstance⟩, _, isInvertible_twist_one k V, ?_⟩
  exact (Stacks.AmpleBridge.isRelativelyAmple_iff_isRelativelyAmple _ _).mp
    ((Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple _ _).mpr
      (isAmple_twist_one k V))

end ProjSpace

section Sections





end Sections


theorem algebraMap_mem_range_functionFieldMap {k : Type u} [Field k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (sY : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsDominant f]
    (s : X ⟶ Spec (.of k)) (h : f ≫ sY = s) (c : k) :
    letI := MMP.Mori.functionFieldAlgebra s
    algebraMap k X.functionField c ∈ (functionFieldMap f).range := by
  subst h
  letI := MMP.Mori.functionFieldAlgebra sY
  letI := MMP.Mori.functionFieldAlgebra (f ≫ sY)
  letI := MMP.Mori.functionFieldMapAlgebra f
  haveI := MMP.Mori.isScalarTower_functionFieldMap sY f
  exact ⟨algebraMap k Y.functionField c, (IsScalarTower.algebraMap_apply k Y.functionField
    X.functionField c).symm⟩


section Degree

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]



end Degree

section FieldTheory


/-- Algebraicity over an intermediate field is transported by an `k`-algebra isomorphism. -/
theorem isAlgebraic_map_equiv {k K K' : Type*} [Field k] [Field K] [Field K']
    [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K') (E : IntermediateField k K) (x : K)
    (hx : IsAlgebraic E x) : IsAlgebraic (E.map e.toAlgHom) (e x) := by
  obtain ⟨p, hp0, hp⟩ := hx
  let φ : E ≃ₐ[k] E.map e.toAlgHom := IntermediateField.intermediateFieldMap e E
  refine ⟨p.map φ.toRingEquiv.toRingHom, (Polynomial.map_ne_zero_iff φ.injective).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hc : (algebraMap (E.map e.toAlgHom) K').comp φ.toRingEquiv.toRingHom =
      (e : K →+* K').comp (algebraMap E K) := by
    refine RingHom.ext fun a => ?_
    rfl
  rw [hc]
  have := Polynomial.hom_eval₂ p (algebraMap E K) (e : K →+* K') x
  rw [Polynomial.aeval_def] at hp
  rw [hp, map_zero] at this
  exact this.symm

/-- If `x` is algebraic over a subfield `F` of `L` contained in the image of the field map
`ι : K → L`, then `x` is algebraic over `K` for the algebra structure given by `ι`. -/
theorem isAlgebraic_of_isAlgebraic_subfield {k K L : Type*} [Field k] [Field K]
    [Field L] [Algebra k L] (ι : K →+* L) (F : IntermediateField k L)
    (hF : ∀ y ∈ F, y ∈ ι.range) (x : L) (hx : IsAlgebraic F x) :
    letI := ι.toAlgebra
    IsAlgebraic K x := by
  letI := ι.toAlgebra
  obtain ⟨p, hp0, hp⟩ := hx
  have hlift : p.map (algebraMap F L) ∈ Polynomial.lifts ι := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact hF _ (p.coeff n).2
  obtain ⟨q, hq⟩ := hlift
  have hq' : q.map ι = p.map (algebraMap F L) := hq
  refine ⟨q, ?_, ?_⟩
  · intro hq0
    apply hp0
    have : p.map (algebraMap F L) = 0 := by rw [← hq', hq0, Polynomial.map_zero]
    exact (Polynomial.map_eq_zero_iff (algebraMap F L).injective).1 this
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    change Polynomial.eval x (q.map ι) = 0
    rw [hq']
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hp
    exact hp


/-- The extension of function fields along `f ≫ sY = s` is `k`-linear. -/
theorem exists_algHom_functionFieldMap {k : Type u} [Field k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (sY : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsDominant f]
    (s : X ⟶ Spec (.of k)) (h : f ≫ sY = s) :
    letI := MMP.Mori.functionFieldAlgebra sY
    letI := MMP.Mori.functionFieldAlgebra s
    ∃ ιA : Y.functionField →ₐ[k] X.functionField, ∀ y, ιA y = functionFieldMap f y := by
  subst h
  letI := MMP.Mori.functionFieldAlgebra sY
  letI := MMP.Mori.functionFieldAlgebra (f ≫ sY)
  letI := MMP.Mori.functionFieldMapAlgebra f
  haveI := MMP.Mori.isScalarTower_functionFieldMap sY f
  exact ⟨IsScalarTower.toAlgHom k Y.functionField X.functionField, fun y => rfl⟩

end FieldTheory

section Transport

variable {X X' : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']



end Transport

end Helpers_lem_iit_iitaka_fibration_exists
