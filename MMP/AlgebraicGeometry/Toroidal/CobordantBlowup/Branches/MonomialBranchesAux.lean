module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.IdealSheafComap
public import MMP.AlgebraicGeometry.Morphisms.Smooth.IrreducibleComponents

/-!
Helpers of card `lem_tzn1_cb_branches_monomial`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_cb_branches_monomial` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_cb_branches_monomial

universe u v₁ v₂

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TensorProduct




section BranchesMonomialAux


theorem finite_setOf_addSaturated_aux (Q : Type*) [AddCommMonoid Q] [AddMonoid.FG Q] :
    {F : AddSubmonoid Q | F.AddSaturated}.Finite := by
  classical
  obtain ⟨S, hS, hfin⟩ := AddMonoid.fg_iff.1 ‹AddMonoid.FG Q›
  refine Set.Finite.of_injOn (f := fun F : AddSubmonoid Q => {s : Q | s ∈ S ∧ s ∈ F})
    (t := (Set.powerset S)) (fun F _ => fun s hs => hs.1) ?_ (Set.Finite.powerset hfin)
  intro F hF F' hF' h
  have key : ∀ (G : AddSubmonoid Q), G.AddSaturated →
      ∀ q : Q, q ∈ G → q ∈ AddSubmonoid.closure {s : Q | s ∈ S ∧ s ∈ G} := by
    intro G hG q
    have hq : q ∈ AddSubmonoid.closure S := by rw [hS]; trivial
    induction hq using AddSubmonoid.closure_induction with
    | mem s hs => exact fun h => AddSubmonoid.subset_closure ⟨hs, h⟩
    | zero => exact fun _ => AddSubmonoid.zero_mem _
    | add a b _ _ ha hb =>
      exact fun h => AddSubmonoid.add_mem _ (ha (hG h).1) (hb (hG h).2)
  have hcl : ∀ (G : AddSubmonoid Q), G.AddSaturated →
      AddSubmonoid.closure {s : Q | s ∈ S ∧ s ∈ G} = G := by
    intro G hG
    refine le_antisymm (AddSubmonoid.closure_le.2 fun s hs => hs.2) fun q hq => key G hG q hq
  rw [← hcl F hF, ← hcl F' hF']
  simp only at h
  rw [h]

theorem map_finset_prod_ideal_aux {R T : Type*} [CommRing R] [CommRing T] (h : R →+* T)
    {ι : Type*} (s : Finset ι) (I : ι → Ideal R) :
    Ideal.map h (∏ i ∈ s, I i) = ∏ i ∈ s, Ideal.map h (I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top, Ideal.map_top]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Ideal.map_mul, ih]

/-- Ring-theoretic core: a minimal prime of the extension of an ideal `Ib` which sits between the
product of the face ideals and each face ideal is itself a face ideal. -/
theorem exists_face_of_mem_minimalPrimes_aux {k Q : Type*} [Field k] [AddCommMonoid Q]
    [AddMonoid.FG Q] {T : Type*} [CommRing T] (h : AddMonoidAlgebra k Q →+* T)
    (Ib : Ideal (AddMonoidAlgebra k Q))
    (hI1 : ∀ F : AddSubmonoid Q, F.AddSaturated → F ≠ ⊤ →
      Ib ≤ Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ))
    (hI2 : ∀ r, (∀ F : AddSubmonoid Q, F.AddSaturated → F ≠ ⊤ →
      r ∈ Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)) → r ∈ Ib)
    (hprime : ∀ F : AddSubmonoid Q, F.AddSaturated → F ≠ ⊤ →
      Ideal.map h (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)) ≠ ⊤ →
      (Ideal.map h (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ))).IsPrime)
    (𝔭 : Ideal T) (h𝔭 : 𝔭 ∈ (Ideal.map h Ib).minimalPrimes) :
    ∃ F : AddSubmonoid Q, F.AddSaturated ∧ F ≠ ⊤ ∧
      𝔭 = Ideal.map h (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)) := by
  classical
  set P : AddSubmonoid Q → Ideal (AddMonoidAlgebra k Q) :=
    fun F => Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) with hP
  have hfin : {F : AddSubmonoid Q | F.AddSaturated ∧ F ≠ ⊤}.Finite :=
    (finite_setOf_addSaturated_aux Q).subset fun F hF => hF.1
  set s := hfin.toFinset with hs
  have hmem : ∀ F, F ∈ s ↔ F.AddSaturated ∧ F ≠ ⊤ := fun F => by simp [hs]
  have hprod : (∏ F ∈ s, P F) ≤ Ib := by
    intro r hr
    refine hI2 r fun F hF hne => ?_
    have h1 : (∏ F ∈ s, P F) ≤ P F :=
      (Ideal.prod_le_inf (s := s) (f := P)).trans (Finset.inf_le ((hmem F).2 ⟨hF, hne⟩))
    exact h1 hr
  obtain ⟨⟨h𝔭p, h𝔭le⟩, h𝔭min⟩ := h𝔭
  have hle : (∏ F ∈ s, Ideal.map h (P F)) ≤ 𝔭 := by
    rw [← map_finset_prod_ideal_aux]
    exact (Ideal.map_mono hprod).trans h𝔭le
  obtain ⟨F, hFs, hFle⟩ := (Ideal.IsPrime.prod_le h𝔭p).1 hle
  obtain ⟨hFsat, hFne⟩ := (hmem F).1 hFs
  have hne : Ideal.map h (P F) ≠ ⊤ := fun htop => h𝔭p.ne_top (top_le_iff.1 (htop ▸ hFle))
  haveI := hprime F hFsat hFne hne
  refine ⟨F, hFsat, hFne, le_antisymm ?_ hFle⟩
  exact h𝔭min ⟨inferInstance, (Ideal.map_mono (hI1 F hFsat hFne))⟩ hFle

theorem fromSpec_mem_basicOpen_iff_aux {R : Type u} [CommRing R]
    (x : Spec Γ(Spec (CommRingCat.of R), ⊤)) (s : Γ(Spec (CommRingCat.of R), ⊤)) :
    (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec x ∈
      (Spec (CommRingCat.of R)).basicOpen s ↔ s ∉ x.asIdeal := by
  have h := (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec_preimage_basicOpen s
  have h2 : (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec x ∈
      (Spec (CommRingCat.of R)).basicOpen s ↔
      x ∈ (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec ⁻¹ᵁ
        (Spec (CommRingCat.of R)).basicOpen s := Iff.rfl
  rw [h2, h]
  exact PrimeSpectrum.mem_basicOpen _ _

theorem eval_ne_zero_iff_notMem_aux {R : Type u} [CommRing R]
    (x : Spec Γ(Spec (CommRingCat.of R), ⊤)) (s : Γ(Spec (CommRingCat.of R), ⊤)) :
    (Spec (CommRingCat.of R)).evaluation ⊤
      ((isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec x) trivial s ≠ 0 ↔
      s ∉ x.asIdeal :=
  (Scheme.evaluation_ne_zero_iff_mem_basicOpen _ _ _ s).trans (fromSpec_mem_basicOpen_iff_aux x s)


theorem isUnit_mapDomain_of'_aux {k Q : Type u} [Field k] [AddCommMonoid Q] (q : Q) :
    IsUnit ((AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))) (AddMonoidAlgebra.of' k Q q)) := by
  refine IsUnit.of_mul_eq_one
    (AddMonoidAlgebra.single (-(Algebra.GrothendieckAddGroup.of (M := Q) q)) 1) ?_
  simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one,
    AddMonoidAlgebra.one_def]
  congr 1
  exact add_neg_cancel _

theorem isUnit_appTop_torus_aux {k Q : Type u} [Field k] [AddCommMonoid Q] (q : Q) :
    IsUnit ((Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))) := by
  have hn := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))
  have h3 := congrArg (fun φ => φ.hom (AddMonoidAlgebra.of' k Q q)) hn
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3
  rw [← h3]
  exact (isUnit_mapDomain_of'_aux (k := k) q).map _


theorem smooth_quotient_map_aux {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Smooth R S] (P : Ideal R) :
    Algebra.Smooth (R ⧸ P) (S ⧸ P.map (algebraMap R S)) := by
  haveI : Algebra.Smooth (R ⧸ P) (TensorProduct R (R ⧸ P) S) :=
    Algebra.Smooth.baseChange R S (R ⧸ P)
  let e0 : (R ⧸ P) ⊗[R] S ≃ₐ[R ⧸ P] S ⧸ P.map (algebraMap R S) := by
    refine AlgEquiv.ofRingEquiv (f := ((Algebra.TensorProduct.comm R (R ⧸ P) S).toRingEquiv.trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S P).symm.toRingEquiv)) ?_
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h3 : (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S P).symm
        ((1 : S) ⊗ₜ[R] Ideal.Quotient.mk P x) =
        Ideal.Quotient.mk (P.map (algebraMap R S)) (algebraMap R S x) := by
      rw [AlgEquiv.symm_apply_eq, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
      exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := S) (B := R ⧸ P) x).symm
    simpa [Algebra.TensorProduct.algebraMap_apply] using h3
  exact Algebra.Smooth.of_equiv e0

theorem isNormalRing_of_isNormal_spec_aux {S : Type u} [CommRing S]
    (h : IsNormal (Spec (CommRingCat.of S))) : IsNormalRing S := by
  intro p hp
  have e := (Spec.stalkIso (CommRingCat.of S) ⟨p, hp⟩).commRingCatIsoToRingEquiv
  haveI := h.stalk_isDomain ⟨p, hp⟩
  haveI := h.stalk_normal ⟨p, hp⟩
  exact ⟨e.symm.injective.isDomain e.symm.toRingHom, IsIntegrallyClosed.of_equiv e⟩

/-- The fibre of a smooth algebra over a normal domain, localized at a prime containing it, is a
normal domain. -/
theorem isDomain_isIntegrallyClosed_quotient_localization_aux {R S A : Type u}
    [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra S A] [Algebra R A]
    [IsScalarTower R S A] [Algebra.Smooth R S] (𝔮 : Ideal S) [𝔮.IsPrime]
    [IsLocalization.AtPrime A 𝔮] (P : Ideal R)
    [IsDomain (R ⧸ P)] [IsIntegrallyClosed (R ⧸ P)] (hP : P.map (algebraMap R S) ≤ 𝔮) :
    IsDomain (A ⧸ P.map (algebraMap R A)) ∧ IsIntegrallyClosed (A ⧸ P.map (algebraMap R A)) := by
  haveI := smooth_quotient_map_aux (S := S) P
  have hS : Smooth (Spec.map (CommRingCat.ofHom
      (algebraMap (R ⧸ P) (S ⧸ P.map (algebraMap R S))))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr inferInstance
  haveI : IsNormal (Spec (CommRingCat.of (R ⧸ P))) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  haveI : IsNormal (Spec (CommRingCat.of (S ⧸ P.map (algebraMap R S)))) :=
    isNormal_of_smooth
      (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ P) (S ⧸ P.map (algebraMap R S)))))
  have hnr := isNormalRing_of_isNormal_spec_aux
    (inferInstance : IsNormal (Spec (CommRingCat.of (S ⧸ P.map (algebraMap R S)))))
  set I := P.map (algebraMap R S) with hI
  have hmap : Ideal.map (algebraMap S A) I = P.map (algebraMap R A) := by
    rw [hI, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  rw [← hmap]
  let 𝔮' : Ideal (S ⧸ I) := 𝔮.map (Ideal.Quotient.mk I)
  haveI : 𝔮'.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hP)
  obtain ⟨h1, h2⟩ := hnr 𝔮'
  have hsub : Algebra.algebraMapSubmonoid (S ⧸ I) 𝔮.primeCompl = 𝔮'.primeCompl := by
    ext y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    have key : Ideal.Quotient.mk I s ∈ 𝔮' ↔ s ∈ 𝔮 := by
      have : Ideal.comap (Ideal.Quotient.mk I) 𝔮' = 𝔮 := by
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
        exact sup_eq_left.mpr hP
      rw [← this]; rfl
    constructor
    · rintro ⟨t, ht, hts⟩
      change Ideal.Quotient.mk I s ∉ 𝔮'
      rw [key]
      intro hs
      apply ht
      have h1 : t - s ∈ I := by
        rw [← Ideal.Quotient.eq]; exact hts
      have := 𝔮.add_mem (hP h1) hs
      simpa using this
    · intro h
      exact ⟨s, fun h' => h (key.mpr h'), rfl⟩
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid (S ⧸ I) 𝔮.primeCompl)
      (A ⧸ I.map (algebraMap S A)) := inferInstance
  rw [hsub] at hloc
  let e := (IsLocalization.algEquiv 𝔮'.primeCompl (Localization.AtPrime 𝔮')
    (A ⧸ I.map (algebraMap S A))).toRingEquiv
  exact ⟨e.symm.injective.isDomain e.symm.toRingHom, IsIntegrallyClosed.of_equiv e⟩

/-! ### The source of a toroidal chart is locally of finite type over `k` -/

/-- The base chart morphism `V ⟶ 𝔸^r`. -/
noncomputable def baseChartMap_aux {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

/-- The structure morphism `𝔸^r ⟶ Spec k`. -/
noncomputable abbrev affineSpaceToBase_aux {k : Type u} [Field k] (r : ℕ) :
    Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))

theorem baseChartMap_comp_aux {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    baseChartMap_aux sB V u ≫ affineSpaceToBase_aux r = V.ι ≫ sB := by
  have h1 : (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) ≫
      CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop := by
    ext x
    simp [MvPolynomial.algebraMap_eq]
  dsimp only [baseChartMap_aux, affineSpaceToBase_aux]
  rw [Category.assoc]
  erw [← Spec.map_comp]
  erw [h1]
  rw [Spec.map_comp]
  exact (by
    intro X R s
    rw [← Scheme.toSpecΓ_naturality_assoc]
    simp : ∀ (X : Scheme.{u}) (R : CommRingCat.{u}) (s : X ⟶ Spec R),
      X.toSpecΓ ≫ Spec.map (s.appTop) ≫ Spec.map (Scheme.ΓSpecIso R).inv = s) _ _ _

theorem locallyOfFiniteType_affineSpaceToBase_aux {k : Type u} [Field k] (r : ℕ) :
    LocallyOfFiniteType (affineSpaceToBase_aux.{u} (k := k) r) := by
  rw [affineSpaceToBase_aux, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance



/-- The stalk of `f⁻¹I · 𝒪_Y` at `y` is generated by the image of the stalk of `I` at `f y`. -/
theorem stalk_comap_aux {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) (y : Y) :
    IdealSheafData.stalk (I.comap f) y =
      (IdealSheafData.stalk I (f y)).map (f.stalkMap y).hom := by
  obtain ⟨U, hU, hyU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := f y) (U := ⊤) (by simp)
  obtain ⟨V, hV, hyV, hVU⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Y) (x := y) (U := f ⁻¹ᵁ U) hyU
  rw [IdealSheafData.stalk_eq_map_germ _ y ⟨V, hV⟩ hyV,
    IdealSheafData.stalk_eq_map_germ _ (f y) ⟨U, hU⟩ hyU,
    Stacks.IdealSheaf.ideal_comap_appLE I f ⟨U, hU⟩ ⟨V, hV⟩ hVU, Ideal.map_map, Ideal.map_map]
  congr 1
  ext t
  simp only [RingHom.comp_apply, Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE,
    CommRingCat.comp_apply]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

/-- The stalk of `ρ⁻¹I` at `y`, for a morphism `ρ` to an affine scheme, is generated by the
image of the ideal of `I` over `⊤` under the stalk map composed with global sections. -/
theorem stalk_comap_top_aux {Y : Scheme.{u}} {X : Scheme.{u}} [IsAffine X]
    (I : X.IdealSheafData) (ρ : Y ⟶ X) (y : Y) :
    IdealSheafData.stalk (I.comap ρ) y =
      (I.ideal ⟨⊤, isAffineOpen_top X⟩).map
        ((Y.presheaf.germ ⊤ y trivial).hom.comp (Scheme.Hom.appTop ρ).hom) := by
  rw [stalk_comap_aux, IdealSheafData.stalk_eq_map_germ _ (ρ y) ⟨⊤, isAffineOpen_top X⟩ trivial,
    Ideal.map_map]
  congr 1
  ext t
  exact Scheme.Hom.germ_stalkMap_apply ρ ⊤ y trivial t



/-- A ring isomorphism carries minimal primes of an ideal to minimal primes of its image. -/
theorem map_mem_minimalPrimes_of_bijective_aux {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (hg : Function.Bijective g) (E : Ideal A) {p : Ideal A}
    (hp : p ∈ E.minimalPrimes) : Ideal.map g p ∈ (Ideal.map g E).minimalPrimes := by
  obtain ⟨⟨hpp, hpE⟩, hpmin⟩ := hp
  let e : A ≃+* B := RingEquiv.ofBijective g hg
  haveI : (Ideal.map g p).IsPrime := Ideal.map_isPrime_of_equiv e
  refine ⟨⟨inferInstance, Ideal.map_mono hpE⟩, fun q hq hqle => ?_⟩
  obtain ⟨hqp, hqE⟩ := hq
  have h1 : E ≤ Ideal.comap g q := Ideal.map_le_iff_le_comap.1 hqE
  have h2 : Ideal.comap g q ≤ p := by
    have := Ideal.comap_mono (f := g) hqle
    rwa [Ideal.comap_map_of_bijective g hg] at this
  exact Ideal.map_le_iff_le_comap.2 (hpmin ⟨Ideal.comap_isPrime g q, h1⟩ h2)

end BranchesMonomialAux

end Helpers_lem_tzn1_cb_branches_monomial
