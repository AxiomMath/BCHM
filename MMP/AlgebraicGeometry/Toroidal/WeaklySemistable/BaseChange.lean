module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Defs
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Prechart
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Pullbacks.FiberPoints
public import MMP.AlgebraicGeometry.Normalization.NormalConnectedComponents
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChartExists
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChartPullbackMonomial
public import MMP.AlgebraicGeometry.Toric.UnitTwist
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrechartCriterion
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutConeWeaklySemistable
public import MMP.AlgebraicGeometry.Toric.WeaklySemistable.ToricBaseChange

/-!
# Base change of weakly semistable morphisms

Let `(B, D_B)` and `(B', D_{B'})` be snc pairs, `f : X → B` a weakly semistable morphism over
`(B, D_B)` from a normal variety `X`, and `g : B' → B` a morphism with
`g⁻¹(Supp D_B) ⊆ Supp D_{B'}`. Then every connected component `Z` of `X ×_B B'` is a normal
variety, and the composite `Z → X ×_B B' → B'` is weakly semistable over `(B', D_{B'})`.

## Main results

* `IsWeaklySemistable.connectedComponent_pullback`: every connected component of `X ×_B B'`
  is a normal variety, weakly semistable over `(B', D_{B'})`.

## Implementation notes

* The base field is an algebraically closed field `k` of characteristic zero, in place of `ℂ`.
  Characteristic zero is needed for the Kummer covers of the torus twist; algebraic closedness
  makes the residue fields of closed points equal to `k`, so that a closed point of `X ×_B B'` is
  determined by its images in `X` and `B'`.
* The morphism `g` is a morphism of `k`-varieties: `g ≫ sB = sB'`.
* A connected component of `X ×_B B'` is an open subscheme `Z` whose underlying set is
  `connectedComponent z` for some point `z`; connected components of the locally noetherian
  scheme `X ×_B B'` are open.
* The lattices of toroidal charts lie in `Type`, while the torus twist needs the character lattice
  in the universe of the base field; it is applied to `ULift (Module.Dual ℤ N)` and the result is
  transported along the canonical isomorphism of the two affine toric varieties.
* The identification `X_{ℝ^k_{≥0}} ≅ 𝔸^k` of toroidal charts is shown to be an isomorphism, so that
  the toric base change square is available over `𝔸^k`.
* A weakly semistable morphism in the sense of [Abramovich–Karu] is a morphism from a normal
  variety, while `IsWeaklySemistable` does not include this. The normality of `X` is therefore
  a hypothesis, and the normality of the components `Z` is part of the conclusion.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u w

namespace MMP

open MMP.Mori

section Generic

/-- A point over a closed point under an étale morphism of schemes locally of finite type over an
algebraically closed field is closed. -/
private lemma isClosed_of_etale_of_isClosed_image {k : Type u} [Field k] [IsAlgClosed k]
    {Y S : Scheme.{u}} (sS : S ⟶ Spec (.of k))
    [LocallyOfFiniteType sS] (h : Y ⟶ S) [Etale h] [LocallyOfFiniteType (h ≫ sS)]
    (y : Y) (hy : IsClosed ({h y} : Set S)) : IsClosed ({y} : Set Y) := by
  obtain ⟨c1, -, -⟩ := closedPoints_of_locallyOfFiniteType_field k
  have hS := (c1 sS (h y)).1 hy
  refine (c1 (h ≫ sS) y).2 ?_
  rw [Scheme.residueFieldMap_comp]
  show Function.Bijective (⇑(h.residueFieldMap y).hom ∘ ⇑(sS.residueFieldMap (h y)).hom)
  refine Function.Bijective.comp ?_ hS
  let e : (Spec (.of k)).residueField (sS (h y)) ≃+* S.residueField (h y) :=
    RingEquiv.ofBijective _ hS
  have e2 : (Spec (.of k)).residueField (sS (h y)) ≃+* k :=
    (Scheme.Spec.residueFieldIsoOfField (sS (h y))).commRingCatIsoToRingEquiv
  haveI : IsAlgClosed (S.residueField (h y)) := IsAlgClosed.of_ringEquiv k _ (e2.symm.trans e)
  letI : Algebra (S.residueField (h y)) (Y.residueField y) :=
    (h.residueFieldMap y).hom.toAlgebra
  haveI : Algebra.IsSeparable (S.residueField (h.base y)) (Y.residueField y) := inferInstance
  haveI : Algebra.IsAlgebraic (S.residueField (h y)) (Y.residueField y) := inferInstance
  exact ⟨(h.residueFieldMap y).hom.injective, IsSepClosed.algebraMap_surjective _ _⟩

/-- The base change of `c : W ⟶ P` along `V₁ ⟶ V` over `s : P ⟶ V`. -/
private lemma isPullback_pullbackMap {W P V V₁ : Scheme.{u}} (c : W ⟶ P) (s : P ⟶ V)
    (e₁ : V₁ ⟶ V) :
    IsPullback (pullback.map (c ≫ s) e₁ s e₁ c (𝟙 _) (𝟙 _) (by simp) (by simp))
      (pullback.fst (c ≫ s) e₁) (pullback.fst s e₁) c := by
  refine IsPullback.of_right (h₁₂ := pullback.snd s e₁) (v₁₂ := pullback.fst s e₁)
    (v₁₃ := e₁) (h₂₂ := s) ?_ (by simp) (IsPullback.of_hasPullback s e₁).flip
  have := (IsPullback.of_hasPullback (c ≫ s) e₁).flip
  simpa using this

private lemma etale_pullbackMap {W P V V₁ : Scheme.{u}} (c : W ⟶ P) [Etale c] (s : P ⟶ V)
    (e₁ : V₁ ⟶ V) :
    Etale (pullback.map (c ≫ s) e₁ s e₁ c (𝟙 _) (𝟙 _) (by simp) (by simp)) :=
  MorphismProperty.of_isPullback (P := @Etale) (isPullback_pullbackMap c s e₁).flip ‹_›

/-- Transport of an étale morphism over `V` along a base change `V₁ ⟶ V`, through an isomorphism
of the base change with another scheme over `V₁`. -/
private lemma exists_etale_pullback_transport {W P V V₁ Q : Scheme.{u}} (c : W ⟶ P) [Etale c]
    (s : P ⟶ V) (a : W ⟶ V) (hca : c ≫ s = a) (e₁ : V₁ ⟶ V) (Qs : Q ⟶ V₁) (ρ : Q ⟶ P)
    (θ : Q ≅ pullback s e₁)
    (hθs : θ.hom ≫ pullback.snd s e₁ = Qs) (hθf : θ.hom ≫ pullback.fst s e₁ = ρ) :
    ∃ c₂ : pullback a e₁ ⟶ Q, Etale c₂ ∧ c₂ ≫ Qs = pullback.snd a e₁ ∧
      c₂ ≫ ρ = pullback.fst a e₁ ≫ c := by
  subst hca
  haveI := etale_pullbackMap c s e₁
  refine ⟨pullback.map (c ≫ s) e₁ s e₁ c (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ θ.inv, ?_, ?_, ?_⟩
  · infer_instance
  · rw [Category.assoc, ← hθs, Iso.inv_hom_id_assoc]; simp
  · rw [Category.assoc, ← hθf, Iso.inv_hom_id_assoc]; simp

/-- Pasting of fibre products: `(X ×_B B') ×_{B'} V₁ ≅ (X ×_B V) ×_V V₁` over `V₁` when the maps
`V₁ ⟶ B'` and `V₁ ⟶ V` agree over `B`. -/
private lemma exists_iso_pullback_pasting {X B B' V V₁ : Scheme.{u}} (f : X ⟶ B) (g : B' ⟶ B)
    (q : V ⟶ B) (q₁ : V₁ ⟶ B') (e₁ : V₁ ⟶ V) (hq : q₁ ≫ g = e₁ ≫ q) :
    ∃ (θ : pullback (pullback.snd f g) q₁ ≅ pullback (pullback.snd f q) e₁),
      θ.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      θ.hom ≫ pullback.fst _ _ =
        pullback.lift (pullback.fst _ _ ≫ pullback.fst f g) (pullback.snd _ _ ≫ e₁)
          (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
            Category.assoc, hq, Category.assoc]) := by
  have h1 : IsPullback (pullback.fst (pullback.snd f g) q₁ ≫ pullback.fst f g)
      (pullback.snd (pullback.snd f g) q₁) f (q₁ ≫ g) :=
    IsPullback.paste_horiz (IsPullback.of_hasPullback (pullback.snd f g) q₁)
      (IsPullback.of_hasPullback f g)
  have h2 : IsPullback (pullback.fst (pullback.snd f q) e₁ ≫ pullback.fst f q)
      (pullback.snd (pullback.snd f q) e₁) f (e₁ ≫ q) :=
    IsPullback.paste_horiz (IsPullback.of_hasPullback (pullback.snd f q) e₁)
      (IsPullback.of_hasPullback f q)
  rw [hq] at h1
  refine ⟨h1.isoIsPullback _ _ h2, h1.isoIsPullback_hom_snd _ _ h2, ?_⟩
  refine pullback.hom_ext ?_ ?_
  · simp [h1.isoIsPullback_hom_fst _ _ h2]
  · rw [pullback.lift_snd, Category.assoc, pullback.condition,
      ← Category.assoc, h1.isoIsPullback_hom_snd _ _ h2]

end Generic

section Orthant

/-- The orthant `ℝ^κ_{≥0}`. -/
private abbrev orthantSet (κ : Type) [Fintype κ] : Set (ℝ ⊗[ℤ] (κ → ℤ)) :=
  {u | ∀ l : κ, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj l)}

private theorem mem_toricMonoid_iff' {N : Type} [AddCommGroup N] {M : Type*} [AddCommGroup M]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : Set (ℝ ⊗[ℤ] N)) (m : M) :
    m ∈ toricMonoid ℝ p σ ↔ ∀ u ∈ σ, 0 ≤ pairingBaseChange ℝ p.flip u (1 ⊗ₜ m) := Iff.rfl

private theorem mem_orthantMonoid_iff' {κ : Type} [Fintype κ] [DecidableEq κ]
    (m : Module.Dual ℤ (κ → ℤ)) :
    m ∈ toricMonoid ℝ (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ))
      (orthantSet κ) ↔ ∀ l, 0 ≤ m (Pi.single l 1) := by
  rw [mem_toricMonoid_iff']
  constructor
  · intro H l
    have := H (1 ⊗ₜ Pi.single l 1) (by
      intro l'
      by_cases h : l' = l <;> simp [Pi.single_apply, h])
    simpa using this
  · intro H u hu
    have hm : m = ∑ l, (m (Pi.single l 1)) • (LinearMap.proj l : Module.Dual ℤ (κ → ℤ)) := by
      apply (Pi.basisFun ℤ κ).ext
      intro i
      simp [Pi.single_apply]
    rw [hm, tmul_sum, map_sum]
    refine Finset.sum_nonneg fun l _ => ?_
    rw [TensorProduct.tmul_smul, map_zsmul]
    exact zsmul_nonneg (hu l) (H l)

private theorem of'_mem_supportedSubalgebra' {k : Type*} [CommSemiring k] {M : Type*}
    [AddCommMonoid M] (P : AddSubmonoid M) {q : M} (hq : q ∈ P) :
    AddMonoidAlgebra.of' k M q ∈ supportedSubalgebra k P := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.of'_apply,
    AddMonoidAlgebra.coeff_single]
  exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hq)

private theorem single_mem_supportedSubalgebra' {k : Type*} [CommSemiring k] {M : Type*}
    [AddCommMonoid M] (P : AddSubmonoid M) {q : M} (hq : q ∈ P) :
    (AddMonoidAlgebra.single q 1 : AddMonoidAlgebra k M) ∈ supportedSubalgebra k P :=
  of'_mem_supportedSubalgebra' P hq

/-- The monomial map `c ↦ ∑ c_l e_l^*`. -/
private noncomputable def orthantGen' (κ : Type) [Fintype κ] :
    (κ →₀ ℕ) →+ Module.Dual ℤ (κ → ℤ) :=
  AddMonoidHom.mk' (fun c => ∑ l, ((c l : ℕ) : ℤ) • (LinearMap.proj l : Module.Dual ℤ (κ → ℤ)))
    (fun c c' => by simp [add_smul, Finset.sum_add_distrib])

private theorem orthantGen_apply' (κ : Type) [Fintype κ] [DecidableEq κ] (c : κ →₀ ℕ) (l : κ) :
    orthantGen' κ c (Pi.single l 1) = (c l : ℤ) := by
  simp [orthantGen', Pi.single_apply]

private theorem orthantGen_injective' (κ : Type) [Fintype κ] [DecidableEq κ] :
    Function.Injective (orthantGen' κ) := by
  intro c c' h
  ext l
  have := congrArg (fun m : Module.Dual ℤ (κ → ℤ) => m (Pi.single l 1)) h
  simp only [orthantGen_apply'] at this
  exact_mod_cast this

private theorem orthantGen_surj' (κ : Type) [Fintype κ] [DecidableEq κ]
    (m : Module.Dual ℤ (κ → ℤ))
    (hm : m ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)) (orthantSet κ)) :
    ∃ c, orthantGen' κ c = m := by
  rw [mem_orthantMonoid_iff'] at hm
  refine ⟨Finsupp.equivFunOnFinite.symm fun l => (m (Pi.single l 1)).toNat, ?_⟩
  apply (Pi.basisFun ℤ κ).ext
  intro i
  simp only [Pi.basisFun_apply]
  rw [orthantGen_apply']
  simp [Int.toNat_of_nonneg (hm i)]

private theorem proj_mem_orthantMonoid' (κ : Type) [Fintype κ] [DecidableEq κ] (l : κ) :
    (LinearMap.proj l : Module.Dual ℤ (κ → ℤ)) ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)) (orthantSet κ) := by
  rw [mem_orthantMonoid_iff']
  intro l'
  by_cases h : l = l' <;> simp [Pi.single_apply, h]

/-- `k[t_l] → k[P_{ℝ^κ_{≥0}}]`, `t_l ↦ χ^{e_l^*}`. -/
private noncomputable def orthantAlgHom' (k : Type*) [CommRing k] (κ : Type) [Fintype κ]
    [DecidableEq κ] :
    MvPolynomial κ k →ₐ[k] supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)) (orthantSet κ)) :=
  MvPolynomial.aeval fun l =>
    ⟨AddMonoidAlgebra.of' k _ (LinearMap.proj l : Module.Dual ℤ (κ → ℤ)),
      of'_mem_supportedSubalgebra' _ (proj_mem_orthantMonoid' κ l)⟩

private theorem orthantAlgHom_X' (k : Type*) [CommRing k] (κ : Type) [Fintype κ]
    [DecidableEq κ] (l : κ) :
    (orthantAlgHom' k κ (MvPolynomial.X l) : AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ))) =
      AddMonoidAlgebra.of' k _ (LinearMap.proj l : Module.Dual ℤ (κ → ℤ)) := by
  simp [orthantAlgHom']

private theorem orthantAlgHom_val' (k : Type*) [CommRing k] (κ : Type) [Fintype κ]
    [DecidableEq κ] (x : MvPolynomial κ k) :
    (orthantAlgHom' k κ x : AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ))) =
      AddMonoidAlgebra.mapDomain (orthantGen' κ) x := by
  let g : MvPolynomial κ k →ₐ[k] AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ)) :=
    AddMonoidAlgebra.mapDomainAlgHom k k (orthantGen' κ)
  have := MvPolynomial.algHom_ext (f := (Subalgebra.val _).comp (orthantAlgHom' k κ)) (g := g)
    (fun l => by
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, orthantAlgHom_X']
      show _ = AddMonoidAlgebra.mapDomain (orthantGen' κ) (AddMonoidAlgebra.single _ _)
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.of'_apply]
      congr 1
      have : orthantGen' κ (Finsupp.single l 1) = LinearMap.proj l := by
        apply (Pi.basisFun ℤ κ).ext
        intro i
        simp only [Pi.basisFun_apply]
        rw [orthantGen_apply']
        by_cases h : l = i <;> simp [Pi.single_apply, h, Finsupp.single_apply]
      exact this.symm)
  exact AlgHom.congr_fun this x

private theorem orthantAlgHom_bijective' (k : Type*) [CommRing k] (κ : Type) [Fintype κ]
    [DecidableEq κ] : Function.Bijective (orthantAlgHom' k κ) := by
  classical
  refine ⟨fun x y hxy => ?_, ?_⟩
  · have := congrArg Subtype.val hxy
    rw [orthantAlgHom_val', orthantAlgHom_val'] at this
    exact AddMonoidAlgebra.mapDomain_injective (orthantGen_injective' κ) this
  · rintro ⟨y, hy⟩
    have hy' : y ∈ AddMonoidAlgebra.supported k k
        ((toricMonoid ℝ (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ))
          (orthantSet κ) : AddSubmonoid _) : Set _) := hy
    let g : MvPolynomial κ k →ₐ[k] AddMonoidAlgebra k (Module.Dual ℤ (κ → ℤ)) :=
      AddMonoidAlgebra.mapDomainAlgHom k k (orthantGen' κ)
    have hle : AddMonoidAlgebra.supported k k
        ((toricMonoid ℝ (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ))
          (orthantSet κ) : AddSubmonoid _) : Set _) ≤ LinearMap.range g.toLinearMap := by
      rw [AddMonoidAlgebra.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨c, rfl⟩ := orthantGen_surj' κ t ht
      refine ⟨AddMonoidAlgebra.single c 1, ?_⟩
      show AddMonoidAlgebra.mapDomain (orthantGen' κ) (AddMonoidAlgebra.single c 1) = _
      rw [AddMonoidAlgebra.mapDomain_single]
    obtain ⟨x, hx⟩ := hle hy'
    refine ⟨x, Subtype.ext ?_⟩
    rw [orthantAlgHom_val']
    exact hx

/-- The identification `X_{ℝ^κ_{≥0}} → 𝔸^κ` through the coordinates `χ^{e_l^*}`. -/
private noncomputable abbrev thetaOrth (k : Type u) [Field k] (κ : Type) [Fintype κ]
    [DecidableEq κ] :
    affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)) (orthantSet κ) ⟶
      𝔸(ULift.{u} κ; Spec (.of k)) :=
  AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k _)))
    (fun j : ULift.{u} κ => (Scheme.ΓSpecIso _).inv
      ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1,
        single_mem_supportedSubalgebra' _ (proj_mem_orthantMonoid' κ j.down)⟩)

private lemma thetaOrth_eq (k : Type u) [Field k] (κ : Type) [Fintype κ] [DecidableEq κ] :
    thetaOrth k κ = Spec.map (CommRingCat.ofHom
      (((orthantAlgHom' k κ).comp (MvPolynomial.rename ULift.down)).toRingHom)) ≫
      (AffineSpace.SpecIso (ULift.{u} κ) (.of k)).inv := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [AffineSpace.homOfVector_over, Category.assoc, AffineSpace.SpecIso_inv_over,
      ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact (AlgHom.commutes ((orthantAlgHom' k κ).comp (MvPolynomial.rename ULift.down)) x).symm
  · intro i
    rw [AffineSpace.homOfVector_appTop_coord]
    rw [Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [AffineSpace.SpecIso_inv_appTop_coord]
    have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
      (((orthantAlgHom' k κ).comp (MvPolynomial.rename ULift.down)).toRingHom))
    have h2 := congrArg (fun F => F.hom (MvPolynomial.X i)) this
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
    erw [← h2]
    congr 1
    apply Subtype.ext
    simp [orthantAlgHom_X']

private lemma isIso_thetaOrth (k : Type u) [Field k] (κ : Type) [Fintype κ] [DecidableEq κ] :
    IsIso (thetaOrth k κ) := by
  rw [thetaOrth_eq]
  have hb : Function.Bijective
      (((orthantAlgHom' k κ).comp (MvPolynomial.rename ULift.down)).toRingHom) :=
    (orthantAlgHom_bijective' k κ).comp (MvPolynomial.renameEquiv k Equiv.ulift).bijective
  haveI : IsIso (Spec.map (CommRingCat.ofHom
      (((orthantAlgHom' k κ).comp (MvPolynomial.rename ULift.down)).toRingHom))) := by
    have := (RingEquiv.ofBijective _ hb).toCommRingCatIso
    exact inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso
      (RingEquiv.ofBijective _ hb)).hom))
  infer_instance

/-- A toric morphism is `Spec` of a `k`-algebra map acting on characters by `χ^{m'} ↦ χ^{ψ m'}`. -/
private theorem exists_toricMorphism_eq_spec' {R N N' : Type*} {M M' : Type w} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid M']
    [Module R M'] [AddCommMonoid N'] [Module R N'] (k : Type*) [CommRing k] (A : Type*)
    [CommSemiring A] [PartialOrder A] [IsOrderedRing A] [Algebra R A] {p : M →ₗ[R] N →ₗ[R] R}
    {p' : M' →ₗ[R] N' →ₗ[R] R} (φ : N →ₗ[R] N') (ψ : M' →ₗ[R] M)
    (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u)) {σ : Set (A ⊗[R] N)} {σ' : Set (A ⊗[R] N')}
    (hσ : Set.MapsTo (φ.baseChange A) σ σ') :
    ∃ g : supportedSubalgebra k (toricMonoid A p' σ') →ₐ[k] supportedSubalgebra k (toricMonoid A p σ),
      (∀ x, (g x : AddMonoidAlgebra k M) =
        AddMonoidAlgebra.mapDomain ψ.toAddMonoidHom (x : AddMonoidAlgebra k M')) ∧
      toricMorphism k A φ ψ hφψ hσ = Spec.map (CommRingCat.ofHom g.toRingHom) :=
  ⟨_, fun _ => rfl, rfl⟩

private theorem toricMorphism_appTop_inv {R N N' : Type*} {M M' : Type w} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid M']
    [Module R M'] [AddCommMonoid N'] [Module R N'] (k : Type*) [CommRing k] (A : Type*)
    [CommSemiring A] [PartialOrder A] [IsOrderedRing A] [Algebra R A] {p : M →ₗ[R] N →ₗ[R] R}
    {p' : M' →ₗ[R] N' →ₗ[R] R} (φ : N →ₗ[R] N') (ψ : M' →ₗ[R] M)
    (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u)) {σ : Set (A ⊗[R] N)} {σ' : Set (A ⊗[R] N')}
    (hσ : Set.MapsTo (φ.baseChange A) σ σ') (x : supportedSubalgebra k (toricMonoid A p' σ')) :
    ∃ y : supportedSubalgebra k (toricMonoid A p σ),
      (y : AddMonoidAlgebra k M) =
        AddMonoidAlgebra.mapDomain ψ.toAddMonoidHom (x : AddMonoidAlgebra k M') ∧
      (toricMorphism k A φ ψ hφψ hσ).appTop ((Scheme.ΓSpecIso (.of _)).inv x) =
        (Scheme.ΓSpecIso (.of _)).inv y := by
  obtain ⟨g, hg, he⟩ := exists_toricMorphism_eq_spec' (p := p) (p' := p') k A φ ψ hφψ hσ
  refine ⟨g x, hg x, ?_⟩
  rw [he]
  have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g.toRingHom)
  exact (congrArg (fun F => F.hom x) this).symm

private lemma prod_pow_inv {R : CommRingCat.{u}} {ι : Type*} [Fintype ι] (a : ι → R) (n : ι → ℕ) :
    ∏ x, (Scheme.ΓSpecIso R).inv (a x) ^ n x = (Scheme.ΓSpecIso R).inv (∏ x, a x ^ n x) := by
  simp [map_prod, map_pow]

/-- The monomial map `𝔸^κ ⟶ 𝔸^ι`, `t_j ↦ ∏_l s_l ^ h_{jl}`. -/
private noncomputable def monomialMap (k : Type u) [Field k] (ι κ : Type) [Fintype ι]
    [Fintype κ] (h : ι → κ → ℤ) :
    𝔸(ULift.{u} κ; Spec (.of k)) ⟶ 𝔸(ULift.{u} ι; Spec (.of k)) :=
  AffineSpace.homOfVector (𝔸(ULift.{u} κ; Spec (.of k)) ↘ Spec (.of k))
    (fun j : ULift.{u} ι => ∏ l : ULift.{u} κ,
      AffineSpace.coord (Spec (.of k)) l ^ (h j.down l.down).toNat)

private lemma thetaOrth_comm (k : Type u) [Field k] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (h : Matrix ι κ ℤ) (hh : ∀ j l, 0 ≤ h j l)
    (hmap : Set.MapsTo (h.mulVecLin.baseChange ℝ) (orthantSet κ) (orthantSet ι)) :
    toricMorphism k ℝ
      (p := (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)))
      (p' := (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)))
      h.mulVecLin h.mulVecLin.dualMap (fun _ _ => rfl) hmap ≫ thetaOrth k ι =
    thetaOrth k κ ≫ monomialMap k ι κ (fun j l => h j l) := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, AffineSpace.homOfVector_over, monomialMap,
      Category.assoc, AffineSpace.homOfVector_over, AffineSpace.homOfVector_over]
    obtain ⟨g, -, he⟩ := exists_toricMorphism_eq_spec' (p := (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)))
      (p' := (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ))) k ℝ
      h.mulVecLin h.mulVecLin.dualMap (fun _ _ => rfl) hmap
    rw [he, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact g.commutes x
  · intro j
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [thetaOrth, AffineSpace.homOfVector_appTop_coord, monomialMap,
      AffineSpace.homOfVector_appTop_coord]
    obtain ⟨y, hy, hT⟩ := toricMorphism_appTop_inv
      (p := (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)))
      (p' := (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ))) k ℝ
      h.mulVecLin h.mulVecLin.dualMap (fun _ _ => rfl) hmap
      ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1,
        single_mem_supportedSubalgebra' _ (proj_mem_orthantMonoid' ι j.down)⟩
    rw [hT]
    simp only [map_prod, map_pow]
    simp only [thetaOrth, AffineSpace.homOfVector_appTop_coord]
    refine Eq.trans ?_ (prod_pow_inv (R := CommRingCat.of (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)) (orthantSet κ))))
      (fun x : ULift.{u} κ => (⟨AddMonoidAlgebra.single (LinearMap.proj x.down) 1,
        single_mem_supportedSubalgebra' _ (proj_mem_orthantMonoid' κ x.down)⟩ :
          supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)) (orthantSet κ))))
      (fun x => (h j.down x.down).toNat)).symm
    congr 1
    apply Subtype.ext
    rw [hy]
    push_cast
    simp only [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single,
      AddMonoidAlgebra.mapDomain_single, one_pow, Finset.prod_const_one]
    congr 1
    have e1 : ∑ i : ULift.{u} κ, (h j.down i.down).toNat • (LinearMap.proj i.down :
        Module.Dual ℤ (κ → ℤ)) = ∑ i : κ, (h j.down i).toNat • (LinearMap.proj i :
        Module.Dual ℤ (κ → ℤ)) := Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl)
    rw [e1]
    apply (Pi.basisFun ℤ κ).ext
    intro i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, Int.toNat_of_nonneg (hh j.down i)]
    exact hh _ _

private theorem mapsTo_orthant_mulVecLin' {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (h : Matrix ι κ ℤ) (hh : ∀ j l, 0 ≤ h j l) :
    Set.MapsTo (h.mulVecLin.baseChange ℝ) (orthantSet κ) (orthantSet ι) := by
  intro u hu j
  have key : ∀ v : ℝ ⊗[ℤ] (κ → ℤ),
      pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip
        (h.mulVecLin.baseChange ℝ v) (1 ⊗ₜ LinearMap.proj j) =
      ∑ l, (h j l : ℝ) * pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip v
        (1 ⊗ₜ LinearMap.proj l) := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      simp [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_comm,
        mul_left_comm]
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy, mul_add, Finset.sum_add_distrib]
  rw [key]
  exact Finset.sum_nonneg fun l _ => mul_nonneg (Int.cast_nonneg (hh j l)) (hu l)

/-- The toric morphism `X_σ ⟶ 𝔸^n` of a toroidal chart. -/
private noncomputable abbrev toricToAffine (k : Type u) [Field k] {N : Type} [AddCommGroup N]
    {n : ℕ} (σ : Set (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hφ : Set.MapsTo (φ.baseChange ℝ) σ (orthantSet (Fin n))) :
    affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ ⟶
      𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
  toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) hφ ≫
    thetaOrth k (Fin n)

private lemma isPullback_toricToAffine {k : Type u} [Field k] {N : Type} [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] {n n' : ℕ} {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    {φ : N →ₗ[ℤ] (Fin n → ℤ)}
    (hws : PointedCone.IsWeaklySemistable
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    (hmaps : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N)) (orthantSet (Fin n)))
    {h : Matrix (Fin n) (Fin n') ℤ} (hh : ∀ j l, 0 ≤ h j l) :
    IsPullback
      (toricMorphism k ℝ
        (p := (LinearMap.id : Module.Dual ℤ (pushoutDual φ h) →ₗ[ℤ] Module.Dual ℤ (pushoutDual φ h)))
        (p' := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
        (LinearMap.fst ℤ N (Fin n' → ℤ) ∘ₗ (pushoutDual φ h).subtype)
        ((LinearMap.fst ℤ N (Fin n' → ℤ) ∘ₗ (pushoutDual φ h).subtype).dualMap ∘ₗ LinearMap.id)
        (fun _ _ => rfl) (σ := (pushoutCone σ φ h : Set (ℝ ⊗[ℤ] pushoutDual φ h)))
        (σ' := (σ : Set (ℝ ⊗[ℤ] N))) (fun _ hu => hu.1))
      (toricToAffine k (pushoutCone σ φ h : Set (ℝ ⊗[ℤ] pushoutDual φ h))
        (LinearMap.snd ℤ N (Fin n' → ℤ) ∘ₗ (pushoutDual φ h).subtype)
        (fun _ hu l => hu.2 ⟨l, rfl⟩))
      (toricToAffine k (σ : Set (ℝ ⊗[ℤ] N)) φ hmaps)
      (monomialMap k (Fin n) (Fin n') (fun j l => h j l)) := by
  have hP := PointedCone.IsWeaklySemistable.isPullback_toricMorphism_pushoutCone (k := k)
    (𝕜 := ℝ) (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)) hws hσ hσs
    (ψ := φ.dualMap) (fun _ _ => rfl) hmaps hh
  haveI := isIso_thetaOrth k (Fin n)
  haveI := isIso_thetaOrth k (Fin n')
  refine hP.of_iso (Iso.refl _) (Iso.refl _) (asIso (thetaOrth k (Fin n')))
    (asIso (thetaOrth k (Fin n))) ?_ ?_ ?_ ?_ <;>
    first
    | exact thetaOrth_comm k h hh (mapsTo_orthant_mulVecLin' h hh)
    | simp

end Orthant

section ULiftTransport

/-- The evaluation pairing on `ULift (Module.Dual ℤ N)`, a lattice in the universe `u`. -/
private noncomputable def pU (N : Type) [AddCommGroup N] :
    ULift.{u} (Module.Dual ℤ N) →ₗ[ℤ] N →ₗ[ℤ] ℤ :=
  (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ∘ₗ ULift.moduleEquiv.toLinearMap

private lemma pU_apply (N : Type) [AddCommGroup N] (m : ULift.{u} (Module.Dual ℤ N)) (x : N) :
    pU N m x = m.down x := rfl

private instance pU_isPerfPair (N : Type) [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] :
    (pU.{u} N).IsPerfPair :=
  LinearMap.IsPerfPair.of_bijective _ (by
    have : Function.Bijective (ULift.moduleEquiv (R := ℤ) (M := Module.Dual ℤ N)) :=
      ULift.moduleEquiv.bijective
    exact this)

private lemma pairing_pU (N : Type) [AddCommGroup N] (u : ℝ ⊗[ℤ] N) (m : ULift.{u} (Module.Dual ℤ N)) :
    pairingBaseChange ℝ (pU.{u} N).flip u (1 ⊗ₜ m) =
      pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u
        (1 ⊗ₜ m.down) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp [pU_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private theorem mapDomain_mem_supported'' {k : Type*} [CommSemiring k] {M M' : Type*} [AddMonoid M]
    [AddMonoid M'] (f : M →+ M') (S : Set M) (T : Set M') (hf : ∀ m ∈ S, f m ∈ T)
    {x : AddMonoidAlgebra k M} (hx : x ∈ AddMonoidAlgebra.supported k k S) :
    AddMonoidAlgebra.mapDomain f x ∈ AddMonoidAlgebra.supported k k T := by
  classical
  rw [AddMonoidAlgebra.mem_supported] at hx ⊢
  intro t ht
  rw [AddMonoidAlgebra.coeff_mapDomain] at ht
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finset.mem_coe.1 ht))
  exact hf m (hx hm)

/-- An isomorphism `e : M ≃+ M'` carrying the submonoid `S` onto `S'` induces
`k[S] ≃ₐ[k] k[S']`. -/
private noncomputable def transportSupported' (k : Type*) [CommRing k] {M M' : Type*}
    [AddCommMonoid M] [AddCommMonoid M'] (e : M ≃+ M') (S : AddSubmonoid M) (S' : AddSubmonoid M')
    (hS : ∀ m, m ∈ S ↔ e m ∈ S') :
    supportedSubalgebra k S ≃ₐ[k] supportedSubalgebra k S' :=
  AlgEquiv.ofBijective
    (((AddMonoidAlgebra.mapDomainAlgHom k k e.toAddMonoidHom).comp
      (supportedSubalgebra k S).val).codRestrict (supportedSubalgebra k S') (fun x =>
        mapDomain_mem_supported'' e.toAddMonoidHom (S : Set M) (S' : Set M')
          (fun m hm => (hS m).1 hm) x.2))
    ⟨fun x y hxy => Subtype.ext (AddMonoidAlgebra.mapDomain_injective e.injective
        (congrArg Subtype.val hxy)), fun y => by
      refine ⟨⟨AddMonoidAlgebra.mapDomain e.symm.toAddMonoidHom (y : AddMonoidAlgebra k M'),
        mapDomain_mem_supported'' e.symm.toAddMonoidHom (S' : Set M') (S : Set M)
          (fun m' hm' => (hS _).2 (by simpa using hm')) y.2⟩, Subtype.ext ?_⟩
      show AddMonoidAlgebra.mapDomain e.toAddMonoidHom
        (AddMonoidAlgebra.mapDomain e.symm.toAddMonoidHom _) = _
      apply AddMonoidAlgebra.ext
      rw [AddMonoidAlgebra.coeff_mapDomain, AddMonoidAlgebra.coeff_mapDomain,
        ← Finsupp.mapDomain_comp]
      have : (⇑e.toAddMonoidHom ∘ ⇑e.symm.toAddMonoidHom) = id := by ext; simp
      rw [this, Finsupp.mapDomain_id]⟩

/-- `k[P_σ] ⊆ k[ULift M]` and `k[P_σ] ⊆ k[M]` are isomorphic. -/
private noncomputable def xiRingEquiv (k : Type*) [CommRing k] {N : Type} [AddCommGroup N]
    (σ : Set (ℝ ⊗[ℤ] N)) :
    supportedSubalgebra k (toricMonoid ℝ (pU.{u} N) σ) ≃ₐ[k]
      supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ) :=
  transportSupported' k (ULift.moduleEquiv (R := ℤ) (M := Module.Dual ℤ N)).toAddEquiv _ _
    (fun m => by
      rw [mem_toricMonoid_iff', mem_toricMonoid_iff']
      refine forall₂_congr fun u _ => ?_
      rw [pairing_pU]
      rfl)

private lemma toricToAffine_eq {k : Type u} [Field k] {N : Type} [AddCommGroup N] {n : ℕ}
    (σ : Set (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hφ : Set.MapsTo (φ.baseChange ℝ) σ (orthantSet (Fin n)))
    (hμσ : ∀ j : Fin n, (ULift.up (φ.dualMap (LinearMap.proj j)) : ULift.{u} (Module.Dual ℤ N)) ∈
      toricMonoid ℝ (pU.{u} N) σ) :
    toricToAffine k σ φ hφ =
      Spec.map (CommRingCat.ofHom (xiRingEquiv.{u} k σ).toRingEquiv.toRingHom) ≫
      AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k
        (supportedSubalgebra k (toricMonoid ℝ (pU.{u} N) σ)))))
        (fun j : ULift.{u} (Fin n) => (Scheme.ΓSpecIso _).inv
          ⟨AddMonoidAlgebra.single
            (ULift.up (φ.dualMap (LinearMap.proj j.down)) : ULift.{u} (Module.Dual ℤ N)) 1,
            single_mem_supportedSubalgebra' _ (hμσ j.down)⟩) := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [AffineSpace.comp_homOfVector, AffineSpace.homOfVector_over, toricToAffine,
      Category.assoc, thetaOrth, AffineSpace.homOfVector_over, ← Spec.map_comp]
    obtain ⟨g, -, he⟩ := exists_toricMorphism_eq_spec'
      (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
      (p' := (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))) k ℝ
      φ φ.dualMap (fun _ _ => rfl) hφ
    rw [he, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact (g.commutes x).trans ((xiRingEquiv k σ).commutes x).symm
  · intro j
    simp only [toricToAffine, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    simp only [thetaOrth, AffineSpace.homOfVector_appTop_coord]
    obtain ⟨y, hy, hT⟩ := toricMorphism_appTop_inv
      (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
      (p' := (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))) k ℝ
      φ φ.dualMap (fun _ _ => rfl) hφ
      ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1,
        single_mem_supportedSubalgebra' _ (proj_mem_orthantMonoid' (Fin n) j.down)⟩
    rw [hT]
    have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (xiRingEquiv.{u} k σ).toRingEquiv.toRingHom)
    have h2 := congrArg (fun F => F.hom ⟨AddMonoidAlgebra.single
      (ULift.up (φ.dualMap (LinearMap.proj j.down)) : ULift.{u} (Module.Dual ℤ N)) 1,
        single_mem_supportedSubalgebra' _ (hμσ j.down)⟩) this
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
    erw [← h2]
    congr 1
    apply Subtype.ext
    rw [hy]
    show _ = AddMonoidAlgebra.mapDomain _ _
    simp [AddMonoidAlgebra.mapDomain_single]

private lemma exists_pullback_iso_of_comp_eq {X X' A V : Scheme.{u}} (Ξ : X ⟶ X') [IsIso Ξ]
    (f : X ⟶ A) (f' : X' ⟶ A) (hf : Ξ ≫ f' = f) (g : V ⟶ A) :
    ∃ θ : pullback f g ≅ pullback f' g, θ.hom ≫ pullback.snd f' g = pullback.snd f g := by
  have hpb : IsPullback (pullback.fst f g ≫ Ξ) (pullback.snd f g) f' g := by
    refine IsPullback.of_iso (IsPullback.of_hasPullback f g) (Iso.refl _) (asIso Ξ) (Iso.refl _)
      (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp [hf]
  exact ⟨hpb.isoPullback, hpb.isoPullback_hom_snd⟩

private lemma isIso_xi {k : Type u} [Field k] {N : Type} [AddCommGroup N] (σ : Set (ℝ ⊗[ℤ] N)) :
    IsIso (Spec.map (CommRingCat.ofHom (xiRingEquiv.{u} k σ).toRingEquiv.toRingHom)) :=
  inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso (xiRingEquiv.{u} k σ).toRingEquiv).hom))

private theorem exists_twist {k : Type u} [Field k] [CharZero k] {N : Type} [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] {n : ℕ}
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient) (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hφ : Function.Surjective (φ.baseChange ℚ))
    (hmaps : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N)) (orthantSet (Fin n)))
    {V : Scheme.{u}} (sV : V ⟶ Spec (.of k)) (hV : Mori.IsNormalVariety k sV) [IsAffine V]
    (v : V) (hv : IsClosed ({v} : Set V)) (ζ ζ' : Fin n → Γ(V, ⊤)) (u : Fin n → Γ(V, ⊤)ˣ)
    (hζ : ∀ j, ζ' j = u j * ζ j) :
    ∃ (V₁ : Scheme.{u}) (e : V₁ ⟶ V) (v₁ : V₁)
      (α : pullback (toricToAffine k (σ : Set (ℝ ⊗[ℤ] N)) φ hmaps)
          (e ≫ AffineSpace.homOfVector sV (fun j : ULift.{u} (Fin n) => ζ j.down)) ≅
        pullback (toricToAffine k (σ : Set (ℝ ⊗[ℤ] N)) φ hmaps)
          (e ≫ AffineSpace.homOfVector sV (fun j : ULift.{u} (Fin n) => ζ' j.down))),
      Mori.IsNormalVariety k (e ≫ sV) ∧ IsAffine V₁ ∧ Etale e ∧ IsClosed ({v₁} : Set V₁) ∧
        e.base v₁ = v ∧ α.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  have hμσ : ∀ j : Fin n, (ULift.up (φ.dualMap (LinearMap.proj j)) : ULift.{u} (Module.Dual ℤ N)) ∈
      toricMonoid ℝ (pU.{u} N) (σ : Set (ℝ ⊗[ℤ] N)) := by
    intro j w hw
    show 0 ≤ pairingBaseChange ℝ (pU.{u} N).flip w (1 ⊗ₜ _)
    rw [pairing_pU]
    have key : ∀ w : ℝ ⊗[ℤ] N,
        pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip w
          (1 ⊗ₜ φ.dualMap (LinearMap.proj j)) =
        pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
          (φ.baseChange ℝ w) (1 ⊗ₜ LinearMap.proj j) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a x => simp
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    exact (key w).symm ▸ hmaps hw j
  obtain ⟨V₁, e, v₁, α, h1, h2, h3, h4, h5, h6, -⟩ :=
    PointedCone.IsRationalPolyhedral.exists_etale_iso_pullback_of_eq_units_mul (𝕜 := ℝ)
      (pU.{u} N) hσ hσs φ hφ (fun j => ULift.up (φ.dualMap (LinearMap.proj j)))
      (fun j x => rfl) hμσ
      (AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k
        (supportedSubalgebra k (toricMonoid ℝ (pU.{u} N) (σ : Set (ℝ ⊗[ℤ] N)))))))
        (fun j : ULift.{u} (Fin n) => (Scheme.ΓSpecIso _).inv
          ⟨AddMonoidAlgebra.of' k _
            (ULift.up (φ.dualMap (LinearMap.proj j.down)) : ULift.{u} (Module.Dual ℤ N)),
            of'_mem_supportedSubalgebra' _ (hμσ j.down)⟩))
      rfl sV hV v hv ζ ζ' u hζ
  haveI := isIso_xi.{u} (k := k) (σ : Set (ℝ ⊗[ℤ] N))
  have hΞ : toricToAffine k (σ : Set (ℝ ⊗[ℤ] N)) φ hmaps =
      Spec.map (CommRingCat.ofHom (xiRingEquiv.{u} k (σ : Set (ℝ ⊗[ℤ] N))).toRingEquiv.toRingHom) ≫
      AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k
        (supportedSubalgebra k (toricMonoid ℝ (pU.{u} N) (σ : Set (ℝ ⊗[ℤ] N)))))))
        (fun j : ULift.{u} (Fin n) => (Scheme.ΓSpecIso _).inv
          ⟨AddMonoidAlgebra.of' k _
            (ULift.up (φ.dualMap (LinearMap.proj j.down)) : ULift.{u} (Module.Dual ℤ N)),
            of'_mem_supportedSubalgebra' _ (hμσ j.down)⟩) :=
    toricToAffine_eq (k := k) (σ : Set (ℝ ⊗[ℤ] N)) φ hmaps hμσ
  obtain ⟨θ₁, hθ₁⟩ := exists_pullback_iso_of_comp_eq
    (Spec.map (CommRingCat.ofHom (xiRingEquiv.{u} k (σ : Set (ℝ ⊗[ℤ] N))).toRingEquiv.toRingHom))
    (toricToAffine k (σ : Set (ℝ ⊗[ℤ] N)) φ hmaps) _ hΞ.symm
    (e ≫ AffineSpace.homOfVector sV (fun j : ULift.{u} (Fin n) => ζ j.down))
  obtain ⟨θ₂, hθ₂⟩ := exists_pullback_iso_of_comp_eq
    (Spec.map (CommRingCat.ofHom (xiRingEquiv.{u} k (σ : Set (ℝ ⊗[ℤ] N))).toRingEquiv.toRingHom))
    (toricToAffine k (σ : Set (ℝ ⊗[ℤ] N)) φ hmaps) _ hΞ.symm
    (e ≫ AffineSpace.homOfVector sV (fun j : ULift.{u} (Fin n) => ζ' j.down))
  refine ⟨V₁, e, v₁, θ₁ ≪≫ α ≪≫ θ₂.symm, h1, h2, h3, h4, h5, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← hθ₂, Iso.inv_hom_id_assoc, h6, hθ₁]

end ULiftTransport

section TT

/-- The monomial map composed with the coordinates: `z₁ ≫ monomialMap = ζ` where
`ζ_j = ∏_l z_l ^ h_{jl}`. -/
private lemma homOfVector_comp_monomialMap {k : Type u} [Field k] {n n' : ℕ}
    {V₁ : Scheme.{u}} (s : V₁ ⟶ Spec (.of k)) (z' : Fin n' → Γ(V₁, ⊤)) (hN : Fin n → Fin n' → ℕ) :
    AffineSpace.homOfVector s (fun l : ULift.{u} (Fin n') => z' l.down) ≫
      monomialMap k (Fin n) (Fin n') (fun j l => (hN j l : ℤ)) =
    AffineSpace.homOfVector s (fun j : ULift.{u} (Fin n) => ∏ l, z' l ^ hN j.down l) := by
  rw [monomialMap, AffineSpace.comp_homOfVector, AffineSpace.homOfVector_over]
  congr 1
  funext j
  simp only [Function.comp_apply, map_prod, map_pow, AffineSpace.homOfVector_appTop_coord]
  exact Fintype.prod_equiv Equiv.ulift _ _ (fun l => by simp)

/-- **Toric base change and torus twist.** -/
private theorem exists_twist_pushout {k : Type u} [Field k] [CharZero k] {N : Type}
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {n n' : ℕ}
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (Fin n → ℤ)}
    (hws : PointedCone.IsWeaklySemistable
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    (hφ : Function.Surjective (φ.baseChange ℚ))
    (hmaps : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N)) (orthantSet (Fin n)))
    (hN : Fin n → Fin n' → ℕ)
    {V : Scheme.{u}} (sV : V ⟶ Spec (.of k)) (hV : Mori.IsNormalVariety k sV) [IsAffine V]
    (v : V) (hv : IsClosed ({v} : Set V)) (z' : Fin n' → Γ(V, ⊤)) (ζ' : Fin n → Γ(V, ⊤))
    (u : Fin n → Γ(V, ⊤)ˣ) (hζ' : ∀ j, ζ' j = u j * ∏ l, z' l ^ hN j l) :
    ∃ (V₁ : Scheme.{u}) (e : V₁ ⟶ V) (v₁ : V₁),
      Mori.IsNormalVariety k (e ≫ sV) ∧ IsAffine V₁ ∧ Etale e ∧ IsClosed ({v₁} : Set V₁) ∧
      e.base v₁ = v ∧
      ∃ θ : pullback
          (toricToAffine k (pushoutCone σ φ (fun j l => (hN j l : ℤ)) :
            Set (ℝ ⊗[ℤ] pushoutDual φ (fun j l => (hN j l : ℤ))))
            (LinearMap.snd ℤ N (Fin n' → ℤ) ∘ₗ (pushoutDual φ (fun j l => (hN j l : ℤ))).subtype)
            (fun _ hu l => hu.2 ⟨l, rfl⟩))
          (AffineSpace.homOfVector (e ≫ sV)
            (fun l : ULift.{u} (Fin n') => e.appTop (z' l.down))) ≅
        pullback (toricToAffine k (σ : Set (ℝ ⊗[ℤ] N)) φ hmaps)
          (e ≫ AffineSpace.homOfVector sV (fun j : ULift.{u} (Fin n) => ζ' j.down)),
        θ.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  obtain ⟨V₁, e, v₁, α, h1, h2, h3, h4, h5, h6⟩ := exists_twist hσ hσs φ hφ hmaps sV hV v hv
    (fun j => ∏ l, z' l ^ hN j l) ζ' u hζ'
  refine ⟨V₁, e, v₁, h1, h2, h3, h4, h5, ?_⟩
  have hsq := isPullback_toricToAffine (k := k) (n' := n') hws hσ hσs hmaps
    (h := fun j l => (hN j l : ℤ)) (fun j l => Int.natCast_nonneg _)
  have hpast := IsPullback.paste_horiz
    (IsPullback.of_hasPullback (toricToAffine k (pushoutCone σ φ (fun j l => (hN j l : ℤ)) :
            Set (ℝ ⊗[ℤ] pushoutDual φ (fun j l => (hN j l : ℤ))))
            (LinearMap.snd ℤ N (Fin n' → ℤ) ∘ₗ (pushoutDual φ (fun j l => (hN j l : ℤ))).subtype)
            (fun _ hu l => hu.2 ⟨l, rfl⟩))
      (AffineSpace.homOfVector (e ≫ sV) (fun l : ULift.{u} (Fin n') => e.appTop (z' l.down)))) hsq
  have hcomp := homOfVector_comp_monomialMap (k := k) (n := n) (e ≫ sV)
    (fun l => e.appTop (z' l)) hN
  have hz : AffineSpace.homOfVector (e ≫ sV)
      (fun l : ULift.{u} (Fin n') => e.appTop (z' l.down)) ≫
      monomialMap k (Fin n) (Fin n') (fun j l => (hN j l : ℤ)) =
      e ≫ AffineSpace.homOfVector sV
        (fun j : ULift.{u} (Fin n) => (fun j => ∏ l, z' l ^ hN j l) j.down) := by
    rw [hcomp, AffineSpace.comp_homOfVector]
    congr 1
    funext j
    simp [map_prod, map_pow]
  refine ⟨hpast.isoPullback ≪≫ pullback.congrHom rfl hz ≪≫ α, ?_⟩
  simp only [Iso.trans_hom, Category.assoc]
  rw [h6]
  simp

end TT

section Comap

private lemma ker_inl_of_isPushout {A B C P : CommRingCat.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {inl : B ⟶ P} {inr : C ⟶ P} (h : IsPushout f g inl inr)
    (hg : Function.Surjective g.hom) :
    RingHom.ker inl.hom = Ideal.map f.hom (RingHom.ker g.hom) := by
  apply le_antisymm
  · let I := Ideal.map f.hom (RingHom.ker g.hom)
    let e := RingHom.quotientKerEquivOfSurjective hg
    let g' : C →+* B ⧸ I :=
      ((Ideal.Quotient.lift (RingHom.ker g.hom) ((Ideal.Quotient.mk I).comp f.hom)
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))).comp
        e.symm.toRingHom)
    have hgg : ∀ a, g' (g.hom a) = Ideal.Quotient.mk I (f.hom a) := by
      intro a
      have : e.symm (g.hom a) = Ideal.Quotient.mk (RingHom.ker g.hom) a := by
        rw [RingEquiv.symm_apply_eq]
        rfl
      simp only [g', RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [this]
      rfl
    let Q : CommRingCat.{u} := CommRingCat.of (B ⧸ I)
    have w : f ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) = g ≫ CommRingCat.ofHom g' := by
      ext a
      exact (hgg a).symm
    have key := h.inl_desc (CommRingCat.ofHom (Ideal.Quotient.mk I)) (CommRingCat.ofHom g') w
    intro b hb
    have h1 : (h.desc (CommRingCat.ofHom (Ideal.Quotient.mk I)) (CommRingCat.ofHom g') w).hom
        (inl.hom b) = Ideal.Quotient.mk I b := by
      have := congrArg (fun F => F.hom b) key
      exact this
    rw [RingHom.mem_ker.mp hb, map_zero] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1.symm
  · refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have := congrArg (fun F => F.hom a) h.w
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    rw [this, RingHom.mem_ker.mp ha, map_zero]

private lemma ext_of_isAffine_top {X : Scheme.{u}} [IsAffine X] {I J : X.IdealSheafData}
    (h : I.ideal ⟨⊤, isAffineOpen_top X⟩ = J.ideal ⟨⊤, isAffineOpen_top X⟩) : I = J := by
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  rw [← Scheme.IdealSheafData.map_ideal (I := I) (U := U) (V := ⟨⊤, isAffineOpen_top X⟩)
    (le_top : (U : X.Opens) ≤ ⊤), h, Scheme.IdealSheafData.map_ideal]

private lemma ofIdealTop_span_ideal_top {X : Scheme.{u}} [IsAffine X] (b : Γ(X, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {b})).ideal ⟨⊤, isAffineOpen_top X⟩ =
      Ideal.span {b} := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  simp

private lemma comap_ofIdealTop_span {V₂ V : Scheme.{u}} [IsAffine V₂] [IsAffine V]
    (ε : V₂ ⟶ V) (a : Γ(V, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {a})).comap ε =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {ε.appTop a}) := by
  set J := Scheme.IdealSheafData.ofIdealTop (Ideal.span {a}) with hJ
  haveI : IsAffine J.subscheme := isAffine_of_isAffineHom J.subschemeι
  haveI : IsAffine (pullback ε J.subschemeι) := inferInstance
  have hpo := isPushout_appTop_of_isPullback (IsPullback.of_hasPullback ε J.subschemeι)
  apply ext_of_isAffine_top
  have hsurj : Function.Surjective (J.subschemeι.app ⊤).hom :=
    Scheme.IdealSheafData.subschemeι_app_surjective J ⟨⊤, isAffineOpen_top V⟩
  have hker := Scheme.IdealSheafData.ker_subschemeι_app J ⟨⊤, isAffineOpen_top V⟩
  have h1 := ker_inl_of_isPushout hpo (g := Scheme.Hom.appTop J.subschemeι) hsurj
  have hk : RingHom.ker (Scheme.Hom.appTop J.subschemeι).hom = Ideal.span {a} := by
    rw [← ofIdealTop_span_ideal_top a]
    exact hker
  rw [hk, Ideal.map_span, Set.image_singleton] at h1
  rw [ofIdealTop_span_ideal_top]
  have h2 : (J.comap ε).ideal ⟨⊤, isAffineOpen_top V₂⟩ =
      RingHom.ker ((pullback.fst ε J.subschemeι).app ⊤).hom := by
    exact Scheme.Hom.ker_apply (pullback.fst ε J.subschemeι) ⟨⊤, isAffineOpen_top V₂⟩
  rw [h2]
  exact h1

/-- Pulling back an snc chart along an étale morphism from an affine variety. -/
private lemma isSNCChart_comp_etale {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Divisor B} {b : B} {V : Scheme.{u}} {q : V ⟶ B} {b' : V}
    {n : ℕ} {z : Fin n → Γ(V, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}}
    (h : IsSNCChart sB D b q b' z i) {V₂ : Scheme.{u}} (ε : V₂ ⟶ V) [Etale ε] [IsAffine V₂]
    (hvar : AlgebraicGeometry.IsVariety k ((ε ≫ q) ≫ sB)) (b₂ : V₂) (hb₂ : ε.base b₂ = b') :
    IsSNCChart sB D b (ε ≫ q) b₂ (fun j => ε.appTop (z j)) i := by
  haveI := h.isAffine
  haveI := h.etale
  have hcomp : AffineSpace.homOfVector ((ε ≫ q) ≫ sB)
      (fun j : ULift.{u} (Fin n) => ε.appTop (z j.down)) =
      ε ≫ AffineSpace.homOfVector (q ≫ sB) (fun j : ULift.{u} (Fin n) => z j.down) := by
    rw [AffineSpace.comp_homOfVector, Category.assoc]
    rfl
  have hzl : ∀ s : Set Γ(V, ⊤), ε.base ⁻¹' (V.zeroLocus s : Set V) =
      V₂.zeroLocus (ε.appTop '' s) := fun s => Scheme.preimage_zeroLocus ε s
  refine ⟨inferInstance, hvar, inferInstance, ?_, ?_, ?_, h.injective, ?_, ?_⟩
  · show q.base (ε.base b₂) = b
    rw [hb₂]; exact h.base_apply
  · rw [hcomp]
    haveI := h.smooth
    infer_instance
  · have : b₂ ∈ ε.base ⁻¹' (V.zeroLocus (Set.range z) : Set V) := by
      show ε.base b₂ ∈ V.zeroLocus (Set.range z)
      rw [hb₂]; exact h.mem_zeroLocus
    rw [hzl] at this
    convert this using 2
    rw [← Set.range_comp]
    rfl
  · intro j
    rw [Scheme.IdealSheafData.comap_comp, h.comap_idealSheaf j]
    exact comap_ofIdealTop_span ε (z j)
  · have h1 : (ε ≫ q).base ⁻¹' (D.supp : Set B) = ε.base ⁻¹' (q.base ⁻¹' (D.supp : Set B)) := rfl
    rw [h1, h.preimage_supp, hzl, Set.image_singleton, map_prod]

end Comap

section Local

/-- Every point of a normal locally noetherian scheme has an affine integral open neighbourhood,
given as an open immersion from an affine integral scheme. -/
private lemma exists_integral_affine_openImmersion {P : Scheme.{u}} [IsNormal P]
    [IsLocallyNoetherian P] (b : P) :
    ∃ (V : Scheme.{u}) (j : V ⟶ P) (v : V), IsOpenImmersion j ∧ IsAffine V ∧ IsIntegral V ∧
      j.base v = b := by
  obtain ⟨⟨U, hU, hUi, -⟩, -⟩ := exists_opens_connectedComponents_isIntegral_of_isNormal (X := P)
  set c := ConnectedComponents.mk b with hc
  have hbU : b ∈ (U c : Set P) := by rw [hU]; rfl
  haveI : IsIntegral (U c) := (hUi c).1
  let b' : (U c).toScheme := ⟨b, hbU⟩
  obtain ⟨W, hW, hbW, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := (U c).toScheme) (x := b') (U := ⊤) trivial
  haveI : Nonempty W := ⟨⟨b', hbW⟩⟩
  haveI : IsAffine W.toScheme := hW
  refine ⟨W.toScheme, W.ι ≫ (U c).ι, ⟨b', hbW⟩, inferInstance, inferInstance, inferInstance, rfl⟩

end Local

section NPrechart

/-- A ws prechart whose étale neighbourhood is only known to be normal (and of finite type over
the base field), not yet integral. -/
private structure NPrechart {k : Type u} [Field k] {X B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Divisor B) (f : X ⟶ B) (x : X) where
  V : Scheme.{u}
  q : V ⟶ B
  b' : V
  n : ℕ
  z : Fin n → Γ(V, ⊤)
  i : Fin n → {E : Mori.PrimeDivisor B // E ∈ DB.support ∧ f.base x ∈ E.support}
  isSNCChart : IsSNCChart sB DB (f.base x) q b' z i
  N : Type
  [addCommGroup : AddCommGroup N]
  [free : Module.Free ℤ N]
  [finite : Module.Finite ℤ N]
  σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)
  isRationalPolyhedral : PointedCone.IsRationalPolyhedral σ
  salient : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient
  φ : N →ₗ[ℤ] (Fin n → ℤ)
  mapsTo : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N)) (orthantSet (Fin n))
  isWeaklySemistable :
    PointedCone.IsWeaklySemistable (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ φ
  W : Scheme.{u}
  p : W ⟶ pullback f q
  etale_p : Etale p
  w : W
  fst_apply : (p ≫ pullback.fst f q).base w = x
  snd_apply : (p ≫ pullback.snd f q).base w = b'
  isNormal : IsNormal W
  lft : LocallyOfFiniteType (p ≫ pullback.snd f q ≫ q ≫ sB)
  qc : QuasiCompact (p ≫ pullback.snd f q ≫ q ≫ sB)
  sep : IsSeparated (p ≫ pullback.snd f q ≫ q ≫ sB)
  c : W ⟶ pullback (toricToAffine k (σ : Set (ℝ ⊗[ℤ] N)) φ mapsTo)
    (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) ↦ z j.down)
  etale_c : Etale c
  c_snd : c ≫ pullback.snd _ _ = p ≫ pullback.snd f q

private lemma etale_of_comp_isOpenImmersion {W P Q : Scheme.{u}} (p' : W ⟶ P) (j : P ⟶ Q)
    [IsOpenImmersion j] [Etale (p' ≫ j)] : Etale p' := by
  have hsq : IsPullback (𝟙 W) p' (p' ≫ j) j := IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  exact MorphismProperty.of_isPullback (P := @Etale) hsq ‹_›

private lemma isOpenImmersion_pullbackMap_fst {Y B' V Z : Scheme.{u}} (ι : Z ⟶ Y) [IsOpenImmersion ι]
    (h : Y ⟶ B') (q : V ⟶ B') :
    IsOpenImmersion (pullback.map (ι ≫ h) q h q ι (𝟙 _) (𝟙 _) (by simp) (by simp)) := by
  have hsq : IsPullback (pullback.map (ι ≫ h) q h q ι (𝟙 _) (𝟙 _) (by simp) (by simp))
      (pullback.fst (ι ≫ h) q) (pullback.fst h q) ι := by
    refine IsPullback.of_right (h₁₂ := pullback.snd h q) (v₁₂ := pullback.fst h q)
      (v₁₃ := q) (h₂₂ := h) ?_ (by simp) (IsPullback.of_hasPullback h q).flip
    simpa using (IsPullback.of_hasPullback (ι ≫ h) q).flip
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hsq.flip ‹_›

/-- Restricting a normal prechart to the connected component of the étale neighbourhood gives a
ws prechart of the restriction of the morphism to a connected component of the source. -/
private theorem NPrechart.exists_prechart {k : Type u} [Field k] {Y B' : Scheme.{u}}
    {sB' : B' ⟶ Spec (.of k)} {DB' : Divisor B'} {h : Y ⟶ B'} {y : Y}
    (P : NPrechart sB' DB' h y) (Z : Y.Opens) (hZ : (Z : Set Y) = connectedComponent y) :
    Nonempty (WeaklySemistablePrechart sB' DB' (Z.ι ≫ h)
      ⟨y, by rw [← SetLike.mem_coe, hZ]; exact mem_connectedComponent⟩) := by
  classical
  letI := P.addCommGroup
  haveI := P.free
  haveI := P.finite
  haveI := P.isNormal
  haveI hlft := P.lft
  haveI hqc := P.qc
  haveI hsep := P.sep
  haveI : IsLocallyNoetherian P.W :=
    LocallyOfFiniteType.isLocallyNoetherian (P.p ≫ pullback.snd h P.q ≫ P.q ≫ sB')
  haveI : CompactSpace P.W := QuasiCompact.compactSpace_of_compactSpace
    (P.p ≫ pullback.snd h P.q ≫ P.q ≫ sB')
  haveI : AlgebraicGeometry.IsNoetherian P.W := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace P.W := inferInstance
  obtain ⟨⟨U, hU, hUi, -⟩, -⟩ := exists_opens_connectedComponents_isIntegral_of_isNormal (X := P.W)
  set Wc : P.W.Opens := U (ConnectedComponents.mk P.w) with hWcdef
  have hWc : (Wc : Set P.W) = connectedComponent P.w := by
    rw [hWcdef, hU, connectedComponents_preimage_singleton]
  haveI : IsIntegral Wc := (hUi _).1
  haveI : Nonempty Wc := ⟨⟨P.w, by rw [← SetLike.mem_coe, hWc]; exact mem_connectedComponent⟩⟩
  set G : P.W ⟶ Y := P.p ≫ pullback.fst h P.q with hG
  have hGw : G.base P.w = y := P.fst_apply
  have hrange : Set.range (Wc.ι ≫ G) ⊆ Set.range Z.ι := by
    rintro _ ⟨a, rfl⟩
    rw [Scheme.Opens.range_ι, hZ]
    have hconn : _root_.IsPreconnected (G.base '' connectedComponent P.w) :=
      isPreconnected_connectedComponent.image _ G.base.hom.continuous.continuousOn
    have hsub := hconn.subset_connectedComponent (x := y) ⟨P.w, mem_connectedComponent, hGw⟩
    refine hsub ⟨a.1, ?_, rfl⟩
    rw [← hWc]; exact a.2
  let lZ : Wc.toScheme ⟶ Z := IsOpenImmersion.lift Z.ι (Wc.ι ≫ G) hrange
  have hlZ : lZ ≫ Z.ι = Wc.ι ≫ G := IsOpenImmersion.lift_fac _ _ hrange
  have hcond : lZ ≫ (Z.ι ≫ h) = (Wc.ι ≫ P.p ≫ pullback.snd h P.q) ≫ P.q := by
    rw [← Category.assoc, hlZ]
    simp only [hG, Category.assoc, pullback.condition]
  let p' : Wc.toScheme ⟶ pullback (Z.ι ≫ h) P.q :=
    pullback.lift lZ (Wc.ι ≫ P.p ≫ pullback.snd h P.q) hcond
  have hp'j : p' ≫ pullback.map (Z.ι ≫ h) P.q h P.q Z.ι (𝟙 _) (𝟙 _) (by simp) (by simp) =
      Wc.ι ≫ P.p := by
    refine pullback.hom_ext ?_ ?_ <;> simp [p', hlZ, hG]
  haveI hoj := isOpenImmersion_pullbackMap_fst Z.ι h P.q
  haveI hetp : Etale (p' ≫ pullback.map (Z.ι ≫ h) P.q h P.q Z.ι (𝟙 _) (𝟙 _) (by simp) (by simp)) := by
    rw [hp'j]
    haveI := P.etale_p
    infer_instance
  haveI : Etale p' := @etale_of_comp_isOpenImmersion _ _ _ p'
    (pullback.map (Z.ι ≫ h) P.q h P.q Z.ι (𝟙 _) (𝟙 _) (by simp) (by simp)) hoj hetp
  have hsnd : p' ≫ pullback.snd (Z.ι ≫ h) P.q = Wc.ι ≫ P.p ≫ pullback.snd h P.q := by
    simp [p']
  have hvar : AlgebraicGeometry.IsVariety k (p' ≫ pullback.snd (Z.ι ≫ h) P.q ≫ P.q ≫ sB') := by
    rw [← Category.assoc, hsnd]
    simp only [Category.assoc]
    refine (Mori.isVariety_iff k _).mpr ⟨inferInstance, ?_, ?_, ?_⟩
    · haveI : IsSeparated (P.p ≫ pullback.snd h P.q ≫ P.q ≫ sB') := hsep
      infer_instance
    · haveI : LocallyOfFiniteType (P.p ≫ pullback.snd h P.q ≫ P.q ≫ sB') := hlft
      infer_instance
    · haveI : QuasiCompact (P.p ≫ pullback.snd h P.q ≫ P.q ≫ sB') := hqc
      infer_instance
  haveI : Etale Wc.ι := inferInstance
  haveI := P.etale_c
  have hcs : (Wc.ι ≫ P.c) ≫ pullback.snd _ _ = Wc.ι ≫ P.p ≫ pullback.snd h P.q := by
    rw [Category.assoc, P.c_snd]
  refine ⟨{
    V := P.V, q := P.q, b' := P.b', n := P.n, z := P.z, i := P.i,
    isSNCChart := P.isSNCChart, N := P.N, addCommGroup := P.addCommGroup, free := P.free,
    finite := P.finite, σ := P.σ, isRationalPolyhedral := P.isRationalPolyhedral,
    salient := P.salient, φ := P.φ, mapsTo := P.mapsTo,
    isWeaklySemistable := P.isWeaklySemistable, W := Wc.toScheme, p := p', etale_p := inferInstance,
    w := ⟨P.w, by rw [← SetLike.mem_coe, hWc]; exact mem_connectedComponent⟩,
    fst_apply := ?_, snd_apply := ?_, isVariety := hvar, c := Wc.ι ≫ P.c,
    etale_c := inferInstance, c_snd := hcs.trans hsnd.symm }⟩
  · apply Subtype.ext
    show Z.ι.base ((p' ≫ pullback.fst (Z.ι ≫ h) P.q).base _) = y
    have e1 : p' ≫ pullback.fst (Z.ι ≫ h) P.q = lZ := pullback.lift_fst _ _ _
    rw [e1]
    have := congrArg (fun F : Wc.toScheme ⟶ Y => F.base
      (⟨P.w, by rw [← SetLike.mem_coe, hWc]; exact mem_connectedComponent⟩ : Wc)) hlZ
    exact this.trans hGw
  · show (p' ≫ pullback.snd (Z.ι ≫ h) P.q).base _ = P.b'
    rw [hsnd]
    exact P.snd_apply

end NPrechart

section Points

private lemma congrHom_hom_snd' {X Y Z : Scheme.{u}} {f₁ f₂ : X ⟶ Z} {g₁ g₂ : Y ⟶ Z}
    (h₁ : f₁ = f₂) (h₂ : g₁ = g₂) :
    (pullback.congrHom h₁ h₂).hom ≫ pullback.snd f₂ g₂ = pullback.snd f₁ g₁ := by
  subst h₁ h₂; simp

private lemma pullbackLeftPullbackSndIso_inv_snd' {W X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (g' : W ⟶ Y) :
    (pullbackLeftPullbackSndIso f g g').inv ≫ pullback.snd (pullback.snd f g) g' =
      pullback.snd f (g' ≫ g) := by
  rw [Iso.inv_comp_eq]
  exact (pullbackLeftPullbackSndIso_hom_snd f g g').symm

private lemma Opens_ι_appTop' {X : Scheme.{u}} (U : X.Opens) (s : Γ(X, ⊤)) :
    U.ι.appTop s = U.topIso.inv ((X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op) s) := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv]
  have : ∀ {a b c : (TopologicalSpace.Opens X)ᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) (s : X.presheaf.obj a),
      (X.presheaf.map g).hom ((X.presheaf.map f).hom s) = (X.presheaf.map (f ≫ g)).hom s := by
    intros; simp
  erw [this]
  rfl

private lemma isVariety_of_isAffine {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsAffine X] [IsIntegral X] [LocallyOfFiniteType s] :
    AlgebraicGeometry.IsVariety k s :=
  (Mori.isVariety_iff k s).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

private lemma subsingleton_primeSpectrum_pushout {A B C : CommRingCat.{u}} (f : A ⟶ B)
    (g : A ⟶ C) [IsIso f] (hC : IsField ↑C) : Subsingleton (PrimeSpectrum ↑(pushout f g)) := by
  haveI := pushout_inr_iso_of_left_iso f g
  let e : ↑C ≃+* ↑(pushout f g) := (asIso (pushout.inr f g)).commRingCatIsoToRingEquiv
  letI := hC.toField
  haveI : Subsingleton (PrimeSpectrum ↑C) := inferInstance
  exact (PrimeSpectrum.comap_injective_of_surjective e.toRingHom e.surjective).subsingleton

private lemma residueFieldMap_bijective_of_isClosed {k : Type u} [Field k] [IsAlgClosed k]
    {X B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (f : X ⟶ B) [LocallyOfFiniteType sB]
    [LocallyOfFiniteType (f ≫ sB)] (x : X) (hx : IsClosed ({x} : Set X)) :
    Function.Bijective (f.residueFieldMap x) := by
  obtain ⟨c1, -, c3⟩ := closedPoints_of_locallyOfFiniteType_field k
  have h1 := (c1 (f ≫ sB) x).1 hx
  have h2 : IsClosed ({f x} : Set B) := c3 (f ≫ sB) sB f rfl x hx
  have h3 := (c1 sB (f x)).1 h2
  rw [Scheme.residueFieldMap_comp] at h1
  have h1' : Function.Bijective (⇑(f.residueFieldMap x).hom ∘ ⇑(sB.residueFieldMap (f x)).hom) := h1
  have h3' : Function.Bijective ⇑(sB.residueFieldMap (f x)).hom := h3
  exact (Function.Bijective.of_comp_iff (⇑(f.residueFieldMap x).hom) h3').mp h1'

/-- Two points of `X ×_B B'` with the same images in `X` and `B'` coincide, when these images are
closed points whose residue fields are `k`. -/
private lemma pullback_point_unique {k : Type u} [Field k] [IsAlgClosed k]
    {X B B' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} (f : X ⟶ B) (g : B' ⟶ B)
    [LocallyOfFiniteType sB] [LocallyOfFiniteType (f ≫ sB)]
    (y₁ y₂ : (pullback f g : Scheme.{u})) (h₁ : (pullback.fst f g).base y₁ = (pullback.fst f g).base y₂)
    (h₂ : (pullback.snd f g).base y₁ = (pullback.snd f g).base y₂)
    (hx : IsClosed ({(pullback.fst f g).base y₁} : Set X)) : y₁ = y₂ := by
  have hcond : f.base ((pullback.fst f g).base y₁) = g.base ((pullback.snd f g).base y₁) := by
    have := congrArg (fun F => F.base y₁) (pullback.condition (f := f) (g := g))
    exact this
  let T : Scheme.Pullback.Triplet f g := ⟨(pullback.fst f g).base y₁, (pullback.snd f g).base y₁,
    f.base ((pullback.fst f g).base y₁), rfl, hcond.symm⟩
  have hbij := residueFieldMap_bijective_of_isClosed sB f _ hx
  haveI : IsIso (f.residueFieldMap T.x) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have hT : Subsingleton (PrimeSpectrum T.tensor) := by
    unfold Scheme.Pullback.Triplet.tensor
    exact subsingleton_primeSpectrum_pushout _ _ (Field.toIsField _)
  haveI : Subsingleton {t : (pullback f g : Scheme.{u}) //
      (pullback.fst f g).base t = T.x ∧ (pullback.snd f g).base t = T.y} :=
    (pullbackFiberEquivPrimeSpectrumTensor T).subsingleton
  have := Subsingleton.elim (⟨y₁, rfl, rfl⟩ : {t : (pullback f g : Scheme.{u}) //
      (pullback.fst f g).base t = T.x ∧ (pullback.snd f g).base t = T.y})
    ⟨y₂, h₁.symm, h₂.symm⟩
  exact congrArg Subtype.val this

end Points

set_option maxHeartbeats 4000000 in
/-- Every closed point of `X ×_B B'` has a normal ws prechart of `X ×_B B' ⟶ B'`. -/
private theorem exists_nprechart {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X B B' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sB' : B' ⟶ Spec (.of k)} {DB : Divisor B}
    {DB' : Divisor B'} (hB : IsSNCPair sB DB) (hB' : IsSNCPair sB' DB') {f : X ⟶ B}
    (hX : IsNormalVariety k (f ≫ sB)) (hf : IsWeaklySemistable sB DB f) (g : B' ⟶ B)
    (hg : g ≫ sB = sB') (hgD : g.base ⁻¹' (DB.supp : Set B) ⊆ (DB'.supp : Set B'))
    (x' : (pullback f g : Scheme.{u}))
    (hx' : IsClosed ({x'} : Set (pullback f g : Scheme.{u}))) :
    Nonempty (NPrechart sB' DB' (pullback.snd f g) x') := by
  classical
  haveI : PerfectField k := inferInstance
  have hXv : AlgebraicGeometry.IsVariety k (f ≫ sB) := hX.1
  have hBv : AlgebraicGeometry.IsVariety k sB := hB.isVariety
  have hB'v : AlgebraicGeometry.IsVariety k sB' := hB'.isVariety
  haveI := hBv.toLocallyOfFiniteType
  haveI := hBv.toIsSeparated
  haveI := hB'v.toLocallyOfFiniteType
  haveI := hXv.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sB
  haveI : LocallyOfFiniteType (pullback.snd f g ≫ sB') := inferInstance
  obtain ⟨c1, c2, c3⟩ := closedPoints_of_locallyOfFiniteType_field k
  -- the images of `x'`
  set x : X := (pullback.fst f g).base x' with hxdef
  set b' : B' := (pullback.snd f g).base x' with hb'def
  have hcond : f.base x = g.base b' := by
    have := congrArg (fun F => F.base x') (pullback.condition (f := f) (g := g))
    exact this
  have hxc : IsClosed ({x} : Set X) := by
    refine c3 (pullback.snd f g ≫ sB') (f ≫ sB) (pullback.fst f g) ?_ x' hx'
    rw [← hg, ← Category.assoc, pullback.condition, Category.assoc]
  have hb'c : IsClosed ({b'} : Set B') := c3 (pullback.snd f g ≫ sB') sB' (pullback.snd f g) rfl x' hx'
  -- the toroidal chart at `x`
  obtain ⟨c, hws⟩ := hf x hxc
  letI := c.addCommGroup
  haveI := c.free
  haveI := c.finite
  -- an snc chart of `(B', D_B')` at `b'`
  obtain ⟨V', q', bV', n', z', i', hq', hqo, -⟩ := hB'.exists_isSNCChart b' hb'c
  haveI := hq'.isAffine
  haveI := hq'.etale
  have hbV'c : IsClosed ({bV'} : Set V') := by
    have : ({bV'} : Set V') = q'.base ⁻¹' {b'} := by
      ext v
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h => h ▸ hq'.base_apply, fun h => q'.isOpenEmbedding.injective (h.trans hq'.base_apply.symm)⟩
    rw [this]
    exact hb'c.preimage q'.continuous
  haveI hlftq' := hq'.isVariety.toLocallyOfFiniteType
  -- the fibre product `V' ×_B V` and a neighbourhood `V''` of a closed point over `(bV', c.b')`
  haveI : Etale c.q := c.isSNCChart.etale
  set qq : V' ⟶ B := q' ≫ g with hqqdef
  have hqq' : qq.base bV' = c.q.base c.b' := by
    show g.base (q'.base bV') = _
    rw [hq'.base_apply, c.isSNCChart.base_apply]; exact hcond.symm
  obtain ⟨b₀, hb₀1, hb₀2⟩ := Scheme.Pullback.exists_preimage_pullback bV' c.b' hqq'
  haveI hsm' : Smooth (q' ≫ sB') := by
    have h1 := hq'.smooth
    have h2 : Smooth (𝔸(ULift.{u} (Fin n'); Spec (.of k)) ↘ Spec (.of k)) := inferInstance
    rw [← AffineSpace.homOfVector_over (q' ≫ sB') (fun j : ULift.{u} (Fin n') => z' j.down)]
    infer_instance
  haveI : IsNormal (Spec (.of k)) := isNormal_spec_of_isIntegrallyClosed k
  haveI : IsNormal V' := isNormal_of_smooth (q' ≫ sB')
  haveI : Etale (pullback.fst qq c.q) := inferInstance
  haveI : IsNormal (pullback qq c.q) := isNormal_of_etale (pullback.fst qq c.q)
  haveI : LocallyOfFiniteType (pullback.fst qq c.q ≫ q' ≫ sB') := inferInstance
  haveI : IsLocallyNoetherian (pullback qq c.q) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst qq c.q ≫ q' ≫ sB')
  have hb₀c : IsClosed ({b₀} : Set (pullback qq c.q : Scheme.{u})) := by
    refine isClosed_of_etale_of_isClosed_image (q' ≫ sB') (pullback.fst qq c.q) b₀ ?_
    rw [hb₀1]; exact hbV'c
  obtain ⟨V'', j, v'', hj, hV''aff, hV''int, hjv⟩ := exists_integral_affine_openImmersion b₀
  set π : V'' ⟶ V' := j ≫ pullback.fst qq c.q with hπ
  set r : V'' ⟶ c.V := j ≫ pullback.snd qq c.q with hr_def
  haveI : Etale π := inferInstance
  have hr : r ≫ c.q = (π ≫ q') ≫ g := by
    simp only [hπ, hr_def, Category.assoc, hqqdef]
    rw [← pullback.condition]
  have hπb : π.base v'' = bV' := by
    show (pullback.fst qq c.q).base (j.base v'') = _
    rw [hjv]; exact hb₀1
  have hrb : r.base v'' = c.b' := by
    show (pullback.snd qq c.q).base (j.base v'') = _
    rw [hjv]; exact hb₀2
  have hv''c : IsClosed ({v''} : Set V'') := by
    have : ({v''} : Set V'') = j.base ⁻¹' {b₀} := by
      ext v
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h => h ▸ hjv, fun h => j.isOpenEmbedding.injective (h.trans hjv.symm)⟩
    rw [this]
    exact hb₀c.preimage j.continuous
  haveI : LocallyOfFiniteType ((π ≫ q') ≫ sB') := inferInstance
  haveI := hV''aff
  haveI := hV''int
  have hvar'' : AlgebraicGeometry.IsVariety k ((π ≫ q') ≫ sB') :=
    isVariety_of_isAffine ((π ≫ q') ≫ sB')
  have hq'' := isSNCChart_comp_etale hq' π hvar'' v'' hπb
  obtain ⟨V₀, hV₀, hv₀, hmat, u, hu⟩ :=
    IsSNCChart.exists_appTop_eq_unit_mul_prod_pow hB' hgD c.isSNCChart hq'' hr hrb
  -- the affine open neighbourhood `V₀` of the closed point, as a normal affine variety
  haveI hV₀aff : IsAffine V₀.toScheme := hV₀
  haveI : Nonempty V₀ := ⟨⟨v'', hv₀⟩⟩
  haveI : IsNormal V'' := isNormal_of_etale j
  haveI : IsNormal V₀.toScheme := isNormal_of_etale V₀.ι
  haveI : IsIntegral V₀.toScheme := inferInstance
  set sV : V₀.toScheme ⟶ Spec (.of k) := V₀.ι ≫ π ≫ q' ≫ sB' with hsV
  haveI : LocallyOfFiniteType sV := inferInstance
  have hV : IsNormalVariety k sV := ⟨isVariety_of_isAffine sV, inferInstance⟩
  set v₀ : V₀.toScheme := ⟨v'', hv₀⟩ with hv₀def
  have hv₀c : IsClosed ({v₀} : Set V₀.toScheme) := by
    have : ({v₀} : Set V₀.toScheme) = V₀.ι.base ⁻¹' {v''} := by
      ext v
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h => h ▸ rfl, fun h => Subtype.ext h⟩
    rw [this]
    exact hv''c.preimage V₀.ι.continuous
  set z'₀ : Fin n' → Γ(V₀.toScheme, ⊤) := fun l => V₀.ι.appTop (π.appTop (z' l)) with hz'₀
  set ζ' : Fin c.n → Γ(V₀.toScheme, ⊤) := fun j => V₀.ι.appTop (r.appTop (c.z j)) with hζ'def
  let eT : Γ(V'', V₀) ≃+* Γ(V₀.toScheme, ⊤) := V₀.topIso.symm.commRingCatIsoToRingEquiv
  let u₀ : Fin c.n → Γ(V₀.toScheme, ⊤)ˣ := fun j => Units.map eT.toMonoidHom (u j)
  have hζ' : ∀ j, ζ' j = u₀ j * ∏ l, z'₀ l ^ hmat j l := by
    intro j
    have h1 := congrArg eT (hu j)
    simp only [map_mul, map_prod, map_pow] at h1
    simp only [ζ', z'₀, Opens_ι_appTop']
    exact h1
  obtain ⟨V₁, e, v₁, hV₁, hV₁aff, hV₁et, hv₁c, hev₁, θT, hθT⟩ := exists_twist_pushout (k := k)
    hws c.isRationalPolyhedral c.salient c.surjective c.mapsTo hmat sV hV v₀ hv₀c z'₀ ζ' u₀ hζ'
  -- the new snc chart on `V₁`
  haveI := hV₁aff
  haveI := hV₁et
  set ε : V₁ ⟶ V' := e ≫ V₀.ι ≫ π with hε
  haveI : Etale ε := inferInstance
  set q₁ : V₁ ⟶ B' := ε ≫ q' with hq₁
  have hvar₁ : AlgebraicGeometry.IsVariety k (q₁ ≫ sB') := hV₁.1
  have hεb : ε.base v₁ = bV' := by
    show π.base (V₀.ι.base (e.base v₁)) = bV'
    rw [hev₁]; exact hπb
  have hq₁chart := isSNCChart_comp_etale hq' ε hvar₁ v₁ hεb
  set z₁ : Fin n' → Γ(V₁, ⊤) := fun l => e.appTop (z'₀ l) with hz₁
  have hq₁chart' : IsSNCChart sB' DB' b' q₁ v₁ z₁ i' := hq₁chart
  -- the fibre product `W ×_V V₁`
  have hr' : r ≫ c.q = π ≫ q' ≫ g := by simpa only [Category.assoc] using hr
  set e₁ : V₁ ⟶ c.V := e ≫ V₀.ι ≫ r with he₁
  have hq₁e : q₁ ≫ g = e₁ ≫ c.q := by
    simp only [hq₁, hε, he₁, Category.assoc]
    rw [hr']
  obtain ⟨θP, hθPs, hθPf⟩ := exists_iso_pullback_pasting f g c.q q₁ e₁ hq₁e
  haveI := c.etale_p
  obtain ⟨p₂, hp₂e, hp₂s, hp₂f⟩ := exists_etale_pullback_transport c.p (pullback.snd f c.q)
    (c.p ≫ pullback.snd f c.q) rfl e₁ (pullback.snd (pullback.snd f g) q₁) _ θP hθPs hθPf
  have hpt : (c.p ≫ pullback.snd f c.q).base c.w = e₁.base v₁ := by
    rw [c.snd_apply]
    show c.b' = r.base (V₀.ι.base (e.base v₁))
    rw [hev₁]; exact hrb.symm
  obtain ⟨w₂, hw₂1, hw₂2⟩ := Scheme.Pullback.exists_preimage_pullback c.w v₁ hpt
  have hfst1 : (p₂ ≫ pullback.fst (pullback.snd f g) q₁ ≫ pullback.fst f g).base w₂ = x := by
    have h1 : p₂ ≫ pullback.fst (pullback.snd f g) q₁ ≫ pullback.fst f g =
        pullback.fst (c.p ≫ pullback.snd f c.q) e₁ ≫ c.p ≫ pullback.fst f c.q := by
      have := congrArg (· ≫ pullback.fst f c.q) hp₂f
      simpa using this
    rw [h1]
    show (c.p ≫ pullback.fst f c.q).base ((pullback.fst (c.p ≫ pullback.snd f c.q) e₁).base w₂) = x
    rw [hw₂1]; exact c.fst_apply
  have hsnd1 : (p₂ ≫ pullback.fst (pullback.snd f g) q₁ ≫ pullback.snd f g).base w₂ = b' := by
    have h1 : p₂ ≫ pullback.fst (pullback.snd f g) q₁ ≫ pullback.snd f g =
        pullback.snd (c.p ≫ pullback.snd f c.q) e₁ ≫ q₁ := by
      rw [pullback.condition, ← Category.assoc, hp₂s]
    rw [h1]
    show q₁.base ((pullback.snd (c.p ≫ pullback.snd f c.q) e₁).base w₂) = b'
    rw [hw₂2]
    show q'.base (π.base (V₀.ι.base (e.base v₁))) = b'
    rw [hev₁]
    show q'.base (π.base v'') = b'
    rw [hπb]; exact hq'.base_apply
  have hx'eq : (p₂ ≫ pullback.fst (pullback.snd f g) q₁).base w₂ = x' := by
    refine pullback_point_unique (sB := sB) f g _ x' hfst1 hsnd1 ?_
    show IsClosed ({(p₂ ≫ pullback.fst (pullback.snd f g) q₁ ≫ pullback.fst f g).base w₂} : Set X)
    rw [hfst1]; exact hxc
  -- the toric part: the chart of `W₂ ⟶ X_{σ_h} ×_{𝔸^{n'}} V₁`
  have hr'' : r ≫ c.q ≫ sB = π ≫ q' ≫ sB' := by
    have := congrArg (· ≫ sB) hr'
    simpa only [Category.assoc, hg] using this
  have hb : e ≫ sV = e₁ ≫ c.q ≫ sB := by
    rw [hsV, he₁]
    simp only [Category.assoc]
    rw [hr'']
  have hsV' : e ≫ sV = q₁ ≫ sB' := by
    rw [hsV, hq₁, hε]
    simp only [Category.assoc]
  have hzeq : e ≫ AffineSpace.homOfVector sV (fun j : ULift.{u} (Fin c.n) => ζ' j.down) =
      e₁ ≫ AffineSpace.homOfVector (c.q ≫ sB) (fun j : ULift.{u} (Fin c.n) => c.z j.down) := by
    rw [AffineSpace.comp_homOfVector, AffineSpace.comp_homOfVector, hb]
    rfl
  have hzU : AffineSpace.homOfVector (e ≫ sV)
      (fun l : ULift.{u} (Fin n') => e.appTop (z'₀ l.down)) =
      AffineSpace.homOfVector (q₁ ≫ sB') (fun l : ULift.{u} (Fin n') => z₁ l.down) := by
    rw [hsV']
  let Qiso := pullback.congrHom (f₁ := toricToAffine k
      (pushoutCone c.σ c.φ (fun j l => (hmat j l : ℤ)) : Set (ℝ ⊗[ℤ] pushoutDual c.φ
        (fun j l => (hmat j l : ℤ))))
      (LinearMap.snd ℤ c.N (Fin n' → ℤ) ∘ₗ (pushoutDual c.φ (fun j l => (hmat j l : ℤ))).subtype)
      (fun _ hu l => hu.2 ⟨l, rfl⟩)) rfl hzU.symm ≪≫ θT ≪≫ pullback.congrHom rfl hzeq ≪≫
    (pullbackLeftPullbackSndIso (toricToAffine k (c.σ : Set (ℝ ⊗[ℤ] c.N)) c.φ c.mapsTo)
      (AffineSpace.homOfVector (c.q ≫ sB) (fun j : ULift.{u} (Fin c.n) => c.z j.down)) e₁).symm
  have hQs : Qiso.hom ≫ pullback.snd (pullback.snd (toricToAffine k (c.σ : Set (ℝ ⊗[ℤ] c.N))
      c.φ c.mapsTo) (AffineSpace.homOfVector (c.q ≫ sB) (fun j : ULift.{u} (Fin c.n) => c.z j.down)))
      e₁ = pullback.snd _ _ := by
    simp only [Qiso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [pullbackLeftPullbackSndIso_inv_snd', congrHom_hom_snd', hθT, congrHom_hom_snd']
  haveI := c.etale_c
  obtain ⟨c₂, hc₂e, hc₂s, -⟩ := exists_etale_pullback_transport c.c
    (pullback.snd (toricToAffine k (c.σ : Set (ℝ ⊗[ℤ] c.N)) c.φ c.mapsTo)
      (AffineSpace.homOfVector (c.q ≫ sB) (fun j : ULift.{u} (Fin c.n) => c.z j.down)))
    (c.p ≫ pullback.snd f c.q) c.c_snd e₁ (pullback.snd _ _) (Qiso.hom ≫ pullback.fst _ _)
    Qiso hQs rfl
  -- the pushout cone
  haveI hNhfree : Module.Free ℤ (pushoutDual c.φ (fun j l => (hmat j l : ℤ))) := inferInstance
  haveI hNhfin : Module.Finite ℤ (pushoutDual c.φ (fun j l => (hmat j l : ℤ))) :=
    Module.Finite.of_injective (pushoutDual c.φ (fun j l => (hmat j l : ℤ))).subtype
      Subtype.val_injective
  obtain ⟨hσh, hσhs⟩ :=
    PointedCone.IsRationalPolyhedral.isRationalPolyhedral_pushoutCone_and_salient
      c.isRationalPolyhedral c.salient c.φ (fun j l => (hmat j l : ℤ))
  have hwsh := PointedCone.IsWeaklySemistable.pushoutCone (𝕜 := ℝ) hws c.isRationalPolyhedral
    c.salient (h := fun j l => (hmat j l : ℤ)) (fun j l => Int.natCast_nonneg _)
    (LinearMap.id : Module.Dual ℤ (pushoutDual c.φ (fun j l => (hmat j l : ℤ))) →ₗ[ℤ]
      Module.Dual ℤ (pushoutDual c.φ (fun j l => (hmat j l : ℤ))))
  -- normality of `W₂`
  haveI hnormXh : IsNormal (affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (pushoutDual c.φ (fun j l => (hmat j l : ℤ))) →ₗ[ℤ]
        Module.Dual ℤ (pushoutDual c.φ (fun j l => (hmat j l : ℤ))))
      (pushoutCone c.σ c.φ (fun j l => (hmat j l : ℤ)) :
        Set (ℝ ⊗[ℤ] pushoutDual c.φ (fun j l => (hmat j l : ℤ))))) :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k LinearMap.id hσh hσhs
  haveI hsmZ : Smooth (AffineSpace.homOfVector (q₁ ≫ sB') fun j : ULift.{u} (Fin n') => z₁ j.down) :=
    hq₁chart'.smooth
  haveI : Smooth (pullback.fst (toricToAffine k
      (pushoutCone c.σ c.φ (fun j l => (hmat j l : ℤ)) : Set (ℝ ⊗[ℤ] pushoutDual c.φ
        (fun j l => (hmat j l : ℤ))))
      (LinearMap.snd ℤ c.N (Fin n' → ℤ) ∘ₗ (pushoutDual c.φ (fun j l => (hmat j l : ℤ))).subtype)
      (fun _ hu l => hu.2 ⟨l, rfl⟩))
      (AffineSpace.homOfVector (q₁ ≫ sB') fun j : ULift.{u} (Fin n') => z₁ j.down)) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _).flip hsmZ
  haveI : IsNormal (pullback (toricToAffine k
      (pushoutCone c.σ c.φ (fun j l => (hmat j l : ℤ)) : Set (ℝ ⊗[ℤ] pushoutDual c.φ
        (fun j l => (hmat j l : ℤ))))
      (LinearMap.snd ℤ c.N (Fin n' → ℤ) ∘ₗ (pushoutDual c.φ (fun j l => (hmat j l : ℤ))).subtype)
      (fun _ hu l => hu.2 ⟨l, rfl⟩))
      (AffineSpace.homOfVector (q₁ ≫ sB') fun j : ULift.{u} (Fin n') => z₁ j.down)) :=
    isNormal_of_smooth (pullback.fst _ _)
  haveI hW₂n : IsNormal (pullback (c.p ≫ pullback.snd f c.q) e₁) := isNormal_of_etale c₂
  -- finiteness properties of `W₂`
  have hstr : p₂ ≫ pullback.snd (pullback.snd f g) q₁ ≫ q₁ ≫ sB' =
      pullback.snd (c.p ≫ pullback.snd f c.q) e₁ ≫ q₁ ≫ sB' := by
    rw [← Category.assoc, hp₂s]
  haveI hcvar : AlgebraicGeometry.IsVariety k (c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB) := c.isVariety
  haveI : LocallyOfFiniteType ((c.p ≫ pullback.snd f c.q) ≫ c.q ≫ sB) := by
    rw [Category.assoc]; exact hcvar.toLocallyOfFiniteType
  haveI : QuasiCompact ((c.p ≫ pullback.snd f c.q) ≫ c.q ≫ sB) := by
    rw [Category.assoc]; exact hcvar.toQuasiCompact
  haveI : IsSeparated ((c.p ≫ pullback.snd f c.q) ≫ c.q ≫ sB) := by
    rw [Category.assoc]; exact hcvar.toIsSeparated
  haveI hsepq : IsSeparated (c.q ≫ sB) := c.isSNCChart.isVariety.toIsSeparated
  haveI hqsq : QuasiSeparated (c.q ≫ sB) := IsSeparated.instQuasiSeparated (c.q ≫ sB)
  haveI : LocallyOfFiniteType (c.p ≫ pullback.snd f c.q) :=
    locallyOfFiniteType_of_comp (c.p ≫ pullback.snd f c.q) (c.q ≫ sB)
  haveI : QuasiCompact (c.p ≫ pullback.snd f c.q) :=
    QuasiCompact.of_comp (c.p ≫ pullback.snd f c.q) (c.q ≫ sB)
  haveI : IsSeparated (c.p ≫ pullback.snd f c.q) :=
    IsSeparated.of_comp (c.p ≫ pullback.snd f c.q) (c.q ≫ sB)
  haveI := hvar₁.toLocallyOfFiniteType
  haveI := hvar₁.toQuasiCompact
  haveI := hvar₁.toIsSeparated
  refine ⟨{
    V := V₁, q := q₁, b' := v₁, n := n', z := z₁, i := i', isSNCChart := hq₁chart',
    N := pushoutDual c.φ (fun j l => (hmat j l : ℤ)), addCommGroup := inferInstance,
    free := inferInstance, finite := inferInstance,
    σ := pushoutCone c.σ c.φ (fun j l => (hmat j l : ℤ)), isRationalPolyhedral := hσh,
    salient := hσhs,
    φ := LinearMap.snd ℤ c.N (Fin n' → ℤ) ∘ₗ (pushoutDual c.φ (fun j l => (hmat j l : ℤ))).subtype,
    mapsTo := fun _ hu l => hu.2 ⟨l, rfl⟩, isWeaklySemistable := hwsh,
    W := pullback (c.p ≫ pullback.snd f c.q) e₁, p := p₂, etale_p := hp₂e, w := w₂,
    fst_apply := hx'eq, snd_apply := ?_, isNormal := hW₂n,
    lft := ?_, qc := ?_, sep := ?_, c := c₂, etale_c := hc₂e, c_snd := hc₂s.trans hp₂s.symm }⟩
  · show (p₂ ≫ pullback.snd (pullback.snd f g) q₁).base w₂ = v₁
    rw [hp₂s]; exact hw₂2
  · show LocallyOfFiniteType (p₂ ≫ pullback.snd (pullback.snd f g) q₁ ≫ q₁ ≫ sB')
    rw [hstr]; infer_instance
  · show QuasiCompact (p₂ ≫ pullback.snd (pullback.snd f g) q₁ ≫ q₁ ≫ sB')
    rw [hstr]; infer_instance
  · show IsSeparated (p₂ ≫ pullback.snd (pullback.snd f g) q₁ ≫ q₁ ≫ sB')
    rw [hstr]; infer_instance

/-- **Base change of weakly semistable morphisms.** Let `(B, D_B)` and `(B', D_{B'})` be snc
pairs over an algebraically closed field of characteristic zero, `f : X ⟶ B` weakly semistable
over `(B, D_B)` with `X` a normal variety, and `g : B' ⟶ B` a morphism of `k`-varieties with
`g⁻¹(Supp D_B) ⊆ Supp D_{B'}`. Then every connected component `Z` of `X ×_B B'` is a normal
variety and `Z → X ×_B B' → B'` is weakly semistable over `(B', D_{B'})`. -/
@[mmp "thm_tsr_ws_base_change"]
public theorem IsWeaklySemistable.connectedComponent_pullback {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {X B B' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB' : B' ⟶ Spec (.of k)} {DB : Divisor B} {DB' : Divisor B'} (hB : IsSNCPair sB DB)
    (hB' : IsSNCPair sB' DB') {f : X ⟶ B} (hX : IsNormalVariety k (f ≫ sB))
    (hf : IsWeaklySemistable sB DB f) (g : B' ⟶ B) (hg : g ≫ sB = sB')
    (hgD : g.base ⁻¹' (DB.supp : Set B) ⊆ (DB'.supp : Set B'))
    (Z : (pullback f g).Opens) (hZ : ∃ z : (pullback f g : Scheme.{u}), (Z : Set (pullback f g : Scheme.{u})) =
      connectedComponent z) :
    IsNormalVariety k (Z.ι ≫ pullback.snd f g ≫ sB') ∧
      IsWeaklySemistable sB' DB' (Z.ι ≫ pullback.snd f g) := by
  classical
  have hXv : AlgebraicGeometry.IsVariety k (f ≫ sB) := hX.1
  have hBv : AlgebraicGeometry.IsVariety k sB := hB.isVariety
  have hB'v : AlgebraicGeometry.IsVariety k sB' := hB'.isVariety
  haveI := hBv.toLocallyOfFiniteType
  haveI := hBv.toIsSeparated
  haveI := hB'v.toLocallyOfFiniteType
  haveI := hB'v.toIsSeparated
  haveI := hB'v.toQuasiCompact
  haveI := hXv.toLocallyOfFiniteType
  haveI := hXv.toQuasiCompact
  haveI := hXv.toIsSeparated
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sB
  haveI : QuasiCompact f := QuasiCompact.of_comp f sB
  haveI : IsSeparated f := IsSeparated.of_comp f sB
  set s' : pullback f g ⟶ Spec (.of k) := pullback.snd f g ≫ sB' with hs'
  haveI : LocallyOfFiniteType s' := inferInstance
  haveI : QuasiCompact s' := inferInstance
  haveI : IsSeparated s' := inferInstance
  haveI : IsLocallyNoetherian (pullback f g) := LocallyOfFiniteType.isLocallyNoetherian s'
  haveI : CompactSpace (pullback f g : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace s'
  haveI : AlgebraicGeometry.IsNoetherian (pullback f g) := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace (pullback f g : Scheme.{u}) := inferInstance
  have hK : ∀ x' : (pullback f g : Scheme.{u}),
      IsClosed ({x'} : Set (pullback f g : Scheme.{u})) →
      Nonempty (NPrechart sB' DB' (pullback.snd f g) x') := fun x' hx' =>
    exists_nprechart hB hB' hX hf g hg hgD x' hx'
  have hnormal : IsNormal (pullback f g) := by
    refine isNormal_of_forall_exists_flat fun y => ?_
    obtain ⟨x, hxy, hxc⟩ := (closedPoints_of_locallyOfFiniteType_field k).2.1 s'
      (closure ({y} : Set (pullback f g : Scheme.{u}))) isClosed_closure ⟨y, subset_closure rfl⟩
    obtain ⟨P⟩ := hK x hxc
    haveI : Etale P.q := P.isSNCChart.etale
    haveI := P.etale_p
    haveI : Etale (P.p ≫ pullback.fst (pullback.snd f g) P.q) := inferInstance
    haveI : UniversallyOpen (P.p ≫ pullback.fst (pullback.snd f g) P.q) :=
      UniversallyOpen.of_flat _
    refine ⟨P.W, P.p ≫ pullback.fst (pullback.snd f g) P.q, inferInstance, P.isNormal, ?_⟩
    exact (specializes_iff_mem_closure.mpr hxy).mem_open
      (Scheme.Hom.isOpenMap (P.p ≫ pullback.fst (pullback.snd f g) P.q)).isOpen_range
      ⟨P.w, P.fst_apply⟩
  obtain ⟨z, hz⟩ := hZ
  obtain ⟨⟨U, hU, hUi, -⟩, -⟩ :=
    exists_opens_connectedComponents_isIntegral_of_isNormal (X := pullback f g)
  have hZU : Z = U (ConnectedComponents.mk z) := by
    apply SetLike.coe_injective
    rw [hz, hU, connectedComponents_preimage_singleton]
  haveI hZint : IsIntegral Z := hZU ▸ (hUi _).1
  haveI hZnorm : IsNormal Z := hZU ▸ (hUi _).2
  haveI : LocallyOfFiniteType (Z.ι ≫ s') := inferInstance
  haveI : IsSeparated (Z.ι ≫ s') := inferInstance
  haveI : QuasiCompact (Z.ι ≫ s') := inferInstance
  have hvar : AlgebraicGeometry.IsVariety k (Z.ι ≫ s') :=
    (Mori.isVariety_iff k _).mpr ⟨hZint, inferInstance, inferInstance, inferInstance⟩
  have hvar' : AlgebraicGeometry.IsVariety k ((Z.ι ≫ pullback.snd f g) ≫ sB') := hvar
  refine ⟨⟨hvar, hZnorm⟩, ?_⟩
  have hcrit := isWeaklySemistable_of_forall_weaklySemistablePrechart (sB := sB') (DB := DB')
    (f := Z.ι ≫ pullback.snd f g) hvar' ?_
  · exact hcrit.2.2
  · rintro ⟨x', hx'⟩ hxc
    have hcl : IsClosed ({x'} : Set (pullback f g : Scheme.{u})) :=
      (closedPoints_of_locallyOfFiniteType_field k).2.2 (Z.ι ≫ s') s' Z.ι rfl _ hxc
    obtain ⟨P⟩ := hK x' hcl
    have hZc : (Z : Set (pullback f g : Scheme.{u})) = connectedComponent x' := by
      rw [hz]
      exact connectedComponent_eq (by rw [← hz]; exact hx')
    exact P.exists_prechart Z hZc

end MMP
