module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ToroidalChart
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.IsoOffCentre
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothChart
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.UnitsFixBranches
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.FixedBranchesUnits
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.BranchesAux

/-!
# Fixed branches of the boundary of a cobordant blow-up

Let `k` be an algebraically closed field, let `(W, D_W, f)` be a log smooth scheme over a
`k`-scheme `B`, and let a group `k`-scheme `G` act on `W`. Let `J = K^{1/d}` be a centre on `W`
(`IsToroidalCentre`), for an ideal sheaf `K` on `W` and a positive integer `d`, and let
`σ : W' ⟶ W`, with exceptional coordinate `s`, be its cobordant blow-up (`IsCobordantBlowup`),
carrying the lifted action of `G × 𝔾ₘ` (`IsCobordantBlowup.exists_liftedAction`). Let `w' ∈ W'` be
a closed point and `t = (t₀, λ)` a `k`-point of `G × 𝔾ₘ` fixing `w'`, such that `w = σ(w')` is
closed and fixed by `t₀`, and the endomorphism `t₀^♯` of the henselization `𝒪^h_{W,w}` induced by
`t₀` maps every branch of `D_W` at `w` (`IdealSheafData.branches`) to itself. Then the endomorphism
`t^♯` of `𝒪^h_{W',w'}` induced by `t` maps every branch of the boundary
`D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red` at `w'` to itself.

The branches of the boundary at a point are cut out by the monomials `χ^q` of a toroidal chart
there, for `q` in its monoid `Q`. Off the centre, `σ` is a smooth projection and a chart of `W` at
`w` gives one of `W'` at `w'` with the same monomials; over the centre, the chart of `W'` given by
an adapted chart of `W` has monomials `σ^* χ^q` and `s`. In both cases `t^♯` multiplies each
monomial by a unit: `t₀^♯` does so on `𝒪^h_{W,w}` because it fixes the branches, equivariance of
`σ` transports it to `σ^* χ^q`, and `t^♯ s = λ⁻¹ s`. Hence `t^♯` fixes the branches of `D_{W'}`.

## Main results

* `IsCobordantBlowup.map_branches_of_map_branches`: if `t₀^♯` fixes the branches of `D_W` at
  `σ(w')`, then `t^♯` fixes the branches of `D_{W'}` at `w'`.

## Implementation notes

* The acting object is a group object `G` of `Over (Spec k)`, of which a split torus is a special
  case; the group structure makes `t₀^♯` and `t^♯` automorphisms. A `k`-point of `G × 𝔾ₘ` is a
  morphism `t : 𝟙_ ⟶ G ⊗ 𝔾ₘ`, its first component is `t₀ = t ≫ fst`, and a `k`-point `t` of a group
  object `M` acts on an `M`-object `X` by `lift (toUnit X ≫ t) (𝟙 X) ≫ ModObj.smul`.
* The lifted action of `G × 𝔾ₘ` on `W'` is any action `act'` for which `σ` is equivariant for the
  projection `G × 𝔾ₘ → G` and the pullback of `s` along the action morphism is `T⁻¹` times its
  pullback along the projection to `W'`, for the coordinate `T` of `𝔾ₘ`; these two properties
  determine it, and such an action exists by `IsCobordantBlowup.exists_liftedAction`. Neither
  `G`-stability of the centre `J` nor compatibility of the `G`-action with `D_W` is assumed.
* The endomorphisms `t₀^♯` and `t^♯` are quantified: every ring endomorphism of every henselization
  of `𝒪_{W,σ(w')}` extending the stalk map of `t₀` is assumed to fix the branches of `D_W`, and
  every ring endomorphism of every henselization of `𝒪_{W',w'}` extending the stalk map of `t` is
  shown to fix the branches of `D_{W'}`.
* Abramovich, Temkin and Włodarczyk work over `ℂ`; here `k` is any algebraically closed field.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u v

namespace MMP

section HenselizationAux

private theorem isLocalHom_of_comp_alg {R Rh : Type*} [CommRing R] [IsLocalRing R] [CommRing Rh]
    [IsLocalRing Rh] [Algebra R Rh]
    [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh] (ϑ : Rh →+* Rh) (τ : R →+* R)
    [IsLocalHom τ] (h : ϑ.comp (algebraMap R Rh) = (algebraMap R Rh).comp τ) : IsLocalHom ϑ := by
  haveI : IsLocalHom (algebraMap R Rh) :=
    IsLocalRing.IsHenselization.isLocalHom (L := IsLocalRing.ResidueField R)
  have e : IsLocalRing.maximalIdeal Rh =
      Ideal.map (algebraMap R Rh) (IsLocalRing.maximalIdeal R) :=
    (IsLocalRing.IsHenselization.map_maximalIdeal (R := R) (L := IsLocalRing.ResidueField R)
      (Rh := Rh)).symm
  have key : Ideal.map ϑ (IsLocalRing.maximalIdeal Rh) ≤ IsLocalRing.maximalIdeal Rh := by
    rw [e, Ideal.map_map, h, ← Ideal.map_map]
    exact Ideal.map_mono (IsLocalRing.map_maximalIdeal_le τ)
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  exact key (Ideal.mem_map_of_mem ϑ (show a ∈ IsLocalRing.maximalIdeal Rh from hna)) ha

private theorem hens_henselian (R : Type*) {Rh : Type*} [CommRing R] [IsLocalRing R] [CommRing Rh]
    [IsLocalRing Rh] [Algebra R Rh] [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh] :
    HenselianLocalRing Rh :=
  IsLocalRing.IsHenselization.henselian R (IsLocalRing.ResidueField R)

private theorem hens_isLocalHom (R : Type*) {Rh : Type*} [CommRing R] [IsLocalRing R]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh] :
    IsLocalHom (algebraMap R Rh) :=
  IsLocalRing.IsHenselization.isLocalHom (L := IsLocalRing.ResidueField R)

/-- Uniqueness in the universal property of the henselization. -/
private theorem hens_hom_ext {R T Rh : Type*} [CommRing R] [IsLocalRing R] [CommRing Rh]
    [IsLocalRing Rh] [Algebra R Rh] [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh]
    [CommRing T] [HenselianLocalRing T] (f₁ f₂ : Rh →+* T) [IsLocalHom f₁] [IsLocalHom f₂]
    (h : f₁.comp (algebraMap R Rh) = f₂.comp (algebraMap R Rh)) : f₁ = f₂ := by
  haveI : IsLocalHom (algebraMap R Rh) :=
    IsLocalRing.IsHenselization.isLocalHom (L := IsLocalRing.ResidueField R)
  letI : Algebra R T := (f₁.comp (algebraMap R Rh)).toAlgebra
  haveI : IsLocalHom (algebraMap R T) := inferInstanceAs (IsLocalHom (f₁.comp (algebraMap R Rh)))
  have hind := IsLocalRing.IsHenselization.ind_etale (R := R) (L := IsLocalRing.ResidueField R)
    (Rh := Rh)
  have hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap R Rh)) :=
    (IsLocalRing.IsHenselization.residueField_map_bijective (R := R) (Rh := Rh)).2
  let F₁ : Rh →ₐ[R] T := { f₁ with commutes' := fun _ => rfl }
  let F₂ : Rh →ₐ[R] T := { f₂ with commutes' := fun r => (RingHom.congr_fun h r).symm }
  have h1 := HenselianLocalRing.indEtaleAlgHom_unique hind hres F₁ ⟨fun a ha =>
    (inferInstance : IsLocalHom f₁).map_nonunit a ha⟩
  have h2 := HenselianLocalRing.indEtaleAlgHom_unique hind hres F₂ ⟨fun a ha =>
    (inferInstance : IsLocalHom f₂).map_nonunit a ha⟩
  ext x
  exact congrArg (fun F : Rh →ₐ[R] T => F x) (h1.trans h2.symm)

/-- Existence in the universal property of the henselization. -/
private theorem hens_hom_exists {R T Rh : Type*} [CommRing R] [IsLocalRing R] [CommRing Rh]
    [IsLocalRing Rh] [Algebra R Rh] [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh]
    [CommRing T] [HenselianLocalRing T] (ρ : R →+* T) [IsLocalHom ρ] :
    ∃ f : Rh →+* T, IsLocalHom f ∧ f.comp (algebraMap R Rh) = ρ := by
  haveI : IsLocalHom (algebraMap R Rh) :=
    IsLocalRing.IsHenselization.isLocalHom (L := IsLocalRing.ResidueField R)
  letI : Algebra R T := ρ.toAlgebra
  haveI : IsLocalHom (algebraMap R T) := inferInstanceAs (IsLocalHom ρ)
  have hind := IsLocalRing.IsHenselization.ind_etale (R := R) (L := IsLocalRing.ResidueField R)
    (Rh := Rh)
  have hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap R Rh)) :=
    (IsLocalRing.IsHenselization.residueField_map_bijective (R := R) (Rh := Rh)).2
  let F : Rh →ₐ[R] T := HenselianLocalRing.indEtaleAlgHom hind hres
  have hF : IsLocalHom F := HenselianLocalRing.isLocalHom_indEtaleAlgHom hind hres
  refine ⟨F.toRingHom, ⟨hF.map_nonunit⟩, ?_⟩
  ext r
  exact F.commutes r

/-- An endomorphism of a henselization lying over a bijective endomorphism of the base is
bijective. -/
private theorem hens_bijective {R Rh : Type*} [CommRing R] [IsLocalRing R] [CommRing Rh]
    [IsLocalRing Rh] [Algebra R Rh] [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh]
    (τ : R →+* R) (hτ : Function.Bijective τ) (ϑ : Rh →+* Rh)
    (h : ϑ.comp (algebraMap R Rh) = (algebraMap R Rh).comp τ) : Function.Bijective ϑ := by
  haveI : IsLocalHom (algebraMap R Rh) :=
    IsLocalRing.IsHenselization.isLocalHom (L := IsLocalRing.ResidueField R)
  haveI : HenselianLocalRing Rh :=
    IsLocalRing.IsHenselization.henselian R (IsLocalRing.ResidueField R)
  let e : R ≃+* R := RingEquiv.ofBijective τ hτ
  haveI hτl : IsLocalHom τ := ⟨fun a ha => (MulEquiv.isUnit_map (e : R ≃* R)).1 ha⟩
  haveI hϑl : IsLocalHom ϑ := isLocalHom_of_comp_alg ϑ τ h
  haveI : IsLocalHom (e.symm : R →+* R) :=
    ⟨fun a ha => (MulEquiv.isUnit_map (e.symm : R ≃* R)).1 ha⟩
  obtain ⟨ϑ', hϑ'l, hϑ'⟩ := hens_hom_exists (R := R) (T := Rh) (Rh := Rh)
    ((algebraMap R Rh).comp (e.symm : R →+* R))
  haveI := hϑ'l
  have hτe : τ = (e : R →+* R) := rfl
  have h1 : ϑ'.comp ϑ = RingHom.id Rh := by
    apply hens_hom_ext (R := R) (T := Rh) (Rh := Rh)
    rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, hϑ', RingHom.comp_assoc, hτe]
    ext x
    simp
  have h2 : ϑ.comp ϑ' = RingHom.id Rh := by
    apply hens_hom_ext (R := R) (T := Rh) (Rh := Rh)
    rw [RingHom.comp_assoc, hϑ', ← RingHom.comp_assoc, h, RingHom.comp_assoc, hτe]
    ext x
    simp
  exact ⟨Function.LeftInverse.injective (RingHom.congr_fun h1),
    Function.RightInverse.surjective (RingHom.congr_fun h2)⟩

end HenselizationAux

section PointAction

attribute [local instance] Hom.group

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {M X : C}

private theorem comp_smul_aux [MonObj M] [ModObj M X] {Z Z' : C} (h : Z ⟶ Z') (m : Z' ⟶ M)
    (x : Z' ⟶ X) : h ≫ (m • x) = (h ≫ m) • (h ≫ x) := by
  simp only [Hom.smul_def, ← Category.assoc, comp_lift]

private theorem pact_eq' [MonObj M] [ModObj M X] (t : 𝟙_ C ⟶ M) :
    lift (toUnit X ≫ t) (𝟙 X) ≫ ModObj.smul (M := M) (X := X) = (toUnit X ≫ t) • (𝟙 X) := by
  rw [Hom.smul_def]

private theorem pact_comp [GrpObj M] [ModObj M X] (t t' : 𝟙_ C ⟶ M) :
    (lift (toUnit X ≫ t) (𝟙 X) ≫ ModObj.smul (M := M) (X := X)) ≫
      (lift (toUnit X ≫ t') (𝟙 X) ≫ ModObj.smul (M := M) (X := X)) =
    lift (toUnit X ≫ (t' * t)) (𝟙 X) ≫ ModObj.smul (M := M) (X := X) := by
  rw [pact_eq', pact_eq', pact_eq', comp_smul_aux, MonObj.comp_mul, mul_smul]
  have e : (((toUnit X ≫ t) • (𝟙 X) : X ⟶ X)) ≫ toUnit X = toUnit X := toUnit_unique _ _
  have h1 : (((toUnit X ≫ t) • (𝟙 X) : X ⟶ X)) ≫ (toUnit X ≫ t') = toUnit X ≫ t' := by
    rw [← Category.assoc, e]
  rw [h1, Category.comp_id]

private theorem pact_one [GrpObj M] [ModObj M X] :
    lift (toUnit X ≫ (1 : 𝟙_ C ⟶ M)) (𝟙 X) ≫ ModObj.smul (M := M) (X := X) = 𝟙 X := by
  rw [pact_eq']
  have : (toUnit X ≫ (1 : 𝟙_ C ⟶ M)) = (1 : X ⟶ M) := MonObj.comp_one _
  rw [this, one_smul]

/-- The action of a `k`-point of a group object is an isomorphism. -/
private theorem isIso_pact [GrpObj M] [ModObj M X] (t : 𝟙_ C ⟶ M) :
    IsIso (lift (toUnit X ≫ t) (𝟙 X) ≫ ModObj.smul (M := M) (X := X)) :=
  ⟨⟨lift (toUnit X ≫ t⁻¹) (𝟙 X) ≫ ModObj.smul (M := M) (X := X),
    by rw [pact_comp, inv_mul_cancel, pact_one], by rw [pact_comp, mul_inv_cancel, pact_one]⟩⟩

end PointAction

section StalkAux

private theorem bijective_stalk_of_isIso {X : Scheme.{u}} (a : X ⟶ X) [IsIso a] (x : X)
    (h : a x = x) :
    Function.Bijective ((X.presheaf.stalkCongr (.of_eq h.symm)).hom ≫ a.stalkMap x).hom := by
  haveI : IsIso (a.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.1 inferInstance).2 x
  haveI : IsIso (X.presheaf.stalkCongr (.of_eq h.symm)).hom := inferInstance
  exact ConcreteCategory.bijective_of_isIso
    ((X.presheaf.stalkCongr (.of_eq h.symm)).hom ≫ a.stalkMap x)

private theorem stalkCongr_symm_hom {X : Scheme.{u}} {a b : X} (h : a = b) :
    (X.presheaf.stalkCongr (.of_eq h.symm)).hom = (X.presheaf.stalkCongr (.of_eq h)).inv := by
  subst h; rfl

private theorem stalk_equivariant {X Y : Scheme.{u}} (σ : X ⟶ Y) (a' : X ⟶ X) (a : Y ⟶ Y)
    (hc : a' ≫ σ = σ ≫ a) (x : X) (hx : a' x = x) (hy : a (σ x) = σ x) :
    (σ.stalkMap x).hom.comp ((Y.presheaf.stalkCongr (.of_eq hy.symm)).hom ≫ a.stalkMap (σ x)).hom =
      (((X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ a'.stalkMap x).hom).comp
        (σ.stalkMap x).hom := by
  ext t
  have := Helpers_lem_tzn1_qt_submanifold_branches.stalk_square a' σ σ a hc hx hy t
  simp only [RingHom.comp_apply, CommRingCat.hom_comp]
  rw [stalkCongr_symm_hom hx, stalkCongr_symm_hom hy]
  exact this.symm

private theorem stalkAct_germ {X : Scheme.{u}} (a : X ⟶ X) (x : X) (h : a x = x) (s : Γ(X, ⊤)) :
    ((X.presheaf.stalkCongr (.of_eq h.symm)).hom ≫ a.stalkMap x).hom
      (X.presheaf.germ ⊤ x trivial s) = X.presheaf.germ ⊤ x trivial (a.appTop s) := by
  have e : (X.presheaf.stalkCongr (.of_eq h.symm)).hom.hom (X.presheaf.germ ⊤ x trivial s) =
      X.presheaf.germ ⊤ (a x) trivial s := by
    simp only [TopCat.Presheaf.stalkCongr]
    exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [e]
  exact Scheme.Hom.germ_stalkMap_apply a ⊤ x trivial s

end StalkAux

section ChartAux

open CategoryTheory.Limits

/-- The base chart morphism `V ⟶ 𝔸^r`. -/
private noncomputable def baseChartMap_bf {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

/-- The structure morphism `𝔸^r ⟶ Spec k`. -/
private noncomputable abbrev affineSpaceToBase_bf {k : Type u} [Field k] (r : ℕ) :
    Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))

private theorem baseChartMap_comp_bf {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    baseChartMap_bf sB V u ≫ affineSpaceToBase_bf r = V.ι ≫ sB := by
  have h1 : (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) ≫
      CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop := by
    ext x
    simp [MvPolynomial.algebraMap_eq]
  dsimp only [baseChartMap_bf, affineSpaceToBase_bf]
  rw [Category.assoc]
  erw [← Spec.map_comp]
  erw [h1]
  rw [Spec.map_comp]
  exact (by
    intro X R s
    rw [← Scheme.toSpecΓ_naturality_assoc]
    simp : ∀ (X : Scheme.{u}) (R : CommRingCat.{u}) (s : X ⟶ Spec R),
      X.toSpecΓ ≫ Spec.map (s.appTop) ≫ Spec.map (Scheme.ΓSpecIso R).inv = s) _ _ _

private theorem locallyOfFiniteType_affineSpaceToBase_bf {k : Type u} [Field k] (r : ℕ) :
    LocallyOfFiniteType (affineSpaceToBase_bf.{u} (k := k) r) := by
  rw [affineSpaceToBase_bf, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

private theorem locallyOfFiniteType_ι_comp_bf {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V))
    {DB : Mori.Divisor B} {b : B}
    (hV : IsBaseChart sB DB b V u) : LocallyOfFiniteType (V.ι ≫ sB) := by
  haveI : Smooth (baseChartMap_bf sB V u) := hV.smooth
  rw [← baseChartMap_comp_bf sB V u]
  haveI h1 : LocallyOfFinitePresentation (baseChartMap_bf sB V u) := inferInstance
  haveI h1' : LocallyOfFiniteType (baseChartMap_bf sB V u) := inferInstance
  haveI h2 := locallyOfFiniteType_affineSpaceToBase_bf.{u} (k := k) r
  exact locallyOfFiniteType_comp _ _

/-- The domain `U` of a toroidal chart is locally of finite type over `k`. -/
private theorem ToroidalChartOverBase.lft_bf {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) :
    LocallyOfFiniteType ((c.φ ≫ f) ≫ sB) := by
  haveI := c.etale_ψ
  haveI := locallyOfFiniteType_ι_comp_bf sB c.V c.u c.isBaseChart
  haveI : AddMonoid.FG c.Q := inferInstance
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k c.θ))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    refine RingHom.FiniteType.of_comp_finiteType
      (f := algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) ?_
    have : (AddMonoidAlgebra.mapDomainRingHom k c.θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) =
        algebraMap k (AddMonoidAlgebra k c.Q) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k c.θ).comp_algebraMap
    show ((AddMonoidAlgebra.mapDomainRingHom k c.θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)))).FiniteType
    rw [this]
    exact RingHom.finiteType_algebraMap.2 (AddMonoidAlgebra.finiteType_of_fg k c.Q)
  have e := c.pr_comp_ψ
  rw [← e]
  simp only [Category.assoc]
  infer_instance

/-- The base chart morphism `V ⟶ 𝔸^r` of a toroidal chart. -/
private noncomputable abbrev chartUV {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) :
    c.V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
  c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
          Γ(c.V.toScheme, ⊤))

/-- The projection `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m ⟶ 𝔸_Q` of the model of a toroidal chart. -/
private noncomputable abbrev chartPrQ {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) :
    𝔸(ULift.{u} (Fin c.m); pullback (chartUV c)
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))) ⟶
        Spec (.of (AddMonoidAlgebra k c.Q)) :=
  (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (chartUV c)
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))

/-- The section `ψ^* χ^q` of a toroidal chart. -/
private noncomputable def chartMono {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (q : c.Q) : Γ(c.U, ⊤) :=
  (c.ψ ≫ chartPrQ c).appTop
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))

private theorem comp_appTop_aux {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z, ⊤)) :
    (f ≫ g).appTop x = f.appTop (g.appTop x) := by
  rw [Scheme.Hom.comp_appTop]; rfl

private theorem isLocalHom_of_bijective_aux {R S : Type*} [CommRing R] [CommRing S] (τ : R →+* S)
    (h : Function.Bijective τ) : IsLocalHom τ :=
  ⟨fun a ha => (MulEquiv.isUnit_map ((RingEquiv.ofBijective τ h : R ≃+* S) : R ≃* S)).1 ha⟩

private theorem stalkCongr_refl_inv_hom {X : Scheme.{u}} (a : X) :
    (X.presheaf.stalkCongr (.of_eq (rfl : a = a))).inv.hom = RingHom.id _ := by
  ext t
  simp [TopCat.Presheaf.stalkCongr]

/-- A morphism of schemes over `k`, locally of finite type, sends closed points to closed
points. -/
private theorem isClosed_image_aux {k : Type u} [Field k] {S S' : Scheme.{u}}
    (sS : S ⟶ Spec (.of k)) (sS' : S' ⟶ Spec (.of k)) [LocallyOfFiniteType sS]
    [LocallyOfFiniteType sS'] (h : S' ⟶ S) (hh : h ≫ sS = sS') (s' : S')
    (hs' : IsClosed ({s'} : Set S')) : IsClosed ({h s'} : Set S) := by
  have hc : LocallyOfFiniteType (h ≫ sS) := by
    rw [hh]
    infer_instance
  have : LocallyOfFiniteType h := @LocallyOfFiniteType.of_comp _ _ _ h sS hc
  have : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace sS
  exact h.closePoints_subset_preimage_closedPoints hs'

private theorem smooth_laurent_bf (k : Type u) [Field k] : Algebra.Smooth k k[T;T⁻¹] := by
  haveI : Algebra.Smooth k (MvPolynomial PUnit.{u+1} k) := inferInstance
  haveI : Algebra.Smooth k (Polynomial k) :=
    Algebra.Smooth.of_equiv (MvPolynomial.pUnitAlgEquiv k)
  haveI : IsLocalization.Away (Polynomial.X : Polynomial k) k[T;T⁻¹] := inferInstance
  haveI : Algebra.Smooth (Polynomial k) k[T;T⁻¹] :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial k)
  haveI : IsScalarTower k (Polynomial k) k[T;T⁻¹] := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    simp
  exact Algebra.Smooth.comp k (Polynomial k) k[T;T⁻¹]

private theorem smooth_spec_laurent_bf (k : Type u) [Field k] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) := by
  haveI := smooth_laurent_bf k
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact (RingHom.smooth_algebraMap (R := k) (S := k[T;T⁻¹])).2 this

end ChartAux

section Core

open CategoryTheory.Limits

variable {k : Type u} [Field k] [IsAlgClosed k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {D' : W'.IdealSheafData}

/-- The comparison of the monomials of a toroidal chart of `W'` with those of a toroidal chart of
`W`, over a closed point: if `t^♯` multiplies `s` by a unit, commutes with `σ^♯` and the induced
endomorphism of the branches of `D_W` is the identity, then `t^♯` fixes the branches of `D'`. -/
private theorem core_monomials {σ : W' ⟶ W} {s : Γ(W', ⊤)} {w₀ : W} {w₀' : W'}
    (c : ToroidalChartOverBase sB DB f DW w₀) (c'' : ToroidalChartOverBase sB DB (σ ≫ f) D' w₀')
    (p : c''.U ⟶ c.U) (hp : p ≫ c.φ = c''.φ ≫ σ)
    (hR : ∀ γ : c''.Q, ∃ (q : c.Q) (a b : ℕ),
      c''.φ.appTop s ^ a * chartMono c'' γ = p.appTop (chartMono c q) * c''.φ.appTop s ^ b)
    (hs0 : (∃ γ : c''.Q, chartMono c'' γ = c''.φ.appTop s) ∨ IsUnit (c''.φ.appTop s))
    (x'' : c''.U) (hx'' : IsClosed ({x''} : Set c''.U))
    {y : W} {w' : W'} (hxy : c.φ (p x'') = y) (hw' : c''.φ x'' = w')
    (τW : W.presheaf.stalk y →+* W.presheaf.stalk y) (hτW : Function.Bijective τW)
    (τ' : W'.presheaf.stalk w' →+* W'.presheaf.stalk w') (hτ' : Function.Bijective τ')
    (ρ : W.presheaf.stalk y →+* W'.presheaf.stalk w') [IsLocalHom ρ]
    (hcomm : ρ.comp τW = τ'.comp ρ)
    (hsq : ∀ t, (c''.φ.stalkMap x'').hom ((W'.presheaf.stalkCongr (.of_eq hw')).inv.hom (ρ t)) =
      (p.stalkMap x'').hom ((c.φ.stalkMap (p x'')).hom
        ((W.presheaf.stalkCongr (.of_eq hxy)).inv.hom t)))
    (v : W'.presheaf.stalk w') (hv : IsUnit v)
    (hsv : τ' (W'.presheaf.germ ⊤ w' trivial s) = v * W'.presheaf.germ ⊤ w' trivial s)
    (hbr : ∀ (Rh : Type u) [CommRing Rh] [IsLocalRing Rh] [Algebra (W.presheaf.stalk y) Rh]
      [IsLocalRing.IsHenselization (W.presheaf.stalk y)
        (IsLocalRing.ResidueField (W.presheaf.stalk y)) Rh]
      (g : Rh →+* Rh), g.comp (algebraMap (W.presheaf.stalk y) Rh) =
        (algebraMap (W.presheaf.stalk y) Rh).comp τW →
      ∀ 𝔭 ∈ IdealSheafData.branches DW y Rh, 𝔭.map g = 𝔭)
    (Rh' : Type v) [CommRing Rh'] [IsLocalRing Rh'] [Algebra (W'.presheaf.stalk w') Rh']
    [IsLocalRing.IsHenselization (W'.presheaf.stalk w')
      (IsLocalRing.ResidueField (W'.presheaf.stalk w')) Rh']
    (g' : Rh' →+* Rh')
    (hg' : g'.comp (algebraMap (W'.presheaf.stalk w') Rh') =
      (algebraMap (W'.presheaf.stalk w') Rh').comp τ') :
    ∀ 𝔭 ∈ IdealSheafData.branches D' w' Rh', 𝔭.map g' = 𝔭 := by
  subst hxy hw'
  haveI := c.etale_φ
  haveI := c''.etale_φ
  haveI := c.lft_bf
  haveI := c''.lft_bf
  have hcomp1 : p ≫ (c.φ ≫ f) ≫ sB = (c''.φ ≫ σ ≫ f) ≫ sB := by
    rw [← Category.assoc, ← Category.assoc, hp]
    simp only [Category.assoc]
  have hxc : IsClosed ({p x''} : Set c.U) :=
    isClosed_image_aux ((c.φ ≫ f) ≫ sB) ((c''.φ ≫ σ ≫ f) ≫ sB) p hcomp1 x'' hx''
  have hsq' : ∀ t, (c''.φ.stalkMap x'').hom (ρ t) =
      (p.stalkMap x'').hom ((c.φ.stalkMap (p x'')).hom t) := by
    intro t
    have := hsq t
    simp only [stalkCongr_refl_inv_hom, RingHom.id_apply] at this
    exact this
  obtain ⟨Rh, _, _, _, hRh⟩ :=
    IsLocalRing.exists_isHenselization_residueField (W.presheaf.stalk (c.φ (p x'')))
  obtain ⟨Hx, _, _, _, hHx⟩ :=
    IsLocalRing.exists_isHenselization_residueField (c.U.presheaf.stalk (p x''))
  obtain ⟨H'', _, _, _, hH''⟩ :=
    IsLocalRing.exists_isHenselization_residueField (c''.U.presheaf.stalk x'')
  haveI := hens_henselian (W.presheaf.stalk (c.φ (p x''))) (Rh := Rh)
  haveI := hens_henselian (c.U.presheaf.stalk (p x'')) (Rh := Hx)
  haveI := hens_henselian (c''.U.presheaf.stalk x'') (Rh := H'')
  haveI := hens_henselian (W'.presheaf.stalk (c''.φ x'')) (Rh := Rh')
  haveI := hens_isLocalHom (W.presheaf.stalk (c.φ (p x''))) (Rh := Rh)
  haveI := hens_isLocalHom (c.U.presheaf.stalk (p x'')) (Rh := Hx)
  haveI := hens_isLocalHom (c''.U.presheaf.stalk x'') (Rh := H'')
  haveI := hens_isLocalHom (W'.presheaf.stalk (c''.φ x'')) (Rh := Rh')
  haveI : IsLocalHom τW := isLocalHom_of_bijective_aux τW hτW
  haveI : IsLocalHom τ' := isLocalHom_of_bijective_aux τ' hτ'
  obtain ⟨gW, hgWl, hgW⟩ := hens_hom_exists (R := W.presheaf.stalk (c.φ (p x''))) (T := Hx)
    (Rh := Rh) ((algebraMap (c.U.presheaf.stalk (p x'')) Hx).comp (c.φ.stalkMap (p x'')).hom)
  obtain ⟨g'', hg''l, hg''⟩ := hens_hom_exists (R := W'.presheaf.stalk (c''.φ x'')) (T := H'')
    (Rh := Rh') ((algebraMap (c''.U.presheaf.stalk x'') H'').comp (c''.φ.stalkMap x'').hom)
  haveI := hgWl
  haveI := hg''l
  have hgWb : Function.Bijective gW :=
    bijective_of_isHenselization_of_etale ((c.φ ≫ f) ≫ sB) (f ≫ sB) c.φ (Category.assoc _ _ _).symm
      hxc Rh Hx gW hgW
  have hg''b : Function.Bijective g'' :=
    bijective_of_isHenselization_of_etale ((c''.φ ≫ σ ≫ f) ≫ sB) ((σ ≫ f) ≫ sB) c''.φ
      (Category.assoc _ _ _).symm hx'' Rh' H'' g'' hg''
  obtain ⟨ϑ₀, hϑ₀l, hϑ₀⟩ := hens_hom_exists (R := W.presheaf.stalk (c.φ (p x''))) (T := Rh)
    (Rh := Rh) ((algebraMap (W.presheaf.stalk (c.φ (p x''))) Rh).comp τW)
  haveI := hϑ₀l
  have hϑ₀b : Function.Bijective ϑ₀ := hens_bijective τW hτW ϑ₀ hϑ₀
  let ϑ₀e : Rh ≃+* Rh := RingEquiv.ofBijective ϑ₀ hϑ₀b
  have hfix : ∀ 𝔭 ∈ IdealSheafData.branches DW (c.φ (p x'')) Rh, Ideal.map ϑ₀e 𝔭 = 𝔭 :=
    fun 𝔭 h𝔭 => hbr Rh ϑ₀ hϑ₀ 𝔭 h𝔭
  have hassoc : ∀ (q : c.Q) (a : Rh), gW a = algebraMap (c.U.presheaf.stalk (p x'')) Hx
      (c.U.presheaf.germ ⊤ (p x'') trivial (chartMono c q)) → Associated a (ϑ₀ a) :=
    c.associated_apply_of_forall_map_eq_of_mem_branches hxc Rh Hx gW hgW ϑ₀e hfix
  obtain ⟨σh, hσhl, hσh⟩ := hens_hom_exists (R := W.presheaf.stalk (c.φ (p x''))) (T := Rh')
    (Rh := Rh) ((algebraMap (W'.presheaf.stalk (c''.φ x'')) Rh').comp ρ)
  obtain ⟨ph, hphl, hph⟩ := hens_hom_exists (R := c.U.presheaf.stalk (p x'')) (T := H'')
    (Rh := Hx) ((algebraMap (c''.U.presheaf.stalk x'') H'').comp (p.stalkMap x'').hom)
  haveI := hσhl
  haveI := hphl
  have sq1 : g''.comp σh = ph.comp gW := by
    apply hens_hom_ext (R := W.presheaf.stalk (c.φ (p x''))) (T := H'') (Rh := Rh)
    ext t
    have e1 := RingHom.congr_fun hσh t
    have e2 := RingHom.congr_fun hg'' (ρ t)
    have e3 := RingHom.congr_fun hgW t
    have e4 := RingHom.congr_fun hph ((c.φ.stalkMap (p x'')).hom t)
    simp only [RingHom.comp_apply] at e1 e2 e3 e4 ⊢
    rw [e1, e2, e3, e4, hsq']
  haveI : IsLocalHom g' := isLocalHom_of_comp_alg g' τ' hg'
  have sq2 : g'.comp σh = σh.comp ϑ₀ := by
    apply hens_hom_ext (R := W.presheaf.stalk (c.φ (p x''))) (T := Rh') (Rh := Rh)
    ext t
    have e1 := RingHom.congr_fun hσh t
    have e2 := RingHom.congr_fun hg' (ρ t)
    have e3 := RingHom.congr_fun hϑ₀ t
    have e4 := RingHom.congr_fun hσh (τW t)
    have e5 := RingHom.congr_fun hcomm t
    simp only [RingHom.comp_apply] at e1 e2 e3 e4 e5 ⊢
    rw [e1, e2, e3, e4, e5]
  obtain ⟨-, hD, -, hne⟩ :=
    c''.isNoetherianRing_and_isDomain_and_isIntegrallyClosed_and_ne_zero x'' Rh' H''
  haveI := hD
  obtain ⟨sg, hsg⟩ : ∃ sg, sg = W'.presheaf.germ ⊤ (c''.φ x'') trivial s := ⟨_, rfl⟩
  rw [← hsg] at hsv
  have hgσ : g'' (algebraMap _ Rh' sg) = algebraMap (c''.U.presheaf.stalk x'') H''
      (c''.U.presheaf.germ ⊤ x'' trivial (c''.φ.appTop s)) := by
    have := RingHom.congr_fun hg'' sg
    simp only [RingHom.comp_apply] at this
    rw [this, hsg]
    congr 1
    exact Scheme.Hom.germ_stalkMap_apply c''.φ ⊤ x'' trivial s
  have hσne : algebraMap _ Rh' sg ≠ 0 := by
    rcases hs0 with ⟨γ, hγ⟩ | hu
    · intro h0
      have h1 := hgσ
      rw [h0, map_zero, ← hγ] at h1
      exact hne γ h1.symm
    · intro h0
      have h1 : IsUnit (g'' (algebraMap _ Rh' sg)) := by
        rw [hgσ]
        exact (hu.map (c''.U.presheaf.germ ⊤ x'' trivial).hom).map _
      rw [h0, map_zero] at h1
      exact not_isUnit_zero h1
  have key : ∀ (γ : c''.Q) (y₁ : Rh'),
      g'' y₁ = algebraMap (c''.U.presheaf.stalk x'') H''
        (c''.U.presheaf.germ ⊤ x'' trivial (chartMono c'' γ)) → ∃ ε : Rh'ˣ, g' y₁ = ε * y₁ := by
    intro γ y₁ hy₁
    obtain ⟨q, a, b, hab⟩ := hR γ
    obtain ⟨yb, hyb⟩ := hgWb.2 (algebraMap (c.U.presheaf.stalk (p x'')) Hx
      (c.U.presheaf.germ ⊤ (p x'') trivial (chartMono c q)))
    obtain ⟨ε₀, hε₀⟩ := hassoc q yb hyb
    have hz : g'' (σh yb) = algebraMap (c''.U.presheaf.stalk x'') H''
        (c''.U.presheaf.germ ⊤ x'' trivial (p.appTop (chartMono c q))) := by
      rw [← RingHom.comp_apply, sq1, RingHom.comp_apply, hyb]
      have := RingHom.congr_fun hph (c.U.presheaf.germ ⊤ (p x'') trivial (chartMono c q))
      simp only [RingHom.comp_apply] at this
      rw [this]
      congr 1
      exact Scheme.Hom.germ_stalkMap_apply p ⊤ x'' trivial _
    have hE : (algebraMap _ Rh' sg) ^ a * y₁ = σh yb * (algebraMap _ Rh' sg) ^ b := by
      apply hg''b.1
      rw [map_mul, map_mul, map_pow, map_pow, hgσ, hy₁, hz]
      have := congrArg ((algebraMap (c''.U.presheaf.stalk x'') H'').comp
        (c''.U.presheaf.germ ⊤ x'' trivial).hom) hab
      simp only [map_mul, map_pow] at this
      exact this
    have hgs : g' (algebraMap _ Rh' sg) = algebraMap _ Rh' v * algebraMap _ Rh' sg := by
      have := RingHom.congr_fun hg' sg
      simp only [RingHom.comp_apply] at this
      rw [this, hsv, map_mul]
    have hgz : g' (σh yb) = σh yb * σh ε₀ := by
      have := RingHom.congr_fun sq2 yb
      simp only [RingHom.comp_apply] at this
      rw [this, ← hε₀, map_mul]
    obtain ⟨Uu, hUu⟩ := hv.map (algebraMap (W'.presheaf.stalk (c''.φ x'')) Rh')
    have hE' := congrArg g' hE
    rw [map_mul, map_mul, map_pow, map_pow, hgs, hgz, ← hUu] at hE'
    have hmain : (algebraMap _ Rh' sg) ^ a * ((Uu : Rh') ^ a * g' y₁) =
        (algebraMap _ Rh' sg) ^ a * (σh ε₀ * (Uu : Rh') ^ b * y₁) := by
      calc (algebraMap _ Rh' sg) ^ a * ((Uu : Rh') ^ a * g' y₁)
          = ((Uu : Rh') * algebraMap _ Rh' sg) ^ a * g' y₁ := by ring
        _ = σh yb * σh ε₀ * ((Uu : Rh') * algebraMap _ Rh' sg) ^ b := hE'
        _ = σh ε₀ * (Uu : Rh') ^ b * (σh yb * (algebraMap _ Rh' sg) ^ b) := by ring
        _ = σh ε₀ * (Uu : Rh') ^ b * ((algebraMap _ Rh' sg) ^ a * y₁) := by rw [hE]
        _ = _ := by ring
    have hmain' := mul_left_cancel₀ (pow_ne_zero a hσne) hmain
    have hinv : ((Uu⁻¹ ^ a : Rh'ˣ) : Rh') * (Uu : Rh') ^ a = 1 := by
      rw [Units.val_pow_eq_pow_val, ← mul_pow]
      simp
    refine ⟨(Uu⁻¹ ^ a) * Units.map (σh : Rh →* Rh') ε₀ * Uu ^ b, ?_⟩
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_coe]
    simp only [Units.val_pow_eq_pow_val] at hinv
    linear_combination (((Uu⁻¹ : Rh'ˣ) : Rh') ^ a) * hmain' - (g' y₁) * hinv
  exact c''.map_eq_self_of_mem_branches hx'' Rh' H'' g'' hg'' (RingEquiv.ofBijective g'
    (hens_bijective τ' hτ' g' hg')) (fun q y₁ hy₁ => key q y₁ hy₁)

end Core

section StageI

attribute [local instance] Hom.group

open CategoryTheory.Limits

variable {k : Type u} [Field k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {f : W ⟶ B} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
  (G : Over (Spec (.of k))) [GrpObj G] [ModObj G (Over.mk (f ≫ sB))]
  [act' : ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk ((σ ≫ f) ≫ sB))]

private theorem isIso_pact_W (t : 𝟙_ (Over (Spec (.of k))) ⟶
    G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) :
    IsIso (lift (toUnit (Over.mk (f ≫ sB)) ≫ t ≫ fst _ _) (𝟙 _) ≫
      ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left := by
  haveI := isIso_pact (M := G) (X := Over.mk (f ≫ sB))
    (t ≫ fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
  exact Functor.map_isIso (Over.forget (Spec (.of k)))
    (lift (toUnit (Over.mk (f ≫ sB)) ≫ t ≫ fst _ _) (𝟙 _) ≫
      ModObj.smul (M := G) (X := Over.mk (f ≫ sB)))

private theorem isIso_pact_W' (t : 𝟙_ (Over (Spec (.of k))) ⟶
    G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) :
    IsIso (lift (toUnit (Over.mk ((σ ≫ f) ≫ sB)) ≫ t) (𝟙 _) ≫ act'.smul).left := by
  haveI := isIso_pact (M := G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
    (X := Over.mk ((σ ≫ f) ≫ sB)) t
  exact Functor.map_isIso (Over.forget (Spec (.of k)))
    (lift (toUnit (Over.mk ((σ ≫ f) ≫ sB)) ≫ t) (𝟙 _) ≫ act'.smul)

private theorem pact_equivariant
    (hσt : act'.smul.left ≫ σ =
      ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
        Over.homMk (U := Over.mk ((σ ≫ f) ≫ sB)) (V := Over.mk (f ≫ sB)) σ) ≫
        ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left)
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) :
    (lift (toUnit (Over.mk ((σ ≫ f) ≫ sB)) ≫ t) (𝟙 _) ≫ act'.smul).left ≫ σ =
      σ ≫ (lift (toUnit (Over.mk (f ≫ sB)) ≫ t ≫ fst _ _) (𝟙 _) ≫
        ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left := by
  have e : lift (toUnit (Over.mk ((σ ≫ f) ≫ sB)) ≫ t) (𝟙 (Over.mk ((σ ≫ f) ≫ sB))) ≫
      (fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
        Over.homMk (U := Over.mk ((σ ≫ f) ≫ sB)) (V := Over.mk (f ≫ sB)) σ) =
      Over.homMk (U := Over.mk ((σ ≫ f) ≫ sB)) (V := Over.mk (f ≫ sB)) σ ≫
        lift (toUnit (Over.mk (f ≫ sB)) ≫ t ≫ fst _ _) (𝟙 (Over.mk (f ≫ sB))) := by
    rw [lift_map, comp_lift]
    congr 1
  calc (lift (toUnit (Over.mk ((σ ≫ f) ≫ sB)) ≫ t) (𝟙 (Over.mk ((σ ≫ f) ≫ sB))) ≫
        act'.smul).left ≫ σ
      = (lift (toUnit (Over.mk ((σ ≫ f) ≫ sB)) ≫ t) (𝟙 (Over.mk ((σ ≫ f) ≫ sB)))).left ≫
        (act'.smul.left ≫ σ) := Category.assoc _ _ _
    _ = (lift (toUnit (Over.mk ((σ ≫ f) ≫ sB)) ≫ t) (𝟙 (Over.mk ((σ ≫ f) ≫ sB)))).left ≫
        ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
          Over.homMk (U := Over.mk ((σ ≫ f) ≫ sB)) (V := Over.mk (f ≫ sB)) σ) ≫
          ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left := by rw [hσt]
    _ = (lift (toUnit (Over.mk ((σ ≫ f) ≫ sB)) ≫ t) (𝟙 (Over.mk ((σ ≫ f) ≫ sB))) ≫
        (fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
          Over.homMk (U := Over.mk ((σ ≫ f) ≫ sB)) (V := Over.mk (f ≫ sB)) σ) ≫
          ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left := rfl
    _ = ((Over.homMk (U := Over.mk ((σ ≫ f) ≫ sB)) (V := Over.mk (f ≫ sB)) σ ≫
        lift (toUnit (Over.mk (f ≫ sB)) ≫ t ≫ fst _ _) (𝟙 (Over.mk (f ≫ sB)))) ≫
          ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left := by
        rw [← Category.assoc, e]
    _ = _ := Category.assoc _ _ _

private theorem pact_s
    (hst : act'.smul.left.appTop s =
      (fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ ≫ f) ≫ sB))).left.appTop s)
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) :
    ∃ v : Γ(W', ⊤), IsUnit v ∧
      (lift (toUnit (Over.mk ((σ ≫ f) ≫ sB)) ≫ t) (𝟙 _) ≫ act'.smul).left.appTop s = v * s := by
  set P := lift (toUnit (Over.mk ((σ ≫ f) ≫ sB)) ≫ t) (𝟙 (Over.mk ((σ ≫ f) ≫ sB))) with hP
  refine ⟨P.left.appTop ((fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
    ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))), ?_, ?_⟩
  · exact IsUnit.map (P.left.appTop.hom) (IsUnit.map
      ((fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop.hom)
      (IsUnit.map ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom) (isUnit_T (-1))))
  · have h1 : (P ≫ act'.smul).left.appTop s = P.left.appTop (act'.smul.left.appTop s) := by
      rw [Over.comp_left, Scheme.Hom.comp_appTop]
      rfl
    rw [h1, hst, map_mul]
    congr 1
    have h2 : P.left.appTop ((snd _ (Over.mk ((σ ≫ f) ≫ sB))).left.appTop s) =
        (P ≫ snd _ (Over.mk ((σ ≫ f) ≫ sB))).left.appTop s := by
      rw [Over.comp_left, Scheme.Hom.comp_appTop]
      rfl
    rw [h2, hP, lift_snd]
    rfl

end StageI

set_option maxHeartbeats 4000000 in
/-- Let `σ : W' ⟶ W`, with exceptional coordinate `s`, be the cobordant blow-up of a log smooth
`B`-scheme `(W, D_W, f)` along a centre `K^{1/d}`, over an algebraically closed field `k`. Let a
group `k`-scheme `G` act on `W`, and let `act'` be an action of `G × 𝔾ₘ` on `W'` for which `σ` is
equivariant and which sends `s` to `λ⁻¹ s`. Let `w' ∈ W'` be a closed point and `t = (t₀, λ)` a
`k`-point of `G × 𝔾ₘ` fixing `w'`, such that `σ w'` is closed and fixed by `t₀`, and every
endomorphism `t₀^♯` of a henselization of `𝒪_{W, σ w'}` maps each branch of `D_W` at `σ w'` to
itself. Then every endomorphism `t^♯` of a henselization of `𝒪_{W', w'}` maps each branch of
`(σ⁻¹(D_W) ∪ V(s))_red` at `w'` to itself. -/
@[mmp "lem_tzn1_cb_blowup_branches_fixed"]
public theorem IsCobordantBlowup.map_branches_of_map_branches {k : Type u} [Field k]
    [IsAlgClosed k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (hW : IsLogSmoothOver sB DB f DW)
    (hK : IsToroidalCentre sB DB f DW K d)
    (G : Over (Spec (.of k))) [GrpObj G] [ModObj G (Over.mk (f ≫ sB))]
    [act' : ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk ((σ ≫ f) ≫ sB))]
    (hσt : act'.smul.left ≫ σ =
      ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
        Over.homMk (U := Over.mk ((σ ≫ f) ≫ sB)) (V := Over.mk (f ≫ sB)) σ) ≫
        ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left)
    (hst : act'.smul.left.appTop s =
      (fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ ≫ f) ≫ sB))).left.appTop s)
    {w' : W'} (hw' : IsClosed ({w'} : Set W'))
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
    (ht : (lift (toUnit (Over.mk ((σ ≫ f) ≫ sB)) ≫ t) (𝟙 _) ≫ act'.smul).left w' = w')
    (hw : IsClosed ({σ w'} : Set W))
    (ht₀ : (lift (toUnit (Over.mk (f ≫ sB)) ≫ t ≫ fst _ _) (𝟙 _) ≫
      ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left (σ w') = σ w')
    (hbr : ∀ (Rh : Type u) [CommRing Rh] [IsLocalRing Rh] [Algebra (W.presheaf.stalk (σ w')) Rh]
      [IsLocalRing.IsHenselization (W.presheaf.stalk (σ w'))
        (IsLocalRing.ResidueField (W.presheaf.stalk (σ w'))) Rh]
      (g : Rh →+* Rh),
      g.comp (algebraMap (W.presheaf.stalk (σ w')) Rh) =
        (algebraMap (W.presheaf.stalk (σ w')) Rh).comp
          ((W.presheaf.stalkCongr (.of_eq ht₀.symm)).hom ≫
            (lift (toUnit (Over.mk (f ≫ sB)) ≫ t ≫ fst _ _) (𝟙 _) ≫
              ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left.stalkMap (σ w')).hom →
      ∀ 𝔭 ∈ IdealSheafData.branches DW (σ w') Rh, 𝔭.map g = 𝔭)
    (Rh' : Type v) [CommRing Rh'] [IsLocalRing Rh'] [Algebra (W'.presheaf.stalk w') Rh']
    [IsLocalRing.IsHenselization (W'.presheaf.stalk w')
      (IsLocalRing.ResidueField (W'.presheaf.stalk w')) Rh']
    (g' : Rh' →+* Rh')
    (hg' : g'.comp (algebraMap (W'.presheaf.stalk w') Rh') =
      (algebraMap (W'.presheaf.stalk w') Rh').comp
        ((W'.presheaf.stalkCongr (.of_eq ht.symm)).hom ≫
          (lift (toUnit (Over.mk ((σ ≫ f) ≫ sB)) ≫ t) (𝟙 _) ≫
            act'.smul).left.stalkMap w').hom) :
    ∀ 𝔭 ∈ IdealSheafData.branches
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical w' Rh',
      𝔭.map g' = 𝔭 := by
  haveI hiso' := isIso_pact_W' (σ := σ) (f := f) (sB := sB) G t
  haveI hisoW := isIso_pact_W (f := f) (sB := sB) G t
  have hτ'b := bijective_stalk_of_isIso
    (lift (toUnit (Over.mk ((σ ≫ f) ≫ sB)) ≫ t) (𝟙 _) ≫ act'.smul).left w' ht
  have hτWb := bijective_stalk_of_isIso
    (lift (toUnit (Over.mk (f ≫ sB)) ≫ t ≫ fst _ _) (𝟙 _) ≫
      ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left (σ w') ht₀
  have hcomm := stalk_equivariant σ _ _ (pact_equivariant G hσt t) w' ht ht₀
  obtain ⟨vv, hvu, hvs⟩ := pact_s G hst t
  have hsv : ((W'.presheaf.stalkCongr (.of_eq ht.symm)).hom ≫
      (lift (toUnit (Over.mk ((σ ≫ f) ≫ sB)) ≫ t) (𝟙 _) ≫ act'.smul).left.stalkMap w').hom
        (W'.presheaf.germ ⊤ w' trivial s) =
      W'.presheaf.germ ⊤ w' trivial vv * W'.presheaf.germ ⊤ w' trivial s := by
    rw [stalkAct_germ _ w' ht s, hvs, map_mul]
  have common : ∀ {w₀ : W} {w₀' : W'}
      (c : ToroidalChartOverBase sB DB f DW w₀)
      (c'' : ToroidalChartOverBase sB DB (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical w₀')
      (p : c''.U ⟶ c.U) (hp : p ≫ c.φ = c''.φ ≫ σ)
      (hR : ∀ γ : c''.Q, ∃ (q : c.Q) (a b : ℕ),
        c''.φ.appTop s ^ a * chartMono c'' γ = p.appTop (chartMono c q) * c''.φ.appTop s ^ b)
      (hs0 : (∃ γ : c''.Q, chartMono c'' γ = c''.φ.appTop s) ∨ IsUnit (c''.φ.appTop s))
      (x'' : c''.U) (hx'' : IsClosed ({x''} : Set c''.U))
      (hxy : c.φ (p x'') = σ w') (hw'x : c''.φ x'' = w'),
      ∀ 𝔭 ∈ IdealSheafData.branches
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical w' Rh',
      𝔭.map g' = 𝔭 := by
    intro w₀ w₀' c c'' p hp hR hs0 x'' hx'' hxy hw'x
    exact core_monomials c c'' p hp hR hs0 x'' hx'' hxy hw'x _ hτWb _ hτ'b (σ.stalkMap w').hom
      hcomm (fun t' => Helpers_lem_tzn1_qt_submanifold_branches.stalk_square c''.φ σ p c.φ
        hp.symm hw'x hxy t') _ (hvu.map _) hsv hbr Rh' g' hg'
  by_cases hsup : σ w' ∈ K.support
  · obtain ⟨c, n, -, r, q, -, hJ⟩ := hK.exists_adapted _ hsup
    obtain ⟨ι₀, hι₀, μ, ψ', -, -, -, -, -, hbase, hinj, hnu, hetφ, hsub, hsubV, hetψ, hpr,
      hcomap, hf1, -, -⟩ := hσ.exists_toroidalChart hK.pos c n q hJ
    haveI := (isToricAddMonoid_modelMonoid c.Q q d).1
    have hfst := (isToricAddMonoid_modelMonoid c.Q q d).2.2
    have hmem : w' ∈ σ.base ⁻¹' Set.range c.φ.base := c.mem_range
    let c'' : ToroidalChartOverBase sB DB (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical w' :=
      @ToroidalChartOverBase.mk _ _ _ _ sB DB (σ ≫ f) _ w' c.V c.r c.u
        (hbase w' hmem) (modelMonoid c.Q q d) _ _ (ι₀.comp c.θ) hinj hnu c.m
        (CategoryTheory.Limits.pullback σ c.φ) (CategoryTheory.Limits.pullback.fst σ c.φ) hetφ
        (hsub hmem) hsubV ψ' hetψ hpr hcomap
    haveI := c''.lft_bf
    obtain ⟨z0, hz0⟩ := c''.mem_range
    obtain ⟨z, hz, hzw⟩ :=
      Helpers_lem_tzn1_qt_submanifold_branches.exists_isClosed_singleton_over
        ((c''.φ ≫ σ ≫ f) ≫ sB) c''.φ hw' z0 hz0
    have hcond : σ (CategoryTheory.Limits.pullback.fst σ c.φ z) =
        c.φ (CategoryTheory.Limits.pullback.snd σ c.φ z) :=
      congrArg (fun F => F.base z) (CategoryTheory.Limits.pullback.condition (f := σ) (g := c.φ))
    refine common c c'' (CategoryTheory.Limits.pullback.snd σ c.φ)
      CategoryTheory.Limits.pullback.condition.symm ?_ ?_ z hz ?_ hzw
    · intro γ
      obtain ⟨p, hp⟩ := hfst γ.1 γ.2
      refine ⟨p, (γ : Algebra.GrothendieckAddGroup c.Q × ℤ).2.toNat,
        (-(γ : Algebra.GrothendieckAddGroup c.Q × ℤ).2).toNat, ?_⟩
      exact hf1 γ p hp
    · have hγ₀ : ((0 : Algebra.GrothendieckAddGroup c.Q), (-1 : ℤ)) ∈ modelMonoid c.Q q d :=
        (show ∃ m : ℕ, m ≠ 0 ∧ m • ((0 : Algebra.GrothendieckAddGroup c.Q), (-1 : ℤ)) ∈
          AddSubmonoid.closure _ from ⟨1, one_ne_zero, by
            rw [one_smul]
            exact AddSubmonoid.subset_closure (Or.inl (Or.inr rfl))⟩)
      refine Or.inl ⟨⟨(0, -1), hγ₀⟩, ?_⟩
      have h := hf1 ⟨(0, -1), hγ₀⟩ 0 (by simp)
      have h0 : ∀ (X : Scheme.{u}) (g : X ⟶ Spec (.of (AddMonoidAlgebra k c.Q))),
          g.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
            (AddMonoidAlgebra.single (0 : c.Q) (1 : k))) = 1 := by
        intro X g
        rw [← AddMonoidAlgebra.one_def, map_one, map_one]
      have h2 : c''.φ.appTop s ^ 0 * chartMono c'' ⟨(0, -1), hγ₀⟩ =
          1 * c''.φ.appTop s ^ 1 := by
        clear common hbr hg' hsv hcomm hτWb hτ'b hvs hst hσt hiso' hisoW hJ
        simp only [h0, map_one] at h
        exact h
      rw [pow_zero, one_mul, one_mul, pow_one] at h2
      exact h2
    · exact (hcond.symm.trans (congrArg σ hzw))
  · obtain ⟨e, he1, hu, -, hb⟩ := hσ.exists_iso_pullback_off_support hK.pos DW
    set Wo : W.Opens := K.support.compl with hWo
    have hwo : w' ∈ σ ⁻¹ᵁ Wo := hsup
    have hsunit : IsUnit ((σ ⁻¹ᵁ Wo).ι.appTop s) := IsUnit.of_mul_eq_one _ hu
    haveI : Smooth (CategoryTheory.Limits.pullback.fst (Wo.ι ≫ f ≫ sB)
        (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
        (smooth_spec_laurent_bf k)
    haveI hgsm : Smooth ((σ ⁻¹ᵁ Wo).ι ≫ σ) := by
      rw [← morphismRestrict_ι, ← he1]
      infer_instance
    let c := (hW.nonempty_toroidalChartOverBase (((σ ⁻¹ᵁ Wo).ι ≫ σ).base ⟨w', hwo⟩)).some
    obtain ⟨n, U'', ψ'', hetψ'', hetφ'', hmem'', hrange'', hpr'', hbd'', hprQ, -, -⟩ :=
      ToroidalChartOverBase.exists_chart_of_smooth ((σ ⁻¹ᵁ Wo).ι ≫ σ) ⟨w', hwo⟩ c
    haveI := hetφ''
    let c'' : ToroidalChartOverBase sB DB (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical w' :=
      @ToroidalChartOverBase.mk _ _ _ _ sB DB (σ ≫ f) _ w' c.V c.r c.u c.isBaseChart c.Q _ _ c.θ
        c.injective_gp c.not_isAddUnit (c.m + n) U''.toScheme
        ((U''.ι ≫ CategoryTheory.Limits.pullback.snd c.φ ((σ ⁻¹ᵁ Wo).ι ≫ σ)) ≫ (σ ⁻¹ᵁ Wo).ι)
        inferInstance
        (by
          obtain ⟨u, hu⟩ := hmem''
          exact ⟨u, by
            show (σ ⁻¹ᵁ Wo).ι.base ((U''.ι ≫ CategoryTheory.Limits.pullback.snd c.φ
              ((σ ⁻¹ᵁ Wo).ι ≫ σ)).base u) = w'
            rw [hu]; rfl⟩)
        (by simpa only [Category.assoc] using hrange'')
        ψ'' hetψ''
        (by simpa only [Category.assoc] using hpr'')
        (by
          rw [Scheme.IdealSheafData.comap_comp, hb]
          exact hbd'')
    haveI := c''.lft_bf
    obtain ⟨z0, hz0⟩ := c''.mem_range
    obtain ⟨z, hz, hzw⟩ :=
      Helpers_lem_tzn1_qt_submanifold_branches.exists_isClosed_singleton_over
        ((c''.φ ≫ σ ≫ f) ≫ sB) c''.φ hw' z0 hz0
    have hp : (U''.ι ≫ CategoryTheory.Limits.pullback.fst c.φ ((σ ⁻¹ᵁ Wo).ι ≫ σ)) ≫ c.φ =
        c''.φ ≫ σ := by
      show _ = ((U''.ι ≫ CategoryTheory.Limits.pullback.snd c.φ ((σ ⁻¹ᵁ Wo).ι ≫ σ)) ≫
        (σ ⁻¹ᵁ Wo).ι) ≫ σ
      rw [Category.assoc, CategoryTheory.Limits.pullback.condition]
      simp only [Category.assoc]
    refine common c c'' (U''.ι ≫ CategoryTheory.Limits.pullback.fst c.φ ((σ ⁻¹ᵁ Wo).ι ≫ σ)) hp
      ?_ ?_ z hz ?_ hzw
    · intro γ
      refine ⟨γ, 0, 0, ?_⟩
      rw [pow_zero, one_mul, mul_one]
      show (ψ'' ≫ chartPrQ c'').appTop _ = _
      rw [hprQ, comp_appTop_aux, comp_appTop_aux]
      rfl
    · exact Or.inr (by
        show IsUnit (((U''.ι ≫ CategoryTheory.Limits.pullback.snd c.φ ((σ ⁻¹ᵁ Wo).ι ≫ σ)) ≫
          (σ ⁻¹ᵁ Wo).ι).appTop s)
        rw [comp_appTop_aux]
        exact hsunit.map _)
    · exact (congrArg (fun F => F.base z) hp).trans (congrArg σ hzw)

end MMP
