module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_model_torific_toric_charts`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_model_torific_toric_charts` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_model_torific_toric_charts

universe u

open CategoryTheory AlgebraicGeometry




section Local


theorem appLE_restrict_apply {X Z : Scheme.{u}} (j : Z ⟶ X) (V : X.Opens) (D : Z.Opens)
    (e : D ≤ j ⁻¹ᵁ V) (x : Γ(X, ⊤)) :
    (j.appLE V D e).hom (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op x) =
      Z.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op (j.appTop x) := by
  have h := congrArg (fun f => f.hom x) (j.naturality (homOfLE (le_top : V ≤ ⊤)).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  simp only [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
  rw [h, ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp]
  rfl

theorem appTop_appTop_ΓSpecIso_inv {X : Scheme.{u}} {R0 Q : Type u} [CommRing R0]
    [CommRing Q] (b : X ⟶ Spec (.of R0)) (φ : R0 →+* Q) (j : Spec (.of Q) ⟶ X)
    (hj : j ≫ b = Spec.map (CommRingCat.ofHom φ)) (x : R0) :
    j.appTop (b.appTop ((Scheme.ΓSpecIso (.of R0)).inv x)) =
      (Scheme.ΓSpecIso (.of Q)).inv (φ x) := by
  have h1 : j.appTop (b.appTop ((Scheme.ΓSpecIso (.of R0)).inv x)) =
      (j ≫ b).appTop ((Scheme.ΓSpecIso (.of R0)).inv x) := rfl
  rw [h1, hj]
  have := congrArg (fun f => f.hom x) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))
  exact this.symm

/-- If `b^* r μ` divides all `b^* r ν` on `V`, and `φ (r μ) = u * φ (r l)` on an open chart
`Spec Q ⊆ X` through which `b` factors as `Spec φ`, then `u` is a unit at every point of the chart
lying in `V`. -/
theorem not_mem_of_forall_exists_mul
    {X : Scheme.{u}} {R0 Q : Type u} [CommRing R0] [CommRing Q] [IsDomain Q]
    {ι : Type*} (b : X ⟶ Spec (.of R0)) (r : ι → R0) (φ : R0 →+* Q)
    (j : Spec (.of Q) ⟶ X) [IsOpenImmersion j] (hj : j ≫ b = Spec.map (CommRingCat.ofHom φ))
    (V : X.Opens) (μ l : ι) (u : Q)
    (hμ : φ (r μ) = u * φ (r l)) (hne : φ (r l) ≠ 0)
    (hC : ∀ ν, ∃ c : Γ(X, V), X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
        (b.appTop ((Scheme.ΓSpecIso (.of R0)).inv (r ν))) =
        c * X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
        (b.appTop ((Scheme.ΓSpecIso (.of R0)).inv (r μ))))
    (z : PrimeSpectrum Q) (hz : j z ∈ V) : u ∉ z.asIdeal := by
  have hzD : z ∈ (j ⁻¹ᵁ V : (Spec (.of Q)).Opens) := hz
  haveI : Nonempty (j ⁻¹ᵁ V : (Spec (.of Q)).Opens) := ⟨⟨z, hzD⟩⟩
  have hψ : Function.Injective
      ((Spec (.of Q)).presheaf.map (homOfLE (le_top : (j ⁻¹ᵁ V : (Spec (.of Q)).Opens) ≤ ⊤)).op) :=
    map_injective_of_isIntegral (X := Spec (.of Q)) _
  haveI : IsDomain Γ(Spec (.of Q), (j ⁻¹ᵁ V : (Spec (.of Q)).Opens)) :=
    IsIntegral.component_integral _
  obtain ⟨c, hc⟩ := hC l
  have h1 := congrArg (j.appLE V (j ⁻¹ᵁ V) le_rfl).hom hc
  rw [map_mul, appLE_restrict_apply, appLE_restrict_apply,
    appTop_appTop_ΓSpecIso_inv b φ j hj, appTop_appTop_ΓSpecIso_inv b φ j hj, hμ] at h1
  have hmul : (Scheme.ΓSpecIso (.of Q)).inv (u * φ (r l)) =
      (Scheme.ΓSpecIso (.of Q)).inv u * (Scheme.ΓSpecIso (.of Q)).inv (φ (r l)) := by
    exact map_mul (Scheme.ΓSpecIso (.of Q)).inv.hom _ _
  rw [hmul] at h1
  set ψ := (Spec (.of Q)).presheaf.map (homOfLE (le_top : (j ⁻¹ᵁ V : (Spec (.of Q)).Opens) ≤ ⊤)).op
    with hψdef
  set ũ := (Scheme.ΓSpecIso (.of Q)).inv u
  set a := (Scheme.ΓSpecIso (.of Q)).inv (φ (r l))
  have hane : ψ a ≠ 0 := by
    intro h0
    refine hne ?_
    have : a = 0 := hψ (by rw [h0, map_zero])
    have hinj := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of Q)).inv).1
    exact hinj (this.trans (map_zero (Scheme.ΓSpecIso (.of Q)).inv.hom).symm)
  have hunit : IsUnit (ψ ũ) := by
    rw [map_mul] at h1
    have h2 : ψ a * 1 = ψ a * ((j.appLE V (j ⁻¹ᵁ V) le_rfl).hom c * ψ ũ) := by
      rw [mul_one]; linear_combination h1
    have h3 := (mul_left_cancel₀ hane h2).symm
    exact IsUnit.of_mul_eq_one ((j.appLE V (j ⁻¹ᵁ V) le_rfl).hom c) (by rw [mul_comm]; exact h3)
  have hgerm : IsUnit (((Spec (.of Q)).presheaf.germ ⊤ (z : Spec (.of Q))
      (show (z : Spec (.of Q)) ∈ (⊤ : (Spec (.of Q)).Opens) from trivial)).hom ũ) := by
    have : ((Spec (.of Q)).presheaf.germ ⊤ (z : Spec (.of Q))
        (show (z : Spec (.of Q)) ∈ (⊤ : (Spec (.of Q)).Opens) from trivial)).hom ũ =
        ((Spec (.of Q)).presheaf.germ _ (z : Spec (.of Q)) hzD).hom (ψ ũ) :=
      (TopCat.Presheaf.germ_res_apply (Spec (.of Q)).presheaf
        (homOfLE (le_top : (j ⁻¹ᵁ V : (Spec (.of Q)).Opens) ≤ ⊤)) z hzD ũ).symm
    rw [this]
    exact hunit.map _
  have hmem := (Scheme.mem_basicOpen (Spec (.of Q)) ũ (z : Spec (.of Q))
    (show (z : Spec (.of Q)) ∈ (⊤ : (Spec (.of Q)).Opens) from trivial)).2 hgerm
  have hb : (Spec (.of Q)).basicOpen ũ = PrimeSpectrum.basicOpen u :=
    basicOpen_eq_of_affine (R := .of Q) u
  have h5 := (congrArg (fun U : (Spec (.of Q)).Opens => (z : Spec (.of Q)) ∈ U) hb).mp hmem
  exact (PrimeSpectrum.mem_basicOpen u z).1 h5

/-- Conversely, if on the chart `Spec Q ⊆ X` the section `φ (r μ)` divides all `φ (r ν)`, then on
the image `j ''ᵁ ⊤` of the chart `b^* r μ` divides all `b^* r ν`. -/
theorem exists_mul_of_dvd_chart
    {X : Scheme.{u}} {R0 Q : Type u} [CommRing R0] [CommRing Q]
    {ι : Type*} (b : X ⟶ Spec (.of R0)) (r : ι → R0) (φ : R0 →+* Q)
    (j : Spec (.of Q) ⟶ X) [IsOpenImmersion j] (hj : j ≫ b = Spec.map (CommRingCat.ofHom φ))
    (μ : ι) (hdvd : ∀ ν, ∃ d : Q, φ (r ν) = d * φ (r μ)) (ν : ι) :
    ∃ c : Γ(X, j ''ᵁ ⊤), X.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op
        (b.appTop ((Scheme.ΓSpecIso (.of R0)).inv (r ν))) =
        c * X.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op
        (b.appTop ((Scheme.ΓSpecIso (.of R0)).inv (r μ))) := by
  obtain ⟨d, hd⟩ := hdvd ν
  let e := j.appIso ⊤
  refine ⟨e.inv ((Scheme.ΓSpecIso (.of Q)).inv d), ?_⟩
  have hinj := (ConcreteCategory.bijective_of_isIso e.hom).1
  apply hinj
  have key : ∀ x : R0, e.hom (X.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op
      (b.appTop ((Scheme.ΓSpecIso (.of R0)).inv x))) = (Scheme.ΓSpecIso (.of Q)).inv (φ x) := by
    intro x
    have h1 := Scheme.Hom.appIso_hom' j ⊤
    change (j.appIso ⊤).hom _ = _
    rw [h1, appLE_restrict_apply, appTop_appTop_ΓSpecIso_inv b φ j hj]
    rfl
  rw [map_mul, key, key, hd, map_mul]
  have : (e.hom) (e.inv ((Scheme.ΓSpecIso (.of Q)).inv d)) = (Scheme.ΓSpecIso (.of Q)).inv d :=
    e.inv_hom_id_apply _
  rw [this]

end Local

section Monoid

variable {P : Type u} [AddCommMonoid P] [IsAffineAddMonoid P] {ι : Type*} (p : ι → P)

/-- The submonoid `N_μ ⊆ Pᵍᵖ` generated by `P` and the differences `p_ν - p_μ`. -/
abbrev chartMonoid (μ : ι) : AddSubmonoid (Algebra.GrothendieckAddGroup P) :=
  AddSubmonoid.closure (Set.range (Algebra.GrothendieckAddGroup.of (M := P)) ∪
    Set.range fun ν ↦ Algebra.GrothendieckAddGroup.of (p ν) -
      Algebra.GrothendieckAddGroup.of (p μ))

theorem of_mem_chartMonoid (μ : ι) (q : P) :
    Algebra.GrothendieckAddGroup.of q ∈ chartMonoid p μ :=
  AddSubmonoid.subset_closure (Or.inl ⟨q, rfl⟩)

theorem sub_mem_chartMonoid (μ ν : ι) :
    Algebra.GrothendieckAddGroup.of (p ν) - Algebra.GrothendieckAddGroup.of (p μ) ∈
      chartMonoid p μ :=
  AddSubmonoid.subset_closure (Or.inr ⟨ν, rfl⟩)





lemma exists_of_coeff_mul_ne_zero_aux {k G : Type*} [CommRing k] [AddCommMonoid G]
    (a b : AddMonoidAlgebra k G) {x : G} (h : (a * b).coeff x ≠ 0) :
    ∃ y, a.coeff y ≠ 0 ∧ ∃ z, b.coeff z ≠ 0 ∧ y + z = x := by
  classical
  by_contra hcon
  push Not at hcon
  apply h
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun z hz => ?_
  have hy' : a.coeff y ≠ 0 := Finsupp.mem_support_iff.1 hy
  have hz' : b.coeff z ≠ 0 := Finsupp.mem_support_iff.1 hz
  exact if_neg (fun hyz => hcon y hy' z hz' hyz)

/-- A finite subset of `S ⊆ P` generating the same monoid ideal. -/
theorem exists_finset_forall_exists_add (S : Set P) :
    ∃ F : Finset P, (↑F ⊆ S) ∧ ∀ s ∈ S, ∃ f ∈ F, ∃ q, s = f + q := by
  classical
  haveI : Algebra.FiniteType ℚ (AddMonoidAlgebra ℚ P) := AddMonoidAlgebra.finiteType_of_fg ℚ P
  haveI : IsNoetherianRing (AddMonoidAlgebra ℚ P) :=
    Algebra.FiniteType.isNoetherianRing ℚ (AddMonoidAlgebra ℚ P)
  have hfg : (Ideal.span (AddMonoidAlgebra.of' ℚ P '' S)).FG := IsNoetherian.noetherian _
  obtain ⟨s', hs', hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  obtain ⟨F, hFS, rfl⟩ := Finset.subset_set_image_iff.1 hs'
  refine ⟨F, hFS, fun s hs => ?_⟩
  have hmem : AddMonoidAlgebra.of' ℚ P s ∈
      Submodule.span (AddMonoidAlgebra ℚ P) (↑(F.image (AddMonoidAlgebra.of' ℚ P)) :
        Set (AddMonoidAlgebra ℚ P)) := by
    rw [← hspan]; exact Ideal.subset_span ⟨s, hs, rfl⟩
  rw [Submodule.mem_span_finset] at hmem
  obtain ⟨c, -, hc⟩ := hmem
  have h1 : (∑ i ∈ F.image (AddMonoidAlgebra.of' ℚ P), c i • i).coeff s = 1 := by
    rw [hc]; simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.coeff_single]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply] at h1
  obtain ⟨g, hg, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (s := F.image (AddMonoidAlgebra.of' ℚ P)) (by rw [h1]; exact one_ne_zero)
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
  rw [smul_eq_mul] at hne
  obtain ⟨y, -, z, hz, hyz⟩ := exists_of_coeff_mul_ne_zero_aux _ _ hne
  rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.coeff_single] at hz
  have : z = f := by
    by_contra hzf
    exact hz (by simp [Finsupp.single_apply, hzf])
  subst this
  exact ⟨z, hf, y, by rw [← hyz]; exact add_comm _ _⟩




end Monoid

section Charts

variable {k : Type u} [Field k] {P : Type u} [AddCommMonoid P] [IsAffineAddMonoid P] {ι : Type*} (p : ι → P)

theorem of'_mul_of'_aux {M : Type*} [AddCommMonoid M] (x y : M) :
    AddMonoidAlgebra.of' k M x * AddMonoidAlgebra.of' k M y = AddMonoidAlgebra.of' k M (x + y) := by
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

theorem mapDomain_of'_aux {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (f : M →+ N)
    (x : M) : AddMonoidAlgebra.mapDomainRingHom k f (AddMonoidAlgebra.of' k M x) =
      AddMonoidAlgebra.of' k N (f x) := by
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single]

theorem mapDomainRingHom_injective_aux {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (f : M →+ N) (hf : Function.Injective f) :
    Function.Injective (AddMonoidAlgebra.mapDomainRingHom k f) := by
  intro a b hab
  refine AddMonoidAlgebra.ext ?_
  have := congrArg AddMonoidAlgebra.coeff hab
  simp only [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain] at this
  exact Finsupp.mapDomain_injective hf this

theorem ofP_injective : Function.Injective (Algebra.GrothendieckAddGroup.of (M := P)) :=
  Algebra.GrothendieckAddGroup.of_injective

theorem isDomain_of_hom {M : Type*} [AddCommMonoid M] (f : M →+ Algebra.GrothendieckAddGroup P)
    (hf : Function.Injective f) : IsDomain (AddMonoidAlgebra k M) :=
  Function.Injective.isDomain (AddMonoidAlgebra.mapDomainRingHom k f)
    (mapDomainRingHom_injective_aux f hf)

theorem mapDomain_mem_closure {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    (f : M →+ G) (C : Subring (AddMonoidAlgebra k G))
    (hk : ∀ r : k, algebraMap k (AddMonoidAlgebra k G) r ∈ C)
    (h : ∀ m : M, AddMonoidAlgebra.of' k G (f m) ∈ C) (x : AddMonoidAlgebra k M) :
    AddMonoidAlgebra.mapDomainRingHom k f x ∈ C := by
  refine AddMonoidAlgebra.induction_on (motive := fun x =>
    AddMonoidAlgebra.mapDomainRingHom k f x ∈ C) x ?_ ?_ ?_
  · intro m
    have : (AddMonoidAlgebra.of k M) (Multiplicative.ofAdd m) = AddMonoidAlgebra.of' k M m := rfl
    rw [this, mapDomain_of'_aux]
    exact h m
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro r x hx
    have : AddMonoidAlgebra.mapDomainRingHom k f (r • x) =
        r • AddMonoidAlgebra.mapDomainRingHom k f x :=
      map_smul (AddMonoidAlgebra.mapDomainAlgHom k k f) r x
    rw [this, Algebra.smul_def]
    exact mul_mem (hk r) hx

theorem of'_mem_closure_chartMonoid (μ : ι) :
    ∀ m ∈ chartMonoid p μ, AddMonoidAlgebra.of' k (Algebra.GrothendieckAddGroup P) m ∈
      Subring.closure (Set.range (AddMonoidAlgebra.mapDomainRingHom k
          (Algebra.GrothendieckAddGroup.of (M := P))) ∪
        Set.range fun ν => AddMonoidAlgebra.mapDomainRingHom k
          (Algebra.GrothendieckAddGroup.of (M := P)) (AddMonoidAlgebra.of' k P (p ν)) *
          AddMonoidAlgebra.of' k (Algebra.GrothendieckAddGroup P)
            (-(Algebra.GrothendieckAddGroup.of (p μ)))) := by
  intro m hm
  induction hm using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨q, rfl⟩ | ⟨ν, rfl⟩
    · refine Subring.subset_closure (Or.inl ⟨AddMonoidAlgebra.of' k P q, ?_⟩)
      exact mapDomain_of'_aux _ _
    · refine Subring.subset_closure (Or.inr ⟨ν, ?_⟩)
      beta_reduce
      rw [mapDomain_of'_aux, of'_mul_of'_aux, sub_eq_add_neg]
  | zero =>
    have : AddMonoidAlgebra.of' k (Algebra.GrothendieckAddGroup P) 0 = 1 := by
      simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
    rw [this]
    exact one_mem _
  | add x y _ _ hx hy =>
    rw [← of'_mul_of'_aux]
    exact mul_mem hx hy

/-- The inclusion `P ⊆ N_μ`. -/
def chartInc (μ : ι) : P →+ chartMonoid p μ :=
  (Algebra.GrothendieckAddGroup.of (M := P)).codRestrict (chartMonoid p μ)
    (of_mem_chartMonoid p μ)


theorem ofIdealTop_span_ne_bot [Nonempty ι] (hd : IsDomain (AddMonoidAlgebra k P)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.map
        (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv.hom
        (Ideal.span (Set.range fun ν => AddMonoidAlgebra.of' k P (p ν))))) ≠ ⊥ := by
  intro h
  obtain ⟨μ⟩ := ‹Nonempty ι›
  have h1 := congrArg (fun J : (Spec (CommRingCat.of (AddMonoidAlgebra k P))).IdealSheafData =>
    J.ideal ⟨⊤, isAffineOpen_top _⟩) h
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal] at h1
  rw [show (homOfLE (le_top (a := (⊤ : (Spec (CommRingCat.of (AddMonoidAlgebra k P))).Opens)))) =
    𝟙 _ from rfl, CategoryTheory.op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
    Ideal.map_id] at h1
  have h2 : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k P))).inv.hom
      (Ideal.span (Set.range fun ν => AddMonoidAlgebra.of' k P (p ν))) = ⊥ :=
    h1.trans (congrFun Scheme.IdealSheafData.ideal_bot _)
  have hinj : Function.Injective
      (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k P))).inv.hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  have h3 := (Ideal.map_eq_bot_iff_of_injective hinj).1 h2
  have hmem : AddMonoidAlgebra.of' k P (p μ) ∈
      Ideal.span (Set.range fun ν => AddMonoidAlgebra.of' k P (p ν)) :=
    Ideal.subset_span ⟨μ, rfl⟩
  rw [h3] at hmem
  have h4 : AddMonoidAlgebra.of' k P (p μ) = 0 := (Ideal.mem_bot).1 hmem
  rw [AddMonoidAlgebra.of'_apply] at h4
  simp at h4






end Charts

end Helpers_lem_tzn1_qt_model_torific_toric_charts
