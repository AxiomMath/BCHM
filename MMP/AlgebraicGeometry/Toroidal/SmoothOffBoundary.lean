module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Defs
public import MMP.AlgebraicGeometry.Toric.Boundary.TorusComplement
public import MMP.AlgebraicGeometry.Toric.TorusOpen
public import MMP.AlgebraicGeometry.Toric.Smooth.PolynomialLocalization
public import MMP.AlgebraicGeometry.Toroidal.Chart.ExistsSmoothChartAux

/-!
# Toroidal morphisms are smooth off the boundary

Let `k` be a field, `B` a `k`-scheme with structure morphism `sB : B → Spec k` and a divisor
`D_B`, `X` a scheme with a divisor `D_X`, and `f : X → B` a morphism which is toroidal with
respect to `(D_X, D_B)` (`IsToroidal`), with `X` locally of finite type over `k`. Then every point
of `X` outside `Supp D_X` lies in the smooth locus `X_sm` of `X` over `k` (`Mori.smoothLocus`).

At a closed point `x ∉ Supp D_X`, a toroidal chart (`ToroidalChart`) consists of an étale
neighbourhood `W → X` of `x`, an étale map `V → B` with smooth coordinates `V → 𝔸^n`, an affine
toric variety `X_σ`, and an étale map `c : W → X_σ ×_{𝔸^n} V` sending the base point `w` over `x`
outside `∂X_σ ×_{𝔸^n} V`, that is, into the open torus of `X_σ`, which is smooth over `k`. The map
`W → X_σ` is smooth (an étale map followed by a base change of the smooth coordinate map
`V → 𝔸^n`), so `W` is smooth at `w`, and since `W → X` is étale, `X` is smooth at `x`. The points
of `X ∖ Supp D_X` outside the (open) smooth locus form a locally closed subset of `X` containing
no closed point, hence are empty, `X` being Jacobson.

## Main results

* `IsToroidal.compl_supp_subset_smoothLocus`: `X ∖ Supp D_X ⊆ X_sm`.

## Implementation notes

* `X` is a `k`-scheme through `f ≫ sB`, and its smooth locus is that of `f ≫ sB`.
* Abramovich and Karu state the result for a normal variety `X` over `ℂ`, an snc pair
  `(B, D_B)`, a reduced divisor `D_X` and `f⁻¹(Supp D_B) ⊆ Supp D_X`. Here the base field is an
  arbitrary field `k`, and only that `X` is locally of finite type over `k` is kept: it is what
  makes closed points detect the smooth locus, the smoothness of the coordinate map `V → 𝔸^n`
  being part of each toroidal chart.
* The torus `Spec k[M]` is shown smooth over `k` directly, as the localization of a polynomial
  ring at the product of all variables, since the lattice of a toroidal chart lives in `Type`
  whereas `k` lives in an arbitrary universe.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

private theorem algebraSmooth_addMonoidAlgebra_dual {k : Type u} [Field k] {N : Type}
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] :
    Algebra.Smooth k (AddMonoidAlgebra k (Module.Dual ℤ N)) := by
  classical
  let u := Module.Free.chooseBasis ℤ N
  have key := isLocalization_away_prod_X_toricMonoid_hull_basis (k := k) (𝕜 := ℝ) u
    (∅ : Finset (Module.Free.ChooseBasisIndex ℤ N))
  set P := toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (_root_.PointedCone.hull ℝ ((fun i => (1 : ℝ) ⊗ₜ[ℤ] u i) ''
        ((∅ : Finset (Module.Free.ChooseBasisIndex ℤ N)) : Set _)) : Set (ℝ ⊗[ℤ] N)) with hPdef
  have hP : ∀ m, m ∈ P := by
    intro m
    show (1 : ℝ) ⊗ₜ[ℤ] m ∈ _root_.PointedCone.dual _ _
    rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
    simp
  let g : Module.Free.ChooseBasisIndex ℤ N → supportedSubalgebra k P := fun i ↦
      (⟨AddMonoidAlgebra.of' k (Module.Dual ℤ N) (u.dualBasis i), by
        classical
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        intro m hm
        obtain ⟨rfl, -⟩ : m = u.dualBasis i ∧ ¬(0 : k) = 1 := by
          simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
        exact hP _⟩ : supportedSubalgebra k P)
  letI : Algebra (MvPolynomial (Module.Free.ChooseBasisIndex ℤ N) k) (supportedSubalgebra k P) :=
    (MvPolynomial.aeval (R := k) g).toRingHom.toAlgebra
  have hloc : IsLocalization.Away
      (∏ i ∈ (∅ : Finset (Module.Free.ChooseBasisIndex ℤ N))ᶜ, MvPolynomial.X i :
        MvPolynomial (Module.Free.ChooseBasisIndex ℤ N) k) (supportedSubalgebra k P) := key
  haveI : IsScalarTower k (MvPolynomial (Module.Free.ChooseBasisIndex ℤ N) k)
      (supportedSubalgebra k P) :=
    IsScalarTower.of_algebraMap_eq (fun x => ((MvPolynomial.aeval (R := k) g).commutes x).symm)
  haveI : Algebra.Smooth (MvPolynomial (Module.Free.ChooseBasisIndex ℤ N) k)
      (supportedSubalgebra k P) :=
    Algebra.Smooth.of_isLocalization_Away
      (∏ i ∈ (∅ : Finset (Module.Free.ChooseBasisIndex ℤ N))ᶜ, MvPolynomial.X i :
        MvPolynomial (Module.Free.ChooseBasisIndex ℤ N) k)
  haveI : Algebra.Smooth k (supportedSubalgebra k P) :=
    Algebra.Smooth.comp k (MvPolynomial (Module.Free.ChooseBasisIndex ℤ N) k) _
  let e : supportedSubalgebra k P ≃ₐ[k] AddMonoidAlgebra k (Module.Dual ℤ N) :=
    AlgEquiv.ofBijective (Subalgebra.val _) ⟨Subtype.val_injective, fun z =>
      ⟨⟨z, by
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        exact fun m _ => hP m⟩, rfl⟩⟩
  exact Algebra.Smooth.of_equiv e

private lemma mem_smoothLocus_comp_of_smooth {S X Y : Scheme.{u}} (sX : X ⟶ S) (h : Y ⟶ X)
    [Smooth h] (y : Y) (hy : h.base y ∈ smoothLocus sX) : y ∈ smoothLocus (h ≫ sX) := by
  obtain ⟨V, hyV, hV⟩ := mem_smoothLocus_iff.1 hy
  refine mem_smoothLocus_iff.2 ⟨h ⁻¹ᵁ V, hyV, ?_⟩
  rw [← Category.assoc, ← Scheme.Hom.resLE_comp_ι h (le_refl (h ⁻¹ᵁ V)), Category.assoc]
  infer_instance

private lemma mem_smoothLocus_of_etale_pullback' {Xs A V W : Scheme.{u}}
    {k : Type u} [Field k]
    (sXs : Xs ⟶ Spec (.of k)) (pA : A ⟶ Spec (.of k)) (G : Xs ⟶ A) (hG : G ≫ pA = sXs)
    (z : V ⟶ A) [Smooth z] (sV : V ⟶ Spec (.of k)) (hz : z ≫ pA = sV)
    (cc : W ⟶ pullback G z) [Etale cc] (w : W)
    (hw : (cc ≫ pullback.fst G z).base w ∈ smoothLocus sXs) :
    w ∈ smoothLocus (cc ≫ pullback.snd G z ≫ sV) := by
  haveI : Smooth (cc ≫ pullback.fst G z) := inferInstance
  have h1 : (cc ≫ pullback.fst G z) ≫ sXs = cc ≫ pullback.snd G z ≫ sV := by
    rw [← hz, ← hG]
    simp only [Category.assoc]
    rw [pullback.condition_assoc]
  rw [← h1]
  exact mem_smoothLocus_comp_of_smooth sXs _ w hw

private theorem smooth_spec_addMonoidAlgebra_dual {k : Type u} [Field k] {N : Type}
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] :
    Smooth (Spec.map (CommRingCat.ofHom
      (algebraMap k (AddMonoidAlgebra k (Module.Dual ℤ N)))) :
      Spec (.of (AddMonoidAlgebra k (Module.Dual ℤ N))) ⟶ Spec (.of k)) := by
  haveI := algebraSmooth_addMonoidAlgebra_dual (k := k) (N := N)
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.2 inferInstance

private theorem toricMorphism_comp_structure {k : Type u} [Field k] {N N' : Type}
    [AddCommGroup N] [AddCommGroup N'] [Module.Free ℤ N] [Module.Finite ℤ N]
    [Module.Free ℤ N'] [Module.Finite ℤ N']
    (φ : N →ₗ[ℤ] N') {σ : Set (ℝ ⊗[ℤ] N)} {σ' : Set (ℝ ⊗[ℤ] N')}
    (hσ : Set.MapsTo (φ.baseChange ℝ) σ σ') :
    toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) hσ ≫
      Spec.map (CommRingCat.ofHom (algebraMap k
        (supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N' →ₗ[ℤ] Module.Dual ℤ N') σ')))) =
      Spec.map (CommRingCat.ofHom (algebraMap k
        (supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ)))) := by
  unfold toricMorphism
  exact MMP.ExistsSmoothToroidalChart.spec_map_algHom_comp_structure k _ _ _

attribute [local instance] ToroidalChart.addCommGroup ToroidalChart.free ToroidalChart.finite

set_option maxHeartbeats 1000000 in
/-- A point outside `Supp D_X` having a toroidal chart is a smooth point. -/
private theorem mem_smoothLocus_of_toroidalChart {k : Type u} [Field k] {X B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} {DX : Divisor X} {x : X}
    (c : ToroidalChart sB DB f DX x) (hx : x ∉ DX.supp) : x ∈ smoothLocus (f ≫ sB) := by
  classical
  have hw : (c.c ≫ pullback.fst _ _).base c.w ∉
      ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        c.σ).support : Set _) := by
    intro h
    have h' : c.w ∈ (c.c ≫ pullback.fst _ _).base ⁻¹'
      ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        c.σ).support : Set _) := h
    rw [← c.preimage_supp] at h'
    exact hx (c.fst_apply ▸ h')
  set ι : Spec (.of (AddMonoidAlgebra k (Module.Dual ℤ c.N))) ⟶
      affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (c.σ : Set (ℝ ⊗[ℤ] c.N)) :=
    Spec.map (CommRingCat.ofHom (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      (c.σ : Set (ℝ ⊗[ℤ] c.N)))).val.toRingHom) with hι
  have hrange := PointedCone.IsRationalPolyhedral.compl_range_eq_toricBoundary_support (k := k)
    (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) c.isRationalPolyhedral c.salient
  obtain ⟨m₀, hm₀, hm⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) c.isRationalPolyhedral c.salient
  have hray : ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N)) (v : c.N),
      PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) ρ c.σ →
      TensorProduct.mk ℤ ℝ c.N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] c.N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} →
        1 ≤ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) m₀ v :=
    fun ρ v hρ _ h => hm ρ hρ v h
  have hopen : IsOpenImmersion ι :=
    (PointedCone.IsRationalPolyhedral.isOpenImmersion_and_range_eq_basicOpen (k := k)
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) c.isRationalPolyhedral c.salient
      hm₀ hray).1
  have hrange' : (Set.range ι.base)ᶜ =
      ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        c.σ).support : Set _) := hrange
  have hmem : (c.c ≫ pullback.fst _ _).base c.w ∈ Set.range ι.base := by
    by_contra h
    exact hw ((Set.ext_iff.1 hrange' _).1 h)
  obtain ⟨s, hs⟩ := hmem
  set sXσ : affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      (c.σ : Set (ℝ ⊗[ℤ] c.N)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      (c.σ : Set (ℝ ⊗[ℤ] c.N)))))) with hsX
  have hιcomp : ι ≫ sXσ = Spec.map (CommRingCat.ofHom
      (algebraMap k (AddMonoidAlgebra k (Module.Dual ℤ c.N)))) :=
    MMP.ExistsSmoothToroidalChart.spec_map_algHom_comp_structure k _ _
      (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      (c.σ : Set (ℝ ⊗[ℤ] c.N)))).val
  haveI : Smooth (ι ≫ sXσ) := by
    rw [hιcomp]; exact smooth_spec_addMonoidAlgebra_dual
  haveI : IsOpenImmersion ι := hopen
  have hs_sm : s ∈ smoothLocus (ι ≫ sXσ) := mem_smoothLocus_iff.2 ⟨⊤, trivial, inferInstance⟩
  have ht : (c.c ≫ pullback.fst _ _).base c.w ∈ smoothLocus sXσ := by
    rw [← hs]
    exact MMP.ExistsSmoothToroidalChart.smoothLocus_base_of_mem_comp sXσ ι s hs_sm
  haveI := c.etale_c
  haveI := c.etale_p
  haveI := c.isSNCChart.etale
  haveI := c.isSNCChart.smooth
  have h3 : c.w ∈ smoothLocus (c.c ≫ pullback.snd _ _ ≫ (c.q ≫ sB)) := by
    refine mem_smoothLocus_of_etale_pullback' sXσ
      (𝔸(ULift.{u} (Fin c.n); Spec (.of k)) ↘ Spec (.of k)) _ ?_ _ (c.q ≫ sB) ?_ c.c c.w ht
    · simp only [Category.assoc, AffineSpace.homOfVector_over]
      exact toricMorphism_comp_structure c.φ c.mapsTo
    · exact AffineSpace.homOfVector_over _ _
  have h4 : c.w ∈ smoothLocus ((c.p ≫ pullback.fst f c.q) ≫ f ≫ sB) := by
    have e : (c.p ≫ pullback.fst f c.q) ≫ f ≫ sB = c.c ≫ pullback.snd _ _ ≫ (c.q ≫ sB) := by
      rw [← Category.assoc c.c, c.c_snd]
      simp only [Category.assoc]
      rw [pullback.condition_assoc]
    rw [e]; exact h3
  have h5 := MMP.ExistsSmoothToroidalChart.smoothLocus_base_of_mem_comp (f ≫ sB)
    (c.p ≫ pullback.fst f c.q) c.w h4
  rwa [c.fst_apply] at h5

/-- **Toroidal morphisms are smooth off the boundary.** If `X` is locally of finite type over
`k` and `f : X ⟶ B` is toroidal with respect to `(D_X, D_B)`, then `X ∖ Supp D_X` is contained in
the smooth locus of `X` over `k`. -/
@[mmp "lem_tsr_res2_boundary_complement_smooth"]
public theorem IsToroidal.compl_supp_subset_smoothLocus {k : Type u} [Field k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} {DX : Divisor X}
    [LocallyOfFiniteType (f ≫ sB)] (hf : IsToroidal sB DB f DX) :
    (DX.supp : Set X)ᶜ ⊆ (smoothLocus (f ≫ sB) : Set X) := by
  classical
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (f ≫ sB)
  intro x hx
  by_contra hxs
  have hZ : IsLocallyClosed (((DX.supp : Set X)ᶜ) ∩ ((smoothLocus (f ≫ sB) : Set X)ᶜ)) :=
    (DX.isClosed_supp.isOpen_compl.isLocallyClosed).inter
      ((smoothLocus (f ≫ sB)).isOpen.isClosed_compl.isLocallyClosed)
  have hne : (((DX.supp : Set X)ᶜ) ∩ ((smoothLocus (f ≫ sB) : Set X)ᶜ)).Nonempty :=
    ⟨x, hx, hxs⟩
  obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := nonempty_inter_closedPoints hne hZ
  obtain ⟨c⟩ := hf y hy3
  exact hy2 (mem_smoothLocus_of_toroidalChart c hy1)

end MMP
