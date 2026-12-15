module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.ChartwiseToric.Defs
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Toric.Smooth.SmoothOfSmoothCone
public import MMP.AlgebraicGeometry.Toroidal.Chart.ExistsSmoothChartAux

/-!
# Chartwise toric morphisms have smooth sources

Let `k` be a field, let `B`, `Y` and `X` be schemes with morphisms `sB : B ⟶ Spec k`,
`f : Y ⟶ B` and `ρ : X ⟶ Y`, and let `D_B`, `D_Y` be divisors on `B` and `Y`. If `ρ` is
chartwise toric over `(f, D_Y, D_B)` (`IsChartwiseToric`), then `X` is smooth over `k`. At a closed
point `x ∈ X`, a chart of `ρ` provides an open subscheme `O` of a base change of `X` that is
isomorphic to a fibre product `X_τ ×_{X_σ} W` of affine toric varieties `X_τ → X_σ` with an étale
`X_σ`-scheme `W`, where the cone `τ` is smooth. Hence `O` is smooth over the smooth toric variety
`X_τ`, and the projection `O → X` is étale with `x` in its image, so `X` is smooth at `x`. The
non-smooth locus is closed and has no closed point, hence is empty.

## Main results

* `IsChartwiseToric.smooth`: if `ρ` is chartwise toric, then the structure morphism
  `X ⟶ Spec k`, given by `ρ ≫ f ≫ sB`, is smooth.

## Implementation notes

* "`X` is smooth" is stated as Mathlib's `AlgebraicGeometry.Smooth` of the structure morphism
  `ρ ≫ f ≫ sB : X ⟶ Spec k`. Since smoothness is local on the source, this is equivalent to the
  smooth locus `Mori.smoothLocus (ρ ≫ f ≫ sB)` being all of `X` (`Mori.IsSmoothScheme`).
* The standing assumptions of [Abramovich–Karu] — `(B, D_B)` an snc pair, `X` and `Y` normal
  varieties, `D_Y` reduced — are not needed. Only `X` locally of finite type over `k` is used: it
  makes every nonempty closed subset of `X` contain a closed point. Some such hypothesis is
  necessary, since a scheme without closed points is vacuously chartwise toric. The field `k` is
  arbitrary.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

section Aux

/-- A toric morphism commutes with the structure morphisms to `Spec k`. -/
private theorem toricMorphism_comp_structure {R : Type*} {N N' : Type*} {M M' : Type}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (k : Type u) [CommRing k] (A : Type*) [CommSemiring A] [PartialOrder A] [IsOrderedRing A]
    [Algebra R A] {p : M →ₗ[R] N →ₗ[R] R} {p' : M' →ₗ[R] N' →ₗ[R] R} (φ : N →ₗ[R] N')
    (ψ : M' →ₗ[R] M) (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u)) {σ : Set (A ⊗[R] N)}
    {σ' : Set (A ⊗[R] N')} (hσ : Set.MapsTo (φ.baseChange A) σ σ') :
    toricMorphism k A (p := p) (p' := p') φ ψ hφψ hσ ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k (toricMonoid A p' σ')))) =
      Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k (toricMonoid A p σ)))) := by
  unfold toricMorphism
  exact MMP.ExistsSmoothToroidalChart.spec_map_algHom_comp_structure k _ _ _

/-- A scheme locally of finite type over a field whose closed points all lie in the smooth locus
is smooth: the complement of the smooth locus is closed and has no closed point. -/
private theorem smooth_of_closedPoints_mem_smoothLocus {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (h : ∀ x : X, IsClosed ({x} : Set X) → x ∈ smoothLocus s) : Smooth s := by
  haveI : LocallyOfFinitePresentation s :=
    instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType s
  rw [← isSmoothScheme_iff]
  by_contra hne
  have hZ : IsClosed ((smoothLocus s : Set X)ᶜ) := (smoothLocus s).isOpen.isClosed_compl
  have hZne : ((smoothLocus s : Set X)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    intro h'
    exact hne (TopologicalSpace.Opens.ext (h'.trans TopologicalSpace.Opens.coe_top.symm))
  obtain ⟨x, hxZ, hxcl⟩ := (closedPoints_of_locallyOfFiniteType_field k).2.1 s _ hZ hZne
  exact hxZ (h x hxcl)

/-- Smoothness of `X` over `k` at a point `x̃` of `X ×_Y W`, when `X ×_Y W ≅ X' ×_S W` over `W`,
`W ⟶ S` is smooth, `W ⟶ Y` is étale, and `x̃` maps into the image of an open immersion from a
`k`-smooth `T` over `S`. -/
private theorem fst_mem_smoothLocus_of_iso_pullback {k : Type u} [Field k]
    {X Y W S X' T : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (ρ : X ⟶ Y) (g : W ⟶ Y) [Etale g]
    (ρ' : X' ⟶ S) (h : W ⟶ S) [Smooth h]
    (θ : pullback ρ g ≅ pullback ρ' h) (hθ : θ.hom ≫ pullback.snd _ _ = pullback.snd _ _)
    (sS : S ⟶ Spec (.of k))
    (hsX : pullback.fst ρ g ≫ sX = pullback.snd ρ g ≫ h ≫ sS)
    (ι : T ⟶ X') [IsOpenImmersion ι] (sT : T ⟶ Spec (.of k)) [Smooth sT]
    (hι : ι ≫ ρ' ≫ sS = sT) (x : ↥(pullback ρ g))
    (hx : (θ.hom ≫ pullback.fst ρ' h).base x ∈ Set.range ι.base) :
    (pullback.fst ρ g).base x ∈ smoothLocus sX := by
  obtain ⟨t, ht⟩ := hx
  have hcomm : ι.base t = (pullback.fst ρ' h).base (θ.hom.base x) := by
    rw [ht]; rfl
  obtain ⟨r, hr1, hr2⟩ := Scheme.Pullback.exists_preimage_pullback (f := ι)
    (g := pullback.fst ρ' h) t (θ.hom.base x) hcomm
  let gR : pullback ι (pullback.fst ρ' h) ⟶ X :=
    pullback.snd ι (pullback.fst ρ' h) ≫ θ.inv ≫ pullback.fst ρ g
  haveI : Etale gR := by
    haveI : IsOpenImmersion (pullback.snd ι (pullback.fst ρ' h)) := inferInstance
    infer_instance
  have hgR : gR ≫ sX = pullback.fst ι (pullback.fst ρ' h) ≫ sT := by
    have h1 : θ.inv ≫ pullback.snd ρ g = pullback.snd ρ' h := by
      rw [Iso.inv_comp_eq, hθ]
    have h2 := pullback.condition (f := ι) (g := pullback.fst ρ' h)
    have h3 := pullback.condition (f := ρ') (g := h)
    calc gR ≫ sX = pullback.snd ι (pullback.fst ρ' h) ≫ θ.inv ≫
          pullback.fst ρ g ≫ sX := by simp only [gR, Category.assoc]
      _ = pullback.snd ι (pullback.fst ρ' h) ≫ θ.inv ≫ pullback.snd ρ g ≫ h ≫ sS := by
          rw [hsX]
      _ = pullback.snd ι (pullback.fst ρ' h) ≫ pullback.snd ρ' h ≫ h ≫ sS := by
          rw [← Category.assoc θ.inv, h1]
      _ = pullback.snd ι (pullback.fst ρ' h) ≫ pullback.fst ρ' h ≫ ρ' ≫ sS := by
          rw [← Category.assoc (pullback.snd ρ' h), ← h3, Category.assoc]
      _ = pullback.fst ι (pullback.fst ρ' h) ≫ ι ≫ ρ' ≫ sS := by
          rw [← Category.assoc (pullback.snd ι _), ← h2, Category.assoc]
      _ = _ := by rw [hι]
  have hy : r ∈ smoothLocus (gR ≫ sX) := by
    rw [hgR]
    exact mem_smoothLocus_iff.2 ⟨⊤, trivial, inferInstance⟩
  have key := MMP.ExistsSmoothToroidalChart.smoothLocus_base_of_mem_comp sX gR r hy
  have : gR.base r = (pullback.fst ρ g).base x := by
    show (pullback.fst ρ g).base (θ.inv.base ((pullback.snd ι (pullback.fst ρ' h)).base r)) = _
    rw [hr2]
    congr 1
    exact congrArg (fun φ => φ.base x) θ.hom_inv_id
  rwa [this] at key

/-- Through a morphism `c` to a fibre product `X_σ ×_A V`, the two structure morphisms to
`Spec k` agree. -/
private theorem comp_fst_structure {k : Type u} [Field k] {W Xs A V : Scheme.{u}}
    {ξ : Xs ⟶ A} {z : V ⟶ A} (c : W ⟶ pullback ξ z) (pA : A ⟶ Spec (.of k))
    (sV : V ⟶ Spec (.of k)) (hz : z ≫ pA = sV) (sσ : Xs ⟶ Spec (.of k)) (hξ : ξ ≫ pA = sσ) :
    c ≫ pullback.fst ξ z ≫ sσ = c ≫ pullback.snd ξ z ≫ sV := by
  rw [← hξ, ← hz, ← Category.assoc (pullback.fst ξ z), pullback.condition, Category.assoc]

/-- A homomorphism of monoids carrying `P₁` into `P₂` induces a `k`-algebra map `k[P₁] → k[P₂]`. -/
private noncomputable def mapSupported (k : Type*) [CommSemiring k] {M₁ M₂ : Type*}
    [AddCommMonoid M₁] [AddCommMonoid M₂] {P₁ : AddSubmonoid M₁} {P₂ : AddSubmonoid M₂}
    (ψ : M₁ →+ M₂) (h : ∀ m ∈ P₁, ψ m ∈ P₂) :
    supportedSubalgebra k P₁ →ₐ[k] supportedSubalgebra k P₂ :=
  ((AddMonoidAlgebra.mapDomainAlgHom k k ψ).comp (supportedSubalgebra k P₁).val).codRestrict
    (supportedSubalgebra k P₂) (by
      classical
      intro x
      obtain ⟨x, hx⟩ := x
      simp only [AlgHom.coe_comp, Function.comp_apply, Subalgebra.coe_val,
        Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported] at hx ⊢
      rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain]
      intro m hm
      obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hm)
      exact h m' (hx hm'))

/-- The algebra isomorphism `k[P₁] ≃ k[P₂]` induced by an isomorphism of lattices carrying `P₁`
onto `P₂`. -/
private noncomputable def supportedEquiv (k : Type*) [CommSemiring k] {M₁ M₂ : Type*}
    [AddCommMonoid M₁] [AddCommMonoid M₂] {P₁ : AddSubmonoid M₁} {P₂ : AddSubmonoid M₂}
    (e : M₁ ≃+ M₂) (h : ∀ m, m ∈ P₁ ↔ e m ∈ P₂) :
    supportedSubalgebra k P₁ ≃ₐ[k] supportedSubalgebra k P₂ :=
  AlgEquiv.ofAlgHom (mapSupported k e.toAddMonoidHom (fun m hm => (h m).1 hm))
    (mapSupported k e.symm.toAddMonoidHom (fun m hm => by
      have := (h (e.symm m)).2
      simp only [AddEquiv.apply_symm_apply] at this
      exact (h _).2 (by simpa using hm)))
    (AlgHom.ext fun x => Subtype.ext (MMP.ExistsSmoothToroidalChart.mapDomain_equiv_symm e _))
    (AlgHom.ext fun x => Subtype.ext
      (MMP.ExistsSmoothToroidalChart.mapDomain_equiv_symm e.symm (x : AddMonoidAlgebra k M₁)))

/-- **Smooth cones give smooth affine toric varieties**, for the lattice `Hom(N, ℤ)` in the
smallest universe: it is compared with the lattice `ULift (Hom(N, ℤ))` in the universe of `k`. -/
private theorem smooth_structure_affineToricVariety {k : Type u} [Field k] {N : Type}
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    {τ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hτ : PointedCone.IsSmooth τ) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
      (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (τ : Set (ℝ ⊗[ℤ] N)))))) :
      affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (τ : Set (ℝ ⊗[ℤ] N)) ⟶ Spec (.of k)) := by
  classical
  let p : Module.Dual ℤ N →ₗ[ℤ] N →ₗ[ℤ] ℤ := LinearMap.id
  let e : ULift.{u} (Module.Dual ℤ N) ≃ₗ[ℤ] Module.Dual ℤ N := ULift.moduleEquiv
  have hPI : (p ∘ₗ e.toLinearMap).IsPerfPair := by
    refine ⟨?_, ?_⟩
    · exact (LinearMap.IsPerfPair.bijective_left p).comp e.bijective
    · have h2 : (p ∘ₗ e.toLinearMap).flip = e.dualMap.toLinearMap ∘ₗ p.flip := by
        ext n m; simp
      rw [h2]
      exact e.dualMap.bijective.comp (LinearMap.IsPerfPair.bijective_right p)
  have hsm := PointedCone.IsSmooth.smooth_affineToricVariety (k := k) (p ∘ₗ e.toLinearMap) hτ
  have hpair : ∀ (u : ℝ ⊗[ℤ] N) (m' : ULift.{u} (Module.Dual ℤ N)),
      pairingBaseChange ℝ (p ∘ₗ e.toLinearMap).flip u (1 ⊗ₜ m') =
        pairingBaseChange ℝ p.flip u (1 ⊗ₜ e m') := by
    intro u m'
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a n => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  have hP : ∀ m', m' ∈ toricMonoid ℝ (p ∘ₗ e.toLinearMap) (τ : Set (ℝ ⊗[ℤ] N)) ↔
      e.toAddEquiv m' ∈ toricMonoid ℝ p (τ : Set (ℝ ⊗[ℤ] N)) := by
    intro m'
    refine forall₂_congr fun u _ => ?_
    show 0 ≤ pairingBaseChange ℝ (p ∘ₗ e.toLinearMap).flip u (1 ⊗ₜ m') ↔
      0 ≤ pairingBaseChange ℝ p.flip u (1 ⊗ₜ e m')
    rw [hpair]
  let Ψ := supportedEquiv k e.toAddEquiv hP
  let h : affineToricVariety k ℝ p (τ : Set (ℝ ⊗[ℤ] N)) ⟶
      affineToricVariety k ℝ (p ∘ₗ e.toLinearMap) (τ : Set (ℝ ⊗[ℤ] N)) :=
    Spec.map (CommRingCat.ofHom Ψ.toRingEquiv.toRingHom)
  haveI : IsIso h := by
    have : IsIso (CommRingCat.ofHom Ψ.toRingEquiv.toRingHom) :=
      (RingEquiv.toCommRingCatIso Ψ.toRingEquiv).isIso_hom
    exact inferInstance
  haveI : Smooth h := inferInstance
  have hf : Spec.map (CommRingCat.ofHom
      (algebraMap k (supportedSubalgebra k (toricMonoid ℝ p (τ : Set (ℝ ⊗[ℤ] N)))))) =
      h ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k
          (toricMonoid ℝ (p ∘ₗ e.toLinearMap) (τ : Set (ℝ ⊗[ℤ] N)))))) := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => (Ψ.commutes x).symm)
  rw [hf]
  haveI := hsm
  infer_instance

end Aux

/-- **Chartwise toric morphisms have smooth sources.** If `ρ : X ⟶ Y` is chartwise toric over
`(f, D_Y, D_B)` and `X` is locally of finite type over the field `k`, then `X` is smooth over `k`:
the structure morphism `ρ ≫ f ≫ sB : X ⟶ Spec k` is smooth. -/
@[mmp "lem_tsr_res2_chartwise_smooth"]
public theorem IsChartwiseToric.smooth {k : Type u} [Field k] {X Y B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : Y ⟶ B} {DY : Divisor Y} {ρ : X ⟶ Y}
    [LocallyOfFiniteType (ρ ≫ f ≫ sB)] (hρ : IsChartwiseToric sB DB f DY ρ) :
    Smooth (ρ ≫ f ≫ sB) := by
  refine smooth_of_closedPoints_mem_smoothLocus _ fun x hx => ?_
  obtain ⟨C, hC⟩ := hρ x hx
  letI := C.addCommGroup
  haveI := C.free
  haveI := C.finite
  obtain ⟨X', ρ', θ, hθ, τ, hτ, hτs, ι, hι, hιρ, x', -, hx'1, -, hx'ι⟩ := hC
  haveI : Etale C.q := C.isSNCChart.etale
  haveI : Etale C.p := C.etale_p
  haveI : Etale C.c := C.etale_c
  haveI : Smooth (AffineSpace.homOfVector (C.q ≫ sB)
      fun j : ULift.{u} (Fin C.n) ↦ C.z j.down) := C.isSNCChart.smooth
  haveI : Smooth (C.c ≫ pullback.fst _ _) := inferInstance
  haveI : Etale (C.p ≫ pullback.fst f C.q) := inferInstance
  haveI : IsOpenImmersion ι := hι
  haveI := smooth_structure_affineToricVariety (k := k) hτs
  have hsc := comp_fst_structure C.c
    (𝔸(ULift.{u} (Fin C.n); Spec (.of k)) ↘ Spec (.of k))
    (C.q ≫ sB) (AffineSpace.homOfVector_over _ _)
    (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N) (C.σ : Set (ℝ ⊗[ℤ] C.N)))))))
    (by
      rw [Category.assoc, AffineSpace.homOfVector_over]
      exact toricMorphism_comp_structure k ℝ _ _ _ _)
  have hsX : pullback.fst ρ (C.p ≫ pullback.fst f C.q) ≫ ρ ≫ f ≫ sB =
      pullback.snd ρ (C.p ≫ pullback.fst f C.q) ≫ (C.c ≫ pullback.fst _ _) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N)
          (C.σ : Set (ℝ ⊗[ℤ] C.N)))))) := by
    have h1 := pullback.condition (f := ρ) (g := C.p ≫ pullback.fst f C.q)
    have h2 := pullback.condition (f := f) (g := C.q)
    calc pullback.fst ρ (C.p ≫ pullback.fst f C.q) ≫ ρ ≫ f ≫ sB
        = pullback.snd ρ (C.p ≫ pullback.fst f C.q) ≫ C.p ≫ pullback.fst f C.q ≫ f ≫ sB := by
          rw [← Category.assoc, h1]; simp only [Category.assoc]
      _ = pullback.snd ρ (C.p ≫ pullback.fst f C.q) ≫ C.p ≫ pullback.snd f C.q ≫ C.q ≫ sB := by
          rw [← Category.assoc (pullback.fst f C.q), h2]; simp only [Category.assoc]
      _ = pullback.snd ρ (C.p ≫ pullback.fst f C.q) ≫ C.c ≫ pullback.snd _ _ ≫ C.q ≫ sB := by
          rw [← Category.assoc C.c, C.c_snd]; simp only [Category.assoc]
      _ = pullback.snd ρ (C.p ≫ pullback.fst f C.q) ≫ C.c ≫ pullback.fst _ _ ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N)
          (C.σ : Set (ℝ ⊗[ℤ] C.N)))))) := by
          exact congrArg (pullback.snd ρ (C.p ≫ pullback.fst f C.q) ≫ ·) hsc.symm
      _ = _ := by simp only [Category.assoc]
  have := fst_mem_smoothLocus_of_iso_pullback (ρ ≫ f ≫ sB) ρ (C.p ≫ pullback.fst f C.q) ρ'
    (C.c ≫ pullback.fst _ _) θ hθ
    (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N) (C.σ : Set (ℝ ⊗[ℤ] C.N)))))))
    hsX ι
    (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N) (τ : Set (ℝ ⊗[ℤ] C.N)))))))
    (by
      rw [← Category.assoc, hιρ]
      exact toricMorphism_comp_structure k ℝ _ _ _ _)
    x' hx'ι
  rwa [hx'1] at this

end MMP
