module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.WithReducedFibres
public import MMP.AlgebraicGeometry.Morphisms.Smooth.SmoothDescent
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.Analysis.Convex.RationalCone.GeneratedByRays
public import MMP.RingTheory.MonoidAlgebra.LatticeLaurentPolynomial

/-!
# Weakly semistable morphisms are smooth off the divisor

Let `k` be a field, let `T` be a scheme over `k` with a divisor `DT`, and let `h : V ⟶ T` be a
morphism that is weakly semistable with respect to `DT` (`IsWeaklySemistableWithReducedFibres`).
Write `U = T ∖ Supp DT` for the complement of the support of `DT`. Then `h` is smooth at every
point of `h⁻¹(U)`: the restriction `h ∣_ U : h⁻¹(U) ⟶ U` is a smooth morphism.

By `IsWeaklySemistable`, every closed point `x` of `h⁻¹(U)` has a `ToroidalChart` of `h` at `x`.
Since `h(x)` lies on no component of `DT`, such a chart has no coordinates indexed by components
of `DT`, so its cone is zero and its affine toric variety is a torus, which is smooth over `k`.
Hence `h` is étale-locally a base change of a smooth morphism, and smoothness descends along an
étale morphism by `smooth_of_surjective_of_smooth_comp`.

## Main results

* `IsWeaklySemistableWithReducedFibres.smooth_morphismRestrict`: the restriction of `h` over
  `T ∖ Supp DT` is smooth.

## Implementation notes

"Smooth at every point of `h⁻¹(U)`" is stated as smoothness of the restriction
`h ∣_ U : h⁻¹(U) ⟶ U`. Smoothness is local on the source and on the target, so this is equivalent
to `h⁻¹(U) ≤ h.smoothLocus`; the restricted form needs no separate instance of
`LocallyOfFinitePresentation h`, which `Scheme.Hom.smoothLocus` requires.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

/-! ### The torus -/

private theorem algebraSmooth_addMonoidAlgebra_aux {k : Type u} [Field k] {M : Type*}
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    Algebra.Smooth k (AddMonoidAlgebra k M) := by
  classical
  let b := Module.Free.chooseBasis ℤ M
  obtain ⟨hloc, -⟩ :=
    MMP.isLocalization_away_prod_X_and_isIntegrallyClosed_addMonoidAlgebra (k := k) b
  letI : Algebra (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) (AddMonoidAlgebra k M) :=
    (MvPolynomial.aeval (R := k) fun i ↦ AddMonoidAlgebra.of' k M (b i)).toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k)
      (AddMonoidAlgebra k M) := IsScalarTower.of_algebraMap_eq (fun r => by
    simp [RingHom.algebraMap_toAlgebra])
  haveI : Algebra.Smooth (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k)
      (AddMonoidAlgebra k M) :=
    Algebra.Smooth.of_isLocalization_Away
      (∏ i, MvPolynomial.X i : MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k)
  exact Algebra.Smooth.comp k (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) _

private theorem toricMonoid_bot_aux {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) :
    MMP.toricMonoid ℝ p (((⊥ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N))) = ⊤ := by
  refine top_unique fun m _ => ?_
  intro u hu
  have : u = 0 := by simpa using hu
  subst this
  simp

private theorem supportedSubalgebra_top_aux {k M : Type*} [CommRing k] [AddCommMonoid M] :
    MMP.supportedSubalgebra k (⊤ : AddSubmonoid M) = ⊤ := by
  classical
  ext x
  simp [AddMonoidAlgebra.mem_supported]

/-- The affine toric variety of the zero cone is smooth over `k`. -/
private theorem smooth_structure_of_eq_bot {k : Type u} [Field k] {N : Type} [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσ : σ = ⊥) :
    Smooth (Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N)))))) :
      affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (σ : Set (ℝ ⊗[ℤ] N)) ⟶ Spec (.of k)) := by
  subst hσ
  let ℓ : MMP.supportedSubalgebra k (MMP.toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (((⊥ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))) ≃ₐ[k]
        AddMonoidAlgebra k (Module.Dual ℤ N) :=
    (Subalgebra.equivOfEq _ ⊤ (by
      rw [toricMonoid_bot_aux, supportedSubalgebra_top_aux])).trans Subalgebra.topEquiv
  haveI : Algebra.Smooth k (AddMonoidAlgebra k (Module.Dual ℤ N)) :=
    algebraSmooth_addMonoidAlgebra_aux
  haveI : Algebra.Smooth k (MMP.supportedSubalgebra k (MMP.toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (((⊥ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N))))) :=
    Algebra.Smooth.of_equiv ℓ.symm
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.2 inferInstance

/-- A weakly semistable cone with no coordinates is the zero cone. -/
private theorem eq_bot_of_isEmpty {N : Type} [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] {ι : Type} [DecidableEq ι] [IsEmpty ι]
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient) {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hws : PointedCone.IsWeaklySemistable
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ φ) : σ = ⊥ := by
  rw [PointedCone.IsRationalPolyhedral.eq_hull_primitive_generators
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hσ hσs]
  have : {v : N | ∃ ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N),
      PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ σ ∧
        TensorProduct.mk ℤ ℝ N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
        ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v}} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro v ⟨ρ, hray, hlat, hhull⟩
    obtain ⟨j, -⟩ := hws.2 ρ hray v hlat hhull
    exact isEmptyElim j
  rw [this, Set.image_empty]
  simp

/-! ### The chart -/

private theorem spec_map_algHom_comp_structure_aux (k : Type u) [CommRing k] (S S' : Type u)
    [CommRing S] [CommRing S'] [Algebra k S] [Algebra k S'] (f : S' →ₐ[k] S) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k S')) =
      Spec.map (CommRingCat.ofHom (algebraMap k S)) := by
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext f.commutes)

private theorem toricMorphism_comp_structure_aux {R : Type*} {N N' : Type*} {M M' : Type}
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
  exact spec_map_algHom_comp_structure_aux k _ _ _

private theorem smooth_of_comp_isIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso g]
    (hf : Smooth (f ≫ g)) : Smooth f := by
  haveI := hf
  have e : f = (f ≫ g) ≫ inv g := by simp
  rw [e]
  infer_instance

/-- The toric morphism of a zero cone to `𝔸^n` with `n = 0` is smooth. -/
private theorem smooth_toricMorphism_comp_homOfVector {k : Type u} [Field k] {n : ℕ}
    [IsEmpty (Fin n)] {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσ : σ = ⊥) {φ : N →ₗ[ℤ] (Fin n → ℤ)}
    (ψ : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ N)
    (hψ : ∀ m' u, (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (ψ m') u =
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)) m' (φ u))
    (hmaps : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N))
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
    (v : ULift.{u} (Fin n) → Γ(affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      {u : ℝ ⊗[ℤ] (Fin n → ℤ) | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}, ⊤)) :
    Smooth (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ ψ hψ hmaps ≫
      AffineSpace.homOfVector
        (Spec.map (CommRingCat.ofHom (algebraMap k _))) v) := by
  haveI : IsIso (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) := by
    haveI : IsEmpty (ULift.{u} (Fin n)) := ⟨fun j => isEmptyElim j.down⟩
    infer_instance
  refine smooth_of_comp_isIso _ (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) ?_
  rw [Category.assoc, AffineSpace.homOfVector_over, toricMorphism_comp_structure_aux]
  exact smooth_structure_of_eq_bot hσ

/-- The second projection of a fibre product, precomposed with an étale map, is smooth when the
other factor is. -/
private theorem smooth_comp_pullback_snd {A Xs V W : Scheme.{u}} (ξ : Xs ⟶ A) (z : V ⟶ A)
    (hξ : Smooth ξ) (c : W ⟶ pullback ξ z) [Etale c] : Smooth (c ≫ pullback.snd ξ z) := by
  haveI := hξ
  infer_instance

/-- If `g : W ⟶ V` is étale and `g ≫ h` is smooth, then `h` is smooth on the open image of `g`. -/
private theorem exists_smooth_open_of_etale_comp {V T W : Scheme.{u}} (g : W ⟶ V) [Etale g]
    (h : V ⟶ T) (hg : Smooth (g ≫ h)) (w : W) :
    ∃ O : V.Opens, g.base w ∈ O ∧ Smooth (O.ι ≫ h) := by
  haveI : UniversallyOpen g := UniversallyOpen.of_flat g
  have hopen : IsOpen (Set.range g.base) := g.isOpenMap.isOpen_range
  let O : V.Opens := ⟨Set.range g.base, hopen⟩
  refine ⟨O, ⟨w, rfl⟩, ?_⟩
  have e : (⊤ : W.Opens) ≤ g ⁻¹ᵁ O := fun w _ => ⟨w, rfl⟩
  haveI : Surjective (g.resLE O ⊤ e) :=
    ⟨fun ⟨_, z, rfl⟩ => ⟨⟨z, trivial⟩, Subtype.ext (by simp)⟩⟩
  haveI : Smooth (g.resLE O ⊤ e ≫ O.ι ≫ h) := by
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
    haveI := hg
    infer_instance
  exact smooth_of_surjective_of_smooth_comp (g.resLE O ⊤ e) (O.ι ≫ h)

/-- If `h` is weakly semistable with respect to `DT`, every closed point `x` of `V` with `h x` not
in `Supp DT` has an open neighbourhood on which `h` is smooth. -/
private theorem exists_smooth_open_of_closed_point {k : Type u} [Field k] {V T : Scheme.{u}}
    {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T} (hh : IsWeaklySemistable sT DT h)
    {x : V} (hx : x ∈ closedPoints V) (hxU : h.base x ∉ (DT.supp : Set T)) :
    ∃ O : V.Opens, x ∈ O ∧ Smooth (O.ι ≫ h) := by
  classical
  obtain ⟨c, hc⟩ := hh x hx
  letI := c.addCommGroup
  letI := c.free
  letI := c.finite
  haveI : IsEmpty (Fin c.n) := ⟨fun j => by
    obtain ⟨hE1, hE2⟩ := (c.i j).2
    exact hxU ((Finset.le_sup (f := fun E : Mori.PrimeDivisor T => E.idealSheaf.support) hE1 :
      (c.i j).1.idealSheaf.support ≤ DT.supp) hE2)⟩
  haveI : Etale c.q := c.isSNCChart.etale
  haveI : Etale c.p := c.etale_p
  haveI : Etale c.c := c.etale_c
  have hσ : c.σ = ⊥ := eq_bot_of_isEmpty c.isRationalPolyhedral c.salient hc
  have hsm : Smooth (c.c ≫ pullback.snd _ _) := by
    refine smooth_comp_pullback_snd _ _ ?_ c.c
    exact smooth_toricMorphism_comp_homOfVector hσ _ _ c.mapsTo _
  have hg : Smooth ((c.p ≫ pullback.fst h c.q) ≫ h) := by
    have e : (c.p ≫ pullback.fst h c.q) ≫ h = (c.c ≫ pullback.snd _ _) ≫ c.q := by
      rw [c.c_snd, Category.assoc, Category.assoc, pullback.condition]
    rw [e]
    infer_instance
  have hEt : Etale (c.p ≫ pullback.fst h c.q) := inferInstance
  have hw : (c.p ≫ pullback.fst h c.q).base c.w = x := c.fst_apply
  generalize c.p ≫ pullback.fst h c.q = g at hg hEt hw
  rw [← hw]
  exact exists_smooth_open_of_etale_comp g h hg c.w

/-! ### Globalisation -/

private theorem smooth_of_comp_isOpenImmersion_aux {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion g] (hf : Smooth (f ≫ g)) : Smooth f := by
  haveI : Mono g := inferInstance
  have hP : IsPullback (𝟙 X) f (f ≫ g) g :=
    IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) hP hf

private theorem smooth_comp_ι_of_cover {V T : Scheme.{u}} (h : V ⟶ T) (W : V.Opens)
    (hW : ∀ x ∈ W, ∃ O : V.Opens, x ∈ O ∧ Smooth (O.ι ≫ h)) : Smooth (W.ι ≫ h) := by
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  let U : {O : V.Opens // Smooth (O.ι ≫ h)} → W.toScheme.Opens := fun O => W.ι ⁻¹ᵁ O.1
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth) U]
  · intro O
    have hle : Set.range ((U O).ι ≫ W.ι) ⊆ Set.range O.1.ι := by
      rintro _ ⟨y, rfl⟩
      show _ ∈ Set.range O.1.ι.base
      rw [Scheme.Opens.range_ι]
      exact y.2
    let l : (U O).toScheme ⟶ O.1.toScheme := IsOpenImmersion.lift O.1.ι ((U O).ι ≫ W.ι) hle
    have hl : l ≫ O.1.ι = (U O).ι ≫ W.ι := IsOpenImmersion.lift_fac _ _ _
    haveI : IsOpenImmersion l := IsOpenImmersion.of_comp l O.1.ι
    haveI : Smooth (O.1.ι ≫ h) := O.2
    rw [← Category.assoc, ← hl, Category.assoc]
    infer_instance
  · rw [eq_top_iff]
    intro y _
    obtain ⟨O, hyO, hO⟩ := hW y.1 y.2
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨O, hO⟩, hyO⟩

/-- If `V` is locally of finite type over a field, it suffices to find smooth neighbourhoods of the
closed points of an open subset `W`. -/
private theorem exists_smooth_open_of_closed {k : Type u} [Field k] {V T : Scheme.{u}}
    (sV : V ⟶ Spec (.of k)) [LocallyOfFiniteType sV] (h : V ⟶ T) (W : V.Opens)
    (hcl : ∀ x : V, IsClosed ({x} : Set V) → x ∈ W → ∃ O : V.Opens, x ∈ O ∧ Smooth (O.ι ≫ h)) :
    ∀ x ∈ W, ∃ O : V.Opens, x ∈ O ∧ Smooth (O.ι ≫ h) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hxW, hx⟩ := hcon
  let S : Set V := {y | ∃ O : V.Opens, y ∈ O ∧ Smooth (O.ι ≫ h)}
  have hS : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨O, hyO, hO⟩
    exact ⟨O, fun z hz => ⟨O, hz, hO⟩, O.isOpen, hyO⟩
  have hZ : IsClosed (W.ι.base ⁻¹' Sᶜ) := (hS.isClosed_compl).preimage W.ι.continuous
  obtain ⟨y, hyZ, hy⟩ := (closedPoints_of_locallyOfFiniteType_field k).2.1 (W.ι ≫ sV)
    (W.ι.base ⁻¹' Sᶜ) hZ ⟨⟨x, hxW⟩, fun hxS => hx _ hxS.choose_spec.1 hxS.choose_spec.2⟩
  have hyc : IsClosed ({W.ι.base y} : Set V) :=
    (closedPoints_of_locallyOfFiniteType_field k).2.2 (W.ι ≫ sV) sV W.ι rfl y hy
  obtain ⟨O, hO1, hO2⟩ := hcl _ hyc y.2
  exact hyZ ⟨O, hO1, hO2⟩

/-- **Weakly semistable morphisms are smooth off the divisor.** If `h : V ⟶ T` is weakly semistable
with respect to the divisor `DT`, then `h` is smooth at every point of `h⁻¹(T ∖ Supp DT)`: the
restriction `h⁻¹(T ∖ Supp DT) ⟶ T ∖ Supp DT` is smooth. -/
@[mmp "lem_tzn2_weakly_semistable_smooth_open"]
public theorem IsWeaklySemistableWithReducedFibres.smooth_morphismRestrict {k : Type u} [Field k]
    {V T : Scheme.{u}} {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT DT h) :
    Smooth (h ∣_ DT.supp.compl) := by
  haveI : LocallyOfFiniteType (h ≫ sT) := hh.isNormalVariety.1.toLocallyOfFiniteType
  have key : Smooth ((h ⁻¹ᵁ DT.supp.compl).ι ≫ h) := by
    refine smooth_comp_ι_of_cover h _ ?_
    refine exists_smooth_open_of_closed (h ≫ sT) h _ ?_
    intro x hx hxU
    exact exists_smooth_open_of_closed_point hh.isWeaklySemistable hx hxU
  refine smooth_of_comp_isOpenImmersion_aux (h ∣_ DT.supp.compl)
    (Scheme.Opens.ι (DT.supp.compl : T.Opens)) ?_
  rw [morphismRestrict_ι]
  exact key

end MMP
