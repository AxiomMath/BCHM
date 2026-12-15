module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Defs
public import MMP.AlgebraicGeometry.Toric.WeaklySemistable.MonoidAlgebraFree
public import MMP.AlgebraicGeometry.Morphisms.Flat.StalkComp
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Morphisms.Flat.IsOpenMap

/-!
# Weakly semistable morphisms are flat

Let `k` be a field, `B` a scheme over `k` with structure morphism `sB : B → Spec k` and a divisor
`DB`, and `f : X → B` weakly semistable over `(B, DB)` (`IsWeaklySemistable`), with `X` locally of
finite type over `k`. Then `f` is flat.

Every point `ξ` of `X` specializes to a closed point `x`
(`closedPoints_of_locallyOfFiniteType_field`). Weak semistability gives a toroidal chart
`c : ToroidalChart` of `f` at `x` whose cone `(c.σ, c.φ)` is weakly semistable. Write `N`, `n`,
`σ`, `φ : N → ℤ^n`, `V` and `W` for the fields `c.N`, `c.n`, `c.σ`, `c.φ`, `c.V` and `c.W`. The
chart consists of the rational polyhedral cone `σ` in `ℝ ⊗ N`, an étale snc chart `c.q : V → B` of
`B` whose functions `c.z j` define `V → 𝔸^n`, a point `c.w` of `W`, and étale maps
`c.p : W → X ×_B V` and `c.c : W → X_σ ×_{𝔸^n} V`, with `c.p` sending `c.w` over `x`. Here `P_σ`
is the monoid of lattice points of the dual cone of `σ`, `X_σ = Spec k[P_σ]`, and `X_σ → 𝔸^n` is
the toric morphism of `φ`.

Let `φ^*` be the dual map of `φ`, `e_j^*` the coordinate functionals of `ℤ^n` and `χ^m` the
character of `m ∈ P_σ`. By `PointedCone.IsWeaklySemistable.exists_basis_baseSet`, the monoid
algebra `k[P_σ]` is a free module over the polynomial ring `k[t_1, …, t_n]` via
`t_j ↦ χ^{φ^* e_j^*}`, so `X_σ → 𝔸^n` is flat, and so is its base change `X_σ ×_{𝔸^n} V → V`. Let
`pr_X : X ×_B V → X` and `pr_V : X_σ ×_{𝔸^n} V → V` be the projections. As `c.c` and `c.q` are
étale, `f ∘ pr_X ∘ c.p = c.q ∘ pr_V ∘ c.c` is flat; as `pr_X ∘ c.p : W → X` is étale, `f` is flat
at every point of its image (`flat_stalkMap_iff_flat_stalkMap_comp`), which is open and contains
`x`, since `c.p` sends `c.w` over `x`. As `x` lies in the closure of `ξ`, the image contains `ξ`,
so `f` is flat at `ξ`.

## Main results

* `IsWeaklySemistable.flat`: a weakly semistable morphism whose source is locally of finite type
  over `k` is flat.

## Implementation notes

Abramovich and Karu [AK00] assume that `(B, DB)` is an snc pair and that `X` is a normal variety.
`IsWeaklySemistable.flat` assumes neither: an étale snc chart of `B` is part of each toroidal
chart, and every point of `X` specializes to a closed point as soon as `X` is locally of finite
type over `k`. The only finiteness hypothesis is that `f ≫ sB : X → Spec k` is locally of finite
type.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

/-- If `(σ, φ)` is a weakly semistable cone, the monoid algebra `k[P_σ]` is flat over the
polynomial ring `k[t_1, …, t_n]`, `t_j ↦ χ^{φ^* e_j^*}`. -/
private theorem exists_flat_mvPolynomial_hom {k : Type u} [Field k] {n : ℕ} {N : Type}
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {σ : PointedCone ℝ (ℝ ⊗[ℤ] N)}
    {φ : N →ₗ[ℤ] (Fin n → ℤ)}
    (hws : PointedCone.IsWeaklySemistable
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    (hμσ : ∀ j, φ.dualMap (LinearMap.proj j) ∈
      toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (σ : Set (ℝ ⊗[ℤ] N))) :
    ∃ r : MvPolynomial (ULift.{u} (Fin n)) k →+* supportedSubalgebra k
        (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
          (σ : Set (ℝ ⊗[ℤ] N))),
      r.Flat ∧ (∀ c, r (MvPolynomial.C c) = algebraMap k _ c) ∧
        ∀ j, ((r (MvPolynomial.X j) : _) : AddMonoidAlgebra k (Module.Dual ℤ N)) =
          AddMonoidAlgebra.single (φ.dualMap (LinearMap.proj j.down)) 1 := by
  classical
  obtain ⟨B, -⟩ := hws.exists_basis_baseSet (k := k) hσ hσs
    (fun j => φ.dualMap (LinearMap.proj j)) (fun j v => rfl) hμσ
  let r0 : MvPolynomial (Fin n) k →ₐ[k] supportedSubalgebra k
      (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (σ : Set (ℝ ⊗[ℤ] N))) :=
    MvPolynomial.aeval fun j =>
      (⟨AddMonoidAlgebra.of' k _ (φ.dualMap (LinearMap.proj j)), by
        classical
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
          (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 (hμσ j))⟩ :
        supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))))
  have hflat : r0.toRingHom.Flat := by
    letI := r0.toRingHom.toAlgebra
    haveI := Module.Free.of_basis B
    exact Module.Flat.of_free
  let e : MvPolynomial (ULift.{u} (Fin n)) k →ₐ[k] MvPolynomial (Fin n) k :=
    MvPolynomial.rename Equiv.ulift
  refine ⟨r0.toRingHom.comp e.toRingHom, (RingHom.Flat.of_bijective ?_).comp hflat,
    fun c => ?_, fun j => ?_⟩
  · exact (MvPolynomial.renameEquiv k Equiv.ulift).bijective
  · simp [e]
  · simp [e, r0, AddMonoidAlgebra.of'_apply]

/-- A morphism `Spec A ⟶ 𝔸^ι` over `k` whose ring map on global sections agrees with a flat ring
map `k[t_i] → A` on the coordinates is flat. -/
private theorem flat_appTop_of_coord {k : Type u} [Field k] {ι : Type u} (A : Type u) [CommRing A]
    [Algebra k A] (h : Spec (CommRingCat.of A) ⟶ 𝔸(ι; Spec (CommRingCat.of k)))
    (r : MvPolynomial ι k →+* A) (hr : r.Flat)
    (hrC : ∀ c : k, r (MvPolynomial.C c) = algebraMap k A c)
    (hC : ∀ c : k, (Scheme.Hom.appTop h).hom (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (𝔸(ι; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)).appTop).hom c) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (algebraMap k A c))
    (hX : ∀ i, (Scheme.Hom.appTop h).hom (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (r (MvPolynomial.X i))) :
    (Scheme.Hom.appTop h).hom.Flat := by
  classical
  let ec : CommRingCat.of (MvPolynomial ι k) ⟶ Γ(𝔸(ι; Spec (CommRingCat.of k)), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι k))).inv ≫
      (AffineSpace.SpecIso ι (CommRingCat.of k)).hom.appTop
  haveI : IsIso ec := by
    haveI : IsIso (AffineSpace.SpecIso ι (CommRingCat.of k)).hom.appTop :=
      inferInstanceAs (IsIso (Scheme.Γ.map (AffineSpace.SpecIso ι (CommRingCat.of k)).hom.op))
    infer_instance
  have hC' : ∀ c : k, ec.hom (MvPolynomial.C c) = ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (𝔸(ι; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)).appTop).hom c := by
    intro c
    simp only [ec]
    rw [AffineSpace.SpecIso_hom_appTop]
    simp
  have hX' : ∀ i, ec.hom (MvPolynomial.X i) = AffineSpace.coord (Spec (CommRingCat.of k)) i := by
    intro i
    simp only [ec]
    rw [AffineSpace.SpecIso_hom_appTop]
    simp
  have key : (Scheme.Hom.appTop h).hom.comp ec.hom =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.comp r := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply]
      rw [hC', hC, hrC]
    · simp only [RingHom.comp_apply]
      rw [hX', hX]
  refine (RingHom.Flat.respectsIso.cancel_left_isIso ec (Scheme.Hom.appTop h)).1 ?_
  rw [key]
  refine RingHom.Flat.comp hr (RingHom.Flat.of_bijective ?_)
  exact (ConcreteCategory.isIso_iff_bijective
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv).1 inferInstance

private theorem appTop_spec_map_ΓSpecIso_inv {R S : CommRingCat.{u}} (f : R ⟶ S) (b : R) :
    (Scheme.Hom.appTop (Spec.map f)).hom ((Scheme.ΓSpecIso R).inv.hom b) =
      (Scheme.ΓSpecIso S).inv.hom (f.hom b) :=
  (congrArg (fun F => F.hom b) (Scheme.ΓSpecIso_inv_naturality f)).symm

private theorem appTop_homOfVector_appTop_over {ι : Type u} {S X : Scheme.{u}} (f : X ⟶ S)
    (v : ι → Γ(X, ⊤)) (y : Γ(S, ⊤)) :
    (Scheme.Hom.appTop (AffineSpace.homOfVector f v)).hom
      ((Scheme.Hom.appTop (𝔸(ι; S) ↘ S)).hom y) = (Scheme.Hom.appTop f).hom y := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
    AffineSpace.homOfVector_over]

/-- The toric morphism `X_σ ⟶ 𝔸^n` of a weakly semistable cone is flat. -/
private theorem flat_toricMorphism_comp {k : Type u} [Field k] {n : ℕ} {N : Type}
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {σ : PointedCone ℝ (ℝ ⊗[ℤ] N)}
    {φ : N →ₗ[ℤ] (Fin n → ℤ)}
    (hws : PointedCone.IsWeaklySemistable
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    (hmaps : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N))
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}) :
    Flat (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
        (fun _ _ => rfl) hmaps ≫
      AffineSpace.homOfVector
        (Spec.map (CommRingCat.ofHom (algebraMap k _)))
        (fun j : ULift.{u} (Fin n) =>
          (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
            classical
            rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
            rw [AddMonoidAlgebra.coeff_single]
            refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
            simp only [Finset.coe_singleton, Set.singleton_subset_iff]
            exact fun _ hu => hu j.down⟩)) := by
  classical
  have hμσ : ∀ j, φ.dualMap (LinearMap.proj j) ∈
      toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (σ : Set (ℝ ⊗[ℤ] N)) := by
    intro j u hu
    have h : ∀ u : ℝ ⊗[ℤ] N, pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u
          (1 ⊗ₜ φ.dualMap (LinearMap.proj j)) =
        pairingBaseChange ℝ
          (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
          (φ.baseChange ℝ u) (1 ⊗ₜ LinearMap.proj j) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a n => simp
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    have h2 : 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u
          (1 ⊗ₜ φ.dualMap (LinearMap.proj j)) := by
      rw [h]
      exact hmaps hu j
    exact h2
  obtain ⟨r, hrfl, hrC, hrX⟩ := exists_flat_mvPolynomial_hom (k := k) hws hσ hσs hμσ
  obtain ⟨g, hg, hmor⟩ : ∃ g : supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      {u : ℝ ⊗[ℤ] (Fin n → ℤ) | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}) →ₐ[k] supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))),
      (∀ x, (g x : AddMonoidAlgebra k (Module.Dual ℤ N)) =
        AddMonoidAlgebra.mapDomain φ.dualMap.toAddMonoidHom
          (x : AddMonoidAlgebra k (Module.Dual ℤ (Fin n → ℤ)))) ∧
      toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
        (fun _ _ => rfl) hmaps = Spec.map (CommRingCat.ofHom g.toRingHom) :=
    ⟨_, fun _ => rfl, rfl⟩
  rw [hmor, HasRingHomProperty.iff_of_isAffine (P := @Flat)]
  refine flat_appTop_of_coord _ _ r hrfl hrC (fun c => ?_) (fun i => ?_)
  · rw [Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [appTop_homOfVector_appTop_over, appTop_spec_map_ΓSpecIso_inv,
      appTop_spec_map_ΓSpecIso_inv]
    congr 1
    exact g.commutes c
  · rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
      AffineSpace.homOfVector_appTop_coord]
    refine (appTop_spec_map_ΓSpecIso_inv (CommRingCat.ofHom g.toRingHom) _).trans ?_
    congr 1
    apply Subtype.ext
    refine Eq.trans ?_ (hrX i).symm
    refine (hg _).trans ?_
    simp [AddMonoidAlgebra.mapDomain_single]

private theorem flat_pullback_snd {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) (h : Flat f) :
    Flat (pullback.snd f g) :=
  haveI := h
  inferInstance

/-- **Weakly semistable morphisms are flat.** If `f : X ⟶ B` is weakly semistable over `(B, DB)`
and `X` is locally of finite type over `k`, then `f` is flat. -/
@[mmp "lem_tsr_ws_flat"]
public theorem IsWeaklySemistable.flat {k : Type u} [Field k] {X B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} [LocallyOfFiniteType (f ≫ sB)]
    (hf : IsWeaklySemistable sB DB f) : Flat f := by
  classical
  refine Flat.of_stalkMap f fun ξ => ?_
  obtain ⟨x, hxξ, hx⟩ := (closedPoints_of_locallyOfFiniteType_field k).2.1 (f ≫ sB)
    (closure {ξ}) isClosed_closure ⟨ξ, subset_closure rfl⟩
  obtain ⟨c, hc⟩ := hf x hx
  letI := c.addCommGroup
  letI := c.free
  letI := c.finite
  haveI : Etale c.q := c.isSNCChart.etale
  haveI : Etale c.p := c.etale_p
  haveI : Etale c.c := c.etale_c
  haveI : Etale (pullback.fst f c.q) := inferInstance
  haveI hT := flat_toricMorphism_comp (k := k) hc c.isRationalPolyhedral c.salient c.mapsTo
  haveI hsnd := flat_pullback_snd _
    (AffineSpace.homOfVector (c.q ≫ sB) fun j : ULift.{u} (Fin c.n) ↦ c.z j.down) hT
  haveI hcomp : Flat ((c.c ≫ pullback.snd _ _) ≫ c.q) := inferInstance
  have hg : Flat ((c.p ≫ pullback.fst f c.q) ≫ f) := by
    rw [show (c.p ≫ pullback.fst f c.q) ≫ f = (c.c ≫ pullback.snd _ _) ≫ c.q by
      rw [c.c_snd, Category.assoc, Category.assoc, pullback.condition]]
    exact hcomp
  haveI : Etale (c.p ≫ pullback.fst f c.q) := inferInstance
  have hopen : IsOpen (Set.range (c.p ≫ pullback.fst f c.q)) :=
    (Scheme.Hom.isOpenMap_of_flat (c.p ≫ pullback.fst f c.q)).isOpen_range
  have hxr : x ∈ Set.range (c.p ≫ pullback.fst f c.q) := ⟨c.w, c.fst_apply⟩
  obtain ⟨y, hy, hyξ⟩ := mem_closure_iff.1 hxξ _ hopen hxr
  obtain ⟨w', hw'⟩ := hy
  rw [Set.mem_singleton_iff] at hyξ
  subst hyξ
  subst hw'
  have hflat1 : ((c.p ≫ pullback.fst f c.q).stalkMap w').hom.Flat :=
    (Flat.iff_flat_stalkMap _).1 inferInstance w'
  have hflat2 : (((c.p ≫ pullback.fst f c.q) ≫ f).stalkMap w').hom.Flat :=
    (Flat.iff_flat_stalkMap _).1 hg w'
  exact (flat_stalkMap_iff_flat_stalkMap_comp f (c.p ≫ pullback.fst f c.q) w' hflat1).2 hflat2

end MMP
