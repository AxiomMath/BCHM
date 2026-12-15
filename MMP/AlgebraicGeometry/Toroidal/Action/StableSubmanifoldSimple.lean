module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.Action.SimpleAction
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleAction
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Branches
import all MMP.AlgebraicGeometry.Toroidal.Action.SimpleAction

/-!
# Stable submanifolds of a cobordant sequence carry simple actions

Let `(B, D_B)` be an SNC base over an algebraically closed field `k` of characteristic zero, let
`W = W_0 ← W_1 ← ⋯ ← W_n` be a cobordant sequence on the log smooth `B`-scheme `(W, D_W, f)`
(`CobordantSequence`), with the action of the torus `T_n` on `W_n`, and let `Z ⊆ W_n` be a
`T_n`-stable `B`-submanifold (`IsSubmanifoldOverBase`), for instance `Z = W_n`. Then the action of
`T_n` on the log smooth `B`-scheme `(Z, D_Z, f|_Z)`, `D_Z = (D_{W_n} ∩ Z)_red`, is simple
(`IsSimpleActionAt` at every closed point): every element of the stabilizer of a closed point
`w ∈ Z` maps each branch of `D_Z` at `w` to itself.

Indeed, the branches of `D_Z` at `w` are the images `(𝔭 + 𝓘_Z)/𝓘_Z` of the branches `𝔭` of
`D_{W_n}` at `w`; a stabilizer element of `w` in `Z` stabilizes `w` in `W_n`, hence fixes every
`𝔭`, and it fixes `𝓘_Z` because `Z` is stable, so it fixes each image.

## Main results

* `CobordantSequence.isSimpleActionAt_subscheme`: for a group `k`-scheme `G` acting on a
  `B`-submanifold `Z` of the last scheme `W_n` of a cobordant sequence through a morphism
  `φ : G ⟶ T_n`, compatibly with the inclusion `Z ⟶ W_n`, the action of `G` on
  `(Z, D_Z, f|_Z)` is simple at every closed point.

## Implementation notes

* The submanifold `Z` is given by its ideal sheaf `H`, with underlying scheme `H.subscheme`,
  inclusion `H.subschemeι`, structure morphism `f|_Z = H.subschemeι ≫ f_n` and boundary
  `D_Z = (D_{W_n}.comap H.subschemeι).radical`.
* The torus `T_n` of a cobordant sequence is a monoid object of `Over (Spec k)`, while simplicity
  of an action is defined for group objects, whose stabilizers are subgroups. The statement is
  therefore made for any group object `G` with a morphism `φ : G ⟶ T_n` and an action of `G` on
  `Z` for which the inclusion is equivariant: `g · z = φ(g) · z` in `W_n`. [AK00] treats the
  case `G = T_n` with its group structure and `φ = 𝟙`. Since `H.subschemeι` is a monomorphism,
  the action of `G` on `Z` is determined by this condition, and for `φ = 𝟙` such an action exists
  exactly when `Z` is `T_n`-stable; so this condition is the `T_n`-stability of `Z` together with
  the restricted action. That `φ` is a morphism of monoids is not needed.
* [AK00] works over `ℂ`; here `k` is any algebraically closed field of characteristic zero and
  `(B, D_B)` is an SNC base (`IsSNCBase`). Closed points of `Z` are its `k`-points.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section SubmanifoldSimpleHelpers

/-! ### Henselizations -/

private theorem hens_henselian_sm (R : Type*) {Rh : Type*} [CommRing R] [IsLocalRing R]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh] : HenselianLocalRing Rh :=
  IsLocalRing.IsHenselization.henselian R (IsLocalRing.ResidueField R)

private theorem isLocalHom_of_comp_alg_sm {R Rh : Type*} [CommRing R] [IsLocalRing R]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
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

/-- Uniqueness in the universal property of the henselization. -/
private theorem hens_hom_ext_sm {R T Rh : Type*} [CommRing R] [IsLocalRing R] [CommRing Rh]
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
  have := h1.trans h2.symm
  ext x
  exact congrArg (fun F : Rh →ₐ[R] T => F x) this

/-- A local homomorphism from a local ring to a henselian local ring extends along a
henselization. -/
private theorem exists_hom_of_isHenselization_sm {R : Type*} [CommRing R] [IsLocalRing R]
    {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rh]
    {T : Type*} [CommRing T] [IsLocalRing T]
    [HenselianLocalRing T] (f : R →+* T) [IsLocalHom f] :
    ∃ g : Rh →+* T, g.comp (algebraMap R Rh) = f ∧ IsLocalHom g := by
  letI : Algebra R T := f.toAlgebra
  haveI : IsLocalHom (algebraMap R Rh) :=
    IsLocalRing.IsHenselization.isLocalHom (L := IsLocalRing.ResidueField R)
  haveI : IsLocalHom (algebraMap R T) := inferInstanceAs (IsLocalHom f)
  have hind := IsLocalRing.IsHenselization.ind_etale (R := R) (IsLocalRing.ResidueField R)
    (Rh := Rh)
  have hres := (IsLocalRing.IsHenselization.residueField_map_bijective (R := R) (Rh := Rh)).2
  let g : Rh →ₐ[R] T := HenselianLocalRing.indEtaleAlgHom hind hres
  have hg : IsLocalHom g := HenselianLocalRing.isLocalHom_indEtaleAlgHom hind hres
  refine ⟨g.toRingHom, ?_, ?_⟩
  · ext r
    exact g.commutes r
  · exact (Helpers_lem_tzn1_cb_henselization_etale.isLocalHom_algHom_iff g).1 hg

/-- A commutative square of schemes gives a commutative square of stalks, up to the canonical
identifications of stalks at equal points. -/
private theorem stalk_square_sm {P Hs W' Ux' : Scheme.{u}} (φ2 : P ⟶ Hs) (ιH : Hs ⟶ W')
    (ιI : P ⟶ Ux') (φ1 : Ux' ⟶ W') (hsq : φ2 ≫ ιH = ιI ≫ φ1) {y2 : P} {y : Hs}
    (hy : φ2 y2 = y) (hx : φ1 (ιI y2) = ιH y) (t : W'.presheaf.stalk (ιH y)) :
    (φ2.stalkMap y2).hom ((Hs.presheaf.stalkCongr (.of_eq hy)).inv.hom ((ιH.stalkMap y).hom t)) =
      (ιI.stalkMap y2).hom ((φ1.stalkMap (ιI y2)).hom
        ((W'.presheaf.stalkCongr (.of_eq hx)).inv.hom t)) := by
  subst hy
  have h1 := Scheme.Hom.stalkMap_congr_hom (φ2 ≫ ιH) (ιI ≫ φ1) hsq y2
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at h1
  have h2 := congrArg (fun g => g.hom t) h1
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  have h3 : (Hs.presheaf.stalkCongr (.of_eq (rfl : φ2 y2 = φ2 y2))).inv.hom = RingHom.id _ := by
    ext t
    simp [TopCat.Presheaf.stalkCongr]
  rw [h3, RingHom.id_apply]
  refine Eq.trans h2 ?_
  rfl

/-- The stalk maps of a morphism `A` of `Z` and `A'` of `X` with `A ≫ ι = ι ≫ A'` commute with the
stalk map of `ι`, after the identifications of stalks at fixed points. -/
private theorem stalk_comm_sm {Z X : Scheme.{u}} (ι : Z ⟶ X) (A : Z ⟶ Z) (A' : X ⟶ X)
    (hsq : A ≫ ι = ι ≫ A') (z : Z) (hA : A z = z) (hA' : A' (ι z) = ι z)
    (t : X.presheaf.stalk (ι z)) :
    ((Z.presheaf.stalkCongr (.of_eq hA.symm)).hom ≫ A.stalkMap z).hom ((ι.stalkMap z).hom t) =
      (ι.stalkMap z).hom
        (((X.presheaf.stalkCongr (.of_eq hA'.symm)).hom ≫ A'.stalkMap (ι z)).hom t) := by
  have h := stalk_square_sm A ι ι A' hsq hA hA' t
  have e1 : (Z.presheaf.stalkCongr (.of_eq hA)).inv = (Z.presheaf.stalkCongr (.of_eq hA.symm)).hom := by
    rw [TopCat.Presheaf.stalkCongr_inv, TopCat.Presheaf.stalkCongr_hom]
  have e2 : (X.presheaf.stalkCongr (.of_eq hA')).inv =
      (X.presheaf.stalkCongr (.of_eq hA'.symm)).hom := by
    rw [TopCat.Presheaf.stalkCongr_inv, TopCat.Presheaf.stalkCongr_hom]
  rw [e1, e2] at h
  simpa using h

/-! ### Log smooth schemes are locally of finite type -/

/-- The base chart morphism `V ⟶ 𝔸^r`. -/
private noncomputable def baseChartMap_sm {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

/-- The structure morphism `𝔸^r ⟶ Spec k`. -/
private noncomputable abbrev affineSpaceToBase_sm {k : Type u} [Field k] (r : ℕ) :
    Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))

private theorem baseChartMap_comp_sm {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    baseChartMap_sm sB V u ≫ affineSpaceToBase_sm r = V.ι ≫ sB := by
  have h1 : (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) ≫
      CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop := by
    ext x
    simp [MvPolynomial.algebraMap_eq]
  dsimp only [baseChartMap_sm, affineSpaceToBase_sm]
  rw [Category.assoc]
  erw [← Spec.map_comp]
  erw [h1]
  rw [Spec.map_comp]
  exact (by
    intro X R s
    rw [← Scheme.toSpecΓ_naturality_assoc]
    simp : ∀ (X : Scheme.{u}) (R : CommRingCat.{u}) (s : X ⟶ Spec R),
      X.toSpecΓ ≫ Spec.map (s.appTop) ≫ Spec.map (Scheme.ΓSpecIso R).inv = s) _ _ _

private theorem locallyOfFiniteType_affineSpaceToBase_sm {k : Type u} [Field k] (r : ℕ) :
    LocallyOfFiniteType (affineSpaceToBase_sm.{u} (k := k) r) := by
  rw [affineSpaceToBase_sm, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

private theorem locallyOfFiniteType_ι_comp_sm {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V))
    {DB : Mori.Divisor B} {b : B}
    (hV : IsBaseChart sB DB b V u) : LocallyOfFiniteType (V.ι ≫ sB) := by
  haveI : Smooth (baseChartMap_sm sB V u) := hV.smooth
  rw [← baseChartMap_comp_sm sB V u]
  haveI h1 : LocallyOfFinitePresentation (baseChartMap_sm sB V u) := inferInstance
  haveI h1' : LocallyOfFiniteType (baseChartMap_sm sB V u) := inferInstance
  haveI h2 := locallyOfFiniteType_affineSpaceToBase_sm.{u} (k := k) r
  exact locallyOfFiniteType_comp _ _

/-- The source of a toroidal chart is locally of finite type over `k`. -/
private theorem locallyOfFiniteType_chart_sm {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) :
    LocallyOfFiniteType ((c.φ ≫ f) ≫ sB) := by
  haveI := c.etale_ψ
  haveI := locallyOfFiniteType_ι_comp_sm sB c.V c.u c.isBaseChart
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

/-- A log smooth scheme over an SNC base is locally of finite type over the base field. -/
private theorem locallyOfFiniteType_of_logSmooth_sm {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) :
    LocallyOfFiniteType (f ≫ sB) := by
  rw [LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget.iff_forall_exists_etale_neighborhood]
  intro w
  obtain ⟨c⟩ := hW.nonempty_toroidalChartOverBase w
  obtain ⟨x, hx⟩ := c.mem_range
  haveI := c.etale_φ
  refine ⟨c.U, Spec (.of k), c.φ, 𝟙 _, (c.φ ≫ f) ≫ sB, x, c.etale_φ, inferInstance, hx, ?_,
    locallyOfFiniteType_chart_sm c⟩
  simp

/-- Every scheme of a cobordant sequence is log smooth. -/
private theorem isLogSmoothOver_of_seq {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogSmoothOver sB DB fX DX := by
  cases S with
  | nil hW => exact hW
  | snoc _ _ _ _ _ _ _ _ _ _ _ _ hX' _ => exact hX'

/-- A `k`-morphism between schemes locally of finite type over `k` sends closed points to closed
points. -/
private theorem isClosed_image_of_lft_sm {k : Type u} [Field k] {S S' : Scheme.{u}}
    (sS : S ⟶ Spec (.of k)) (sS' : S' ⟶ Spec (.of k)) [LocallyOfFiniteType sS]
    [LocallyOfFiniteType sS'] (h : S' ⟶ S) (hh : h ≫ sS = sS') (s' : S')
    (hs' : IsClosed ({s'} : Set S')) : IsClosed ({h s'} : Set S) := by
  have hc : LocallyOfFiniteType (h ≫ sS) := by
    rw [hh]
    infer_instance
  have : LocallyOfFiniteType h := @LocallyOfFiniteType.of_comp _ _ _ h sS hc
  have : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace sS
  exact h.closePoints_subset_preimage_closedPoints hs'

end SubmanifoldSimpleHelpers

/-- Let `Z` (with ideal sheaf `H`) be a `B`-submanifold of the last scheme `W_n` of a cobordant
sequence over an SNC base, and let a group `k`-scheme `G` act on `Z` through a morphism
`φ : G ⟶ T_n`, i.e. so that the inclusion `Z ⟶ W_n` is equivariant (for `G = T_n` and `φ = 𝟙`
this is the action of `T_n` on a `T_n`-stable `Z`). Then the action of `G` on `Z` is simple
with respect to the boundary `D_Z = (D_{W_n} ∩ Z)_red` at every closed point of `Z`. -/
@[mmp "lem_tzn1_qt_submanifold_simple"]
public theorem CobordantSequence.isSimpleActionAt_subscheme {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (hB : IsSNCBase sB DB) {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    {H : X.IdealSheafData} {m : ℕ} (hH : IsSubmanifoldOverBase sB DB fX DX H m)
    (G : Over (Spec (.of k))) [GrpObj G]
    (φ : G ⟶ (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X)
    [ModObj G (Over.mk ((H.subschemeι ≫ fX) ≫ sB))]
    (hZ : ModObj.smul (M := G) (X := Over.mk ((H.subschemeι ≫ fX) ≫ sB)) ≫
        Over.homMk (V := Over.mk (fX ≫ sB)) H.subschemeι =
      (φ ⊗ₘ Over.homMk (V := Over.mk (fX ≫ sB)) H.subschemeι) ≫ act.smul)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk ((H.subschemeι ≫ fX) ≫ sB)) :
    IsSimpleActionAt G ((H.subschemeι ≫ fX) ≫ sB) (DX.comap H.subschemeι).radical x := by
  haveI : LocallyOfFiniteType sB := hB.isVariety.toLocallyOfFiniteType
  have hlog : IsLogSmoothOver sB DB fX DX := isLogSmoothOver_of_seq S
  haveI hlftX : LocallyOfFiniteType (fX ≫ sB) := locallyOfFiniteType_of_logSmooth_sm hlog
  haveI hlftZ : LocallyOfFiniteType ((H.subschemeι ≫ fX) ≫ sB) := by
    rw [Category.assoc]
    haveI : LocallyOfFiniteType H.subschemeι := inferInstance
    exact locallyOfFiniteType_comp _ _
  have hS := CobordantSequence.isSimpleAction hB S
  have hzc : IsClosed ({x.left (IsLocalRing.closedPoint k)} : Set H.subscheme) := by
    have := isClosed_image_of_lft_sm ((H.subschemeι ≫ fX) ≫ sB) (𝟙 (Spec (.of k))) x.left
      (by simpa using Over.w x) (IsLocalRing.closedPoint k) (IsLocalRing.isClosed_singleton_closedPoint k)
    exact this
  unfold IsSimpleActionAt
  intro g hgx
  intro hg
  set z : H.subscheme := x.left (IsLocalRing.closedPoint k) with hz
  intro Rh _ _ _ _ σ hσ 𝔭 h𝔭
  have hιc : IsClosed ({H.subschemeι z} : Set X) := by
    have hce : Topology.IsClosedEmbedding H.subschemeι := Scheme.Hom.isClosedEmbedding _
    have := hce.isClosedMap _ hzc
    rwa [Set.image_singleton] at this
  obtain ⟨Hw, _, _, _, hHw⟩ := IsLocalRing.exists_isHenselization_residueField
    (X.presheaf.stalk (H.subschemeι z))
  haveI := hHw
  haveI : HenselianLocalRing Hw := hens_henselian_sm (X.presheaf.stalk (H.subschemeι z))
  haveI : HenselianLocalRing Rh := hens_henselian_sm (H.subscheme.presheaf.stalk z)
  haveI : IsLocalHom (algebraMap (H.subscheme.presheaf.stalk z) Rh) :=
    IsLocalRing.IsHenselization.isLocalHom
      (L := IsLocalRing.ResidueField (H.subscheme.presheaf.stalk z))
  haveI : IsLocalHom (algebraMap (X.presheaf.stalk (H.subschemeι z)) Hw) :=
    IsLocalRing.IsHenselization.isLocalHom
      (L := IsLocalRing.ResidueField (X.presheaf.stalk (H.subschemeι z)))
  obtain ⟨π, hπ, hπl⟩ := exists_hom_of_isHenselization_sm (Rh := Hw)
    ((algebraMap (H.subscheme.presheaf.stalk z) Rh).comp (H.subschemeι.stalkMap z).hom)
  have hbr := hlog.branches_radical_comap_subschemeι_eq_image_map hH hzc Hw Rh π hπ
  rw [hbr] at h𝔭
  obtain ⟨𝔮, h𝔮, rfl⟩ := h𝔭
  set Ag : H.subscheme ⟶ H.subscheme :=
    (lift (toUnit (Over.mk ((H.subschemeι ≫ fX) ≫ sB)) ≫ g) (𝟙 _) ≫
      ModObj.smul (M := G) (X := Over.mk ((H.subschemeι ≫ fX) ≫ sB))).left with hAg
  set At : X ⟶ X :=
    (lift (toUnit (Over.mk (fX ≫ sB)) ≫ g ≫ φ) (𝟙 _) ≫
      ModObj.smul (M := (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X)
        (X := Over.mk (fX ≫ sB))).left with hAt
  have hsq : Ag ≫ H.subschemeι = H.subschemeι ≫ At := by
    have key : lift (toUnit (Over.mk ((H.subschemeι ≫ fX) ≫ sB)) ≫ g) (𝟙 _) ≫
        (φ ⊗ₘ Over.homMk (V := Over.mk (fX ≫ sB)) H.subschemeι) =
        Over.homMk (V := Over.mk (fX ≫ sB)) H.subschemeι ≫
          lift (toUnit (Over.mk (fX ≫ sB)) ≫ g ≫ φ) (𝟙 _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have h1 : (lift (toUnit (Over.mk ((H.subschemeι ≫ fX) ≫ sB)) ≫ g) (𝟙 _) ≫
        ModObj.smul (M := G) (X := Over.mk ((H.subschemeι ≫ fX) ≫ sB)) ≫
          Over.homMk (V := Over.mk (fX ≫ sB)) H.subschemeι) =
        (lift (toUnit (Over.mk ((H.subschemeι ≫ fX) ≫ sB)) ≫ g) (𝟙 _) ≫
          (φ ⊗ₘ Over.homMk (V := Over.mk (fX ≫ sB)) H.subschemeι) ≫ act.smul) :=
      congrArg (fun q => lift (toUnit (Over.mk ((H.subschemeι ≫ fX) ≫ sB)) ≫ g) (𝟙 _) ≫ q) hZ
    have h1' : (lift (toUnit (Over.mk ((H.subschemeι ≫ fX) ≫ sB)) ≫ g) (𝟙 _) ≫
        ModObj.smul (M := G) (X := Over.mk ((H.subschemeι ≫ fX) ≫ sB))) ≫
          Over.homMk (V := Over.mk (fX ≫ sB)) H.subschemeι =
        (Over.homMk (V := Over.mk (fX ≫ sB)) H.subschemeι ≫
          lift (toUnit (Over.mk (fX ≫ sB)) ≫ g ≫ φ) (𝟙 _)) ≫ act.smul := by
      exact (Category.assoc _ _ _).trans (h1.trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ act.smul) key)))
    have h2 := congrArg (fun q => q.left) h1'
    rw [hAg, hAt]
    simpa only [Over.comp_left, Over.homMk_left, Category.assoc] using h2
  have hA : Ag z = z := hg
  have hA' : At (H.subschemeι z) = H.subschemeι z := by
    have := congrArg (fun q => q z) hsq
    simp only [Scheme.Hom.comp_apply] at this
    rw [hA] at this
    exact this.symm
  set τ : X.presheaf.stalk (H.subschemeι z) →+* X.presheaf.stalk (H.subschemeι z) :=
    ((X.presheaf.stalkCongr (.of_eq hA'.symm)).hom ≫ At.stalkMap (H.subschemeι z)).hom with hτ
  set τZ : H.subscheme.presheaf.stalk z →+* H.subscheme.presheaf.stalk z :=
    ((H.subscheme.presheaf.stalkCongr (.of_eq hA.symm)).hom ≫ Ag.stalkMap z).hom with hτZ
  haveI hτl : IsLocalHom τ := by
    rw [hτ]
    simp only [CommRingCat.hom_comp]
    infer_instance
  haveI hτZl : IsLocalHom τZ := by
    rw [hτZ]
    simp only [CommRingCat.hom_comp]
    infer_instance
  have hσ' : σ.comp (algebraMap (H.subscheme.presheaf.stalk z) Rh) =
      (algebraMap (H.subscheme.presheaf.stalk z) Rh).comp τZ := hσ
  obtain ⟨σ', hσ'1, hσ'l⟩ := exists_hom_of_isHenselization_sm (Rh := Hw)
    ((algebraMap (X.presheaf.stalk (H.subschemeι z)) Hw).comp τ)
  haveI := hσ'l
  haveI : IsLocalHom σ := isLocalHom_of_comp_alg_sm σ τZ hσ'
  have hcomm : σ.comp π = π.comp σ' := by
    refine hens_hom_ext_sm (R := X.presheaf.stalk (H.subschemeι z)) (T := Rh) _ _ ?_
    refine RingHom.ext fun t => ?_
    have a1 := RingHom.congr_fun hπ t
    have a2 := RingHom.congr_fun hσ'1 t
    have a3 := RingHom.congr_fun hπ (τ t)
    have a4 := RingHom.congr_fun hσ' ((H.subschemeι.stalkMap z).hom t)
    have a5 : τZ ((H.subschemeι.stalkMap z).hom t) = (H.subschemeι.stalkMap z).hom (τ t) :=
      stalk_comm_sm H.subschemeι Ag At hsq z hA hA' t
    simp only [RingHom.comp_apply] at a1 a2 a3 a4 ⊢
    rw [a1, a4, a5, a2, a3]
  have hS' := hS.map_branches (H.subschemeι z) hιc (g ≫ φ) hA' Hw σ' hσ'1 𝔮 h𝔮
  rw [Ideal.map_map, hcomm, ← Ideal.map_map, hS']

end MMP
