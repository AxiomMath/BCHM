module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.MaximalOrderAttained
public import MMP.AlgebraicGeometry.Morphisms.Smooth.RegularParametersCharZero

/-!
Helpers of card `lem_tsr_snc_chart_exists`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_snc_chart_exists` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_snc_chart_exists

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing KaehlerDifferential TensorProduct
open MMP.Mori



/-- Linear independence of differentials is unchanged when the base is replaced by an algebra
that is isomorphic to it. -/
theorem linearIndependent_tmul_D_of_bijective {k R₀ A : Type*} [CommRing k]
    [CommRing R₀] [CommRing A] [IsLocalRing A] [Algebra k R₀] [Algebra R₀ A] [Algebra k A]
    [IsScalarTower k R₀ A] (hk : Function.Bijective (algebraMap k R₀)) {ι : Type*} (a : ι → A)
    (h : LinearIndependent (ResidueField A) (fun i => (1 : ResidueField A) ⊗ₜ[A] D k A (a i))) :
    LinearIndependent (ResidueField A) (fun i => (1 : ResidueField A) ⊗ₜ[A] D R₀ A (a i)) := by
  have : Algebra.FormallyUnramified k R₀ :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId k R₀) hk.2
  have : Subsingleton Ω[R₀⁄k] := (Algebra.formallyUnramified_iff k R₀).mp this
  have hbij : Function.Bijective (KaehlerDifferential.map k R₀ A A) := by
    refine ⟨?_, KaehlerDifferential.map_surjective k R₀ A⟩
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, hy⟩ := (KaehlerDifferential.exact_mapBaseChange_map k R₀ A x).mp hx
    rw [← hy, Subsingleton.elim y 0, map_zero]
  let e : Ω[A⁄k] ≃ₗ[A] Ω[A⁄R₀] := LinearEquiv.ofBijective (KaehlerDifferential.map k R₀ A A) hbij
  let e' := e.baseChange A (ResidueField A)
  have hcomp : (fun i => (1 : ResidueField A) ⊗ₜ[A] D R₀ A (a i)) =
      e' ∘ (fun i => (1 : ResidueField A) ⊗ₜ[A] D k A (a i)) := by
    funext i
    change _ = (1 : ResidueField A) ⊗ₜ[A] KaehlerDifferential.map k R₀ A A (D k A (a i))
    rw [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hcomp]
  exact h.map' e'.toLinearMap (LinearMap.ker_eq_bot.mpr e'.injective)


/-- The germ at `x` of the restriction `W.topIso.inv s` to the open subscheme `W` is the
image of the germ of `s` under the stalk isomorphism. -/
theorem germ_topIso_inv {B : Scheme.{u}} (W : B.Opens) (x : W) (s : Γ(B, W)) :
    (W.toScheme.presheaf.germ ⊤ x trivial).hom (W.topIso.inv.hom s) =
      ((W.stalkIso x).inv).hom ((B.presheaf.germ W x.1 x.2).hom s) := by
  rw [← Scheme.Opens.germ_stalkIso_inv W ⊤ x trivial, Scheme.Opens.topIso_inv]
  exact congrArg (fun y => ((W.stalkIso x).inv).hom y)
    (TopCat.Presheaf.germ_res_apply B.presheaf (eqToHom (Scheme.Opens.ι_image_top W)) x.1 _ s)

/-- Restricting a section over `W` to the open subscheme `V ⊆ W` commutes with `topIso`. -/
theorem appTop_homOfLE_topIso_inv {B : Scheme.{u}} (W V : B.Opens) (hVW : V ≤ W)
    (s : Γ(B, W)) :
    (Scheme.homOfLE B hVW).appTop.hom (W.topIso.inv.hom s) =
      V.topIso.inv.hom ((B.presheaf.map (homOfLE hVW).op).hom s) := by
  rw [Scheme.Opens.topIso_inv, Scheme.Opens.topIso_inv]
  have h1 := Scheme.homOfLE_app (X := B) hVW ⊤
  have h2 : (Scheme.homOfLE B hVW).appTop = Scheme.Hom.app (B.homOfLE hVW) ⊤ := rfl
  rw [h2, h1]
  change (B.presheaf.map _).hom ((B.presheaf.map _).hom s) =
    (B.presheaf.map _).hom ((B.presheaf.map _).hom s)
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
  erw [← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- Smoothness of the coordinate map passes to an open subscheme contained in the smooth
locus. -/
theorem smooth_homOfVector_restrict {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (W V : B.Opens) (hVW : V ≤ W) (U₂ : W.toScheme.Opens)
    (hV : ∀ y : V, (⟨y.1, hVW y.2⟩ : W) ∈ U₂) {σ : Type u} (s : σ → Γ(B, W))
    (hsm : Smooth (U₂.ι ≫ AffineSpace.homOfVector (W.ι ≫ sB) (fun a => W.topIso.inv.hom (s a)))) :
    Smooth (AffineSpace.homOfVector (V.ι ≫ sB)
      (fun a => V.topIso.inv.hom ((B.presheaf.map (homOfLE hVW).op).hom (s a)))) := by
  let r := Scheme.homOfLE B hVW
  have hr : Set.range r ⊆ Set.range U₂.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have e : r y = (⟨y.1, hVW y.2⟩ : W) := Subtype.ext (Scheme.homOfLE_apply hVW y)
    exact e ▸ hV y
  let l := IsOpenImmersion.lift U₂.ι r hr
  have hl : l ≫ U₂.ι = r := IsOpenImmersion.lift_fac _ _ hr
  haveI : IsOpenImmersion (l ≫ U₂.ι) := by rw [hl]; infer_instance
  haveI : IsOpenImmersion l := IsOpenImmersion.of_comp l U₂.ι
  have key : AffineSpace.homOfVector (V.ι ≫ sB)
      (fun a => V.topIso.inv.hom ((B.presheaf.map (homOfLE hVW).op).hom (s a))) =
      l ≫ U₂.ι ≫ AffineSpace.homOfVector (W.ι ≫ sB) (fun a => W.topIso.inv.hom (s a)) := by
    rw [← Category.assoc, hl, AffineSpace.comp_homOfVector, ← Category.assoc,
      Scheme.homOfLE_ι]
    congr 1
    funext a
    exact (appTop_homOfLE_topIso_inv W V hVW (s a)).symm
  rw [key]
  haveI := hsm
  infer_instance


open Scheme in
/-- The scheme-theoretic preimage of an ideal sheaf generated by `f` on an open `V` is the closed
subscheme of `V` cut out by `f`. -/
theorem comap_ι_idealSheaf_eq_ofIdealTop {X : Scheme.{u}} (I : X.IdealSheafData)
    (V : X.Opens) (f : Γ(X, V))
    (hf : ∀ (W : X.affineOpens) (hWV : W.1 ≤ V),
      I.ideal W = Ideal.span {(X.presheaf.map (homOfLE hWV).op).hom f}) :
    I.comap V.ι = IdealSheafData.ofIdealTop (Ideal.span {(V.topIso.inv).hom f}) := by
  refine IdealSheafData.ext (funext fun U => ?_)
  rw [IdealSheafData.ideal_comap_of_isOpenImmersion, IdealSheafData.ofIdealTop_ideal]
  have hle : V.ι ''ᵁ U.1 ≤ V := by
    rintro _ ⟨y, _, rfl⟩; exact y.2
  rw [hf _ hle, Ideal.map_span, Set.image_singleton]
  have key : (Hom.appIso V.ι U.1).inv.hom ((V.toScheme.presheaf.map (homOfLE le_top).op).hom
      (V.topIso.inv.hom f)) = (X.presheaf.map (homOfLE hle).op).hom f := by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
    simp only [Opens.topIso_inv, eqToHom_op, homOfLE_leOfHom, Opens.toScheme_presheaf_map,
      Quiver.Hom.unop_op, Hom.opensFunctor_map_homOfLE, Opens.ι_appIso, Iso.refl_inv]
    erw [Category.comp_id, ← Functor.map_comp]
    rfl
  have hb : Function.Bijective (Hom.appIso V.ι U.1).inv.hom :=
    ConcreteCategory.bijective_of_isIso (Hom.appIso V.ι U.1).inv
  rw [← key, ← Set.image_singleton (f := (Hom.appIso V.ι U.1).inv.hom), ← Ideal.map_span,
    Ideal.comap_map_of_bijective _ hb]

open Scheme in
/-- The preimage of the support of an ideal sheaf generated by `f` on `V` is `V(f)`. -/
theorem preimage_support_eq_zeroLocus {X : Scheme.{u}} (I : X.IdealSheafData)
    (V : X.Opens) (f : Γ(X, V))
    (hf : ∀ (W : X.affineOpens) (hWV : W.1 ≤ V),
      I.ideal W = Ideal.span {(X.presheaf.map (homOfLE hWV).op).hom f}) :
    V.ι.base ⁻¹' (I.support : Set X) = V.toScheme.zeroLocus {(V.topIso.inv).hom f} := by
  have h := congrArg (fun J : V.toScheme.IdealSheafData => (J.support : Set V.toScheme))
    (comap_ι_idealSheaf_eq_ofIdealTop I V f hf)
  simp only [IdealSheafData.support_comap, IdealSheafData.coe_support_ofIdealTop,
    zeroLocus_span] at h
  exact h

/-- A point lies in the basic open of a finite product iff it lies in each basic open. -/
theorem mem_basicOpen_prod {Y : Scheme.{u}} {m : ℕ} (z : Fin m → Γ(Y, ⊤)) (p : Y) :
    p ∈ Y.basicOpen (∏ j, z j) ↔ ∀ j, p ∈ Y.basicOpen (z j) := by
  classical
  have : ∀ s : Finset (Fin m),
      p ∈ Y.basicOpen (∏ j ∈ s, z j) ↔ ∀ j ∈ s, p ∈ Y.basicOpen (z j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.prod_insert ha, Scheme.basicOpen_mul, ih]
  simpa using this Finset.univ

/-- The zero locus of a product is the union of the zero loci of the factors. -/
theorem zeroLocus_prod_eq_iUnion {Y : Scheme.{u}} {m : ℕ} (z : Fin m → Γ(Y, ⊤)) :
    Y.zeroLocus {∏ j, z j} = ⋃ j, Y.zeroLocus {z j} := by
  ext p
  simp only [Scheme.mem_zeroLocus_iff, Set.mem_singleton_iff, forall_eq, Set.mem_iUnion,
    mem_basicOpen_prod]
  exact not_forall


end Helpers_lem_tsr_snc_chart_exists
