module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.MaximalOrderAttained
public import MMP.AlgebraicGeometry.Morphisms.Smooth.RegularParametersCharZero
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChartExistsAux
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
Helpers of card `lem_tzn1_base_chart_exists`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_base_chart_exists` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_base_chart_exists

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing KaehlerDifferential TensorProduct
open MMP.Mori









/-- The morphism `X ⟶ Spec k[σ]` given by sections `v` is, up to the canonical isomorphism of
`Spec k[σ]` with affine space, the morphism `AffineSpace.homOfVector`. -/
theorem toSpecΓ_comp_eval₂_comp_specIso_inv {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) {σ : Type u} (v : σ → Γ(X, ⊤)) :
    (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom v))) ≫ (AffineSpace.SpecIso σ (.of k)).inv
      = AffineSpace.homOfVector f v := by
  apply AffineSpace.hom_ext
  · rw [AffineSpace.homOfVector_over, Category.assoc, AffineSpace.SpecIso_inv_over,
      Category.assoc, ← Spec.map_comp]
    have : CommRingCat.ofHom (MvPolynomial.C : (CommRingCat.of k) →+* MvPolynomial σ k) ≫
        CommRingCat.ofHom (MvPolynomial.eval₂Hom
          ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom v) =
        (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop := by
      ext a; simp
    rw [this, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  · intro i
    set φ : CommRingCat.of (MvPolynomial σ k) ⟶ Γ(X, ⊤) := CommRingCat.ofHom (MvPolynomial.eval₂Hom
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom v) with hφ
    have h := congrArg (fun g => g.hom (MvPolynomial.X i : MvPolynomial σ k))
      (Scheme.ΓSpecIso_inv_naturality φ)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.SpecIso_inv_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      Scheme.toSpecΓ_appTop]
    erw [← h]
    simp [hφ]

/-- Smoothness of the morphism `X ⟶ Spec k[σ]` given by sections `v` follows from smoothness of
the corresponding morphism to affine space. -/
theorem smooth_toSpecΓ_comp_eval₂ {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) {σ : Type u} (v : σ → Γ(X, ⊤))
    (h : Smooth (AffineSpace.homOfVector f v)) :
    Smooth (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom v))) := by
  have e := toSpecΓ_comp_eval₂_comp_specIso_inv f v
  have : X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom v)) =
      AffineSpace.homOfVector f v ≫ (AffineSpace.SpecIso σ (.of k)).hom := by
    rw [← e]; simp
  rw [this]
  infer_instance

theorem closure_range_singleFinsupp (r : ℕ) :
    AddSubmonoid.closure (Set.range fun i : ULift.{u} (Fin r) =>
      (Finsupp.single i 1 : ULift.{u} (Fin r) →₀ ℕ)) = ⊤ := by
  refine top_unique fun f _ => ?_
  have : f = f.sum fun i n => n • (Finsupp.single i 1 : ULift.{u} (Fin r) →₀ ℕ) := by
    conv_lhs => rw [← Finsupp.sum_single f]
    refine Finsupp.sum_congr fun i _ => ?_
    simp [Finsupp.smul_single]
  rw [this]
  exact AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _
    (AddSubmonoid.subset_closure (Set.mem_range_self i)) _

/-- The monomial `x₁ ⋯ x_r` of `k[ℕ^r]`, a generator of the ideal of the toric boundary. -/
noncomputable def toricMonomial (k : Type u) [Field k] (r : ℕ) :
    AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ) :=
  AddMonoidAlgebra.of' k (ULift.{u} (Fin r) →₀ ℕ)
    (∑ i : ULift.{u} (Fin r), (Finsupp.single i 1 : ULift.{u} (Fin r) →₀ ℕ))


theorem toricMonomial_eq_prod_X {k : Type u} [Field k] (r : ℕ) :
    (toricMonomial k r : MvPolynomial (ULift.{u} (Fin r)) k) =
      ∏ i : ULift.{u} (Fin r), MvPolynomial.X i := by
  have := Helpers_lem_tsr_res2_chart_boundary_ideal.prod_single_aux' (k := k)
    (Finset.univ : Finset (ULift.{u} (Fin r)))
    (fun i : ULift.{u} (Fin r) => (Finsupp.single i 1 : ULift.{u} (Fin r) →₀ ℕ))
  exact this.symm



/-- Membership in the zero locus of a section over an open `V`, for a point of `V`, can be tested
in the open subscheme `V`. -/
theorem mem_zeroLocus_iff_of_mem {B : Scheme.{u}} (V : B.Opens) (f : Γ(B, V))
    (x : V.toScheme) :
    x.1 ∈ B.zeroLocus {f} ↔ x ∈ V.toScheme.zeroLocus {V.topIso.inv.hom f} := by
  rw [Scheme.mem_zeroLocus_iff, Scheme.mem_zeroLocus_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [Scheme.mem_basicOpen B f x.1 x.2,
    Scheme.mem_basicOpen V.toScheme (U := (⊤ : V.toScheme.Opens)) _ x trivial,
    Helpers_lem_tsr_snc_chart_exists.germ_topIso_inv V x f]
  refine not_congr ⟨fun h => h.map ((V.stalkIso x).inv.hom), fun h => ?_⟩
  have := h.map ((V.stalkIso x).hom.hom)
  rwa [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply] at this

end Helpers_lem_tzn1_base_chart_exists
