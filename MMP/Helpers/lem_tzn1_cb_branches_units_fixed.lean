module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_cb_branches_units_fixed`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_cb_branches_units_fixed` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_cb_branches_units_fixed

universe u v₁ v₂

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




/-- The base chart morphism `V ⟶ 𝔸^r`. -/
noncomputable def baseChartMap_uf {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

/-- The structure morphism `𝔸^r ⟶ Spec k`. -/
noncomputable abbrev affineSpaceToBase_uf {k : Type u} [Field k] (r : ℕ) :
    Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))

theorem baseChartMap_comp_uf {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    baseChartMap_uf sB V u ≫ affineSpaceToBase_uf r = V.ι ≫ sB := by
  have h1 : (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) ≫
      CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop := by
    ext x
    simp [MvPolynomial.algebraMap_eq]
  dsimp only [baseChartMap_uf, affineSpaceToBase_uf]
  rw [Category.assoc]
  erw [← Spec.map_comp]
  erw [h1]
  rw [Spec.map_comp]
  exact (by
    intro X R s
    rw [← Scheme.toSpecΓ_naturality_assoc]
    simp : ∀ (X : Scheme.{u}) (R : CommRingCat.{u}) (s : X ⟶ Spec R),
      X.toSpecΓ ≫ Spec.map (s.appTop) ≫ Spec.map (Scheme.ΓSpecIso R).inv = s) _ _ _

theorem locallyOfFiniteType_affineSpaceToBase_uf {k : Type u} [Field k] (r : ℕ) :
    LocallyOfFiniteType (affineSpaceToBase_uf.{u} (k := k) r) := by
  rw [affineSpaceToBase_uf, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance



/-- If `g` is bijective and `ϑ` multiplies each generator of `span (g⁻¹ S)` by a unit, then
`ϑ` fixes the preimage under `g` of `span S`. -/
theorem map_eq_self_of_comap_span_uf {R R' : Type*} [CommRing R] [CommRing R']
    (g : R →+* R') (hg : Function.Bijective g) (ϑ : R ≃+* R) (S : Set R')
    (h : ∀ s ∈ S, ∀ y, g y = s → ∃ ε : Rˣ, ϑ y = ε * y) :
    Ideal.map ϑ ((Ideal.span S).comap g) = (Ideal.span S).comap g := by
  set T : Set R := {y | g y ∈ S} with hT
  have hS : S ⊆ g '' T := by
    intro s hs
    obtain ⟨y, hy⟩ := hg.2 s
    exact ⟨y, by simpa [hT, hy] using hs, hy⟩
  have hspan : (Ideal.span S).comap g = Ideal.span T := by
    have : Ideal.span S = Ideal.map g (Ideal.span T) := by
      rw [Ideal.map_span]
      apply le_antisymm
      · exact Ideal.span_mono hS
      · exact Ideal.span_le.2 (by rintro _ ⟨y, hy, rfl⟩; exact Ideal.subset_span hy)
    rw [this, Ideal.comap_map_of_bijective g hg]
  rw [hspan]
  have hmap : Ideal.map ϑ (Ideal.span T) = Ideal.span (ϑ '' T) := Ideal.map_span _ _
  rw [hmap]
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨ε, hε⟩ := h _ hy y rfl
    rw [hε]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span hy)
  · refine Ideal.span_le.2 ?_
    intro y hy
    obtain ⟨ε, hε⟩ := h _ hy y rfl
    have : y = ((ε⁻¹ : Rˣ) : R) * ϑ y := by rw [hε, ← mul_assoc]; simp
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨y, hy, rfl⟩)

end Helpers_lem_tzn1_cb_branches_units_fixed
