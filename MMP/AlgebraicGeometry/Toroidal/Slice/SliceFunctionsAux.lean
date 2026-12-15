module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_slice_exists`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_slice_exists` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_slice_exists

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
attribute [local instance] Hom.group


attribute [local instance] Hom.group



noncomputable abbrev Tor (k : Type u) [Field k] (M : Type u) [AddCommMonoid M] :
    Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

lemma presheaf_map_top_injective' {W : Scheme.{u}} (O : W.Opens) (hO : O = ⊤) :
    Function.Injective (W.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op) := by
  subst hO
  have : (homOfLE (le_top : (⊤ : W.Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this]
  intro x y h
  rw [op_id, W.presheaf.map_id] at h
  exact h


lemma app_restrict {Y X : Scheme.{u}} (f : Y ⟶ X) (V : X.Opens) (O : Y.Opens)
    (h : O ≤ f ⁻¹ᵁ V) (s : Γ(X, ⊤)) :
    (f.app V ≫ Y.presheaf.map (homOfLE h).op)
      (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s) =
      Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (f.appTop s) := by
  have := congr($(f.naturality (homOfLE (le_top : V ≤ ⊤)).op) s)
  simp only [CommRingCat.comp_apply] at this ⊢
  rw [this]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl


/-- The monomial `χ` as a function on the torus. -/
noncomputable abbrev chr (k : Type u) [Field k] {M : Type u} [AddCommMonoid M] (χ : M) :
    Γ((Tor k M).left, ⊤) :=
  (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)

lemma charValue_zero {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] {Z : Scheme.{u}} (t : Z ⟶ (Tor k M).left) :
    t.appTop (chr k (0 : M)) = 1 := by
  have : AddMonoidAlgebra.of' k M 0 = 1 := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
  show t.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
      (AddMonoidAlgebra.of' k M 0)) = 1
  rw [this, map_one]
  exact map_one (t.appTop).hom

lemma charValue_add {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] {Z : Scheme.{u}} (t : Z ⟶ (Tor k M).left) (φ ψ : M) :
    t.appTop (chr k (φ + ψ)) = t.appTop (chr k φ) * t.appTop (chr k ψ) := by
  have : AddMonoidAlgebra.of' k M (φ + ψ) =
      AddMonoidAlgebra.of' k M φ * AddMonoidAlgebra.of' k M ψ := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
  show t.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M (φ + ψ))) =
      t.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M φ)) *
      t.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M ψ))
  rw [this, map_mul]
  exact map_mul (t.appTop).hom _ _




lemma point_comp_appTop {k : Type u} [Field k] {X : Over (Spec (.of k))}
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ X) (v : Γ(Spec (.of k), ⊤)) :
    w.left.appTop (X.hom.appTop v) = v := by
  have h1 := congr(Scheme.Hom.appTop $(Over.w w))
  simp only [Scheme.Hom.comp_appTop] at h1
  have e1 := congr($h1 v)
  simp only [CommRingCat.comp_apply] at e1
  exact e1.trans (by simp)

lemma isDomain_Γ {k : Type u} [Field k] : IsDomain Γ(Spec (.of k), ⊤) :=
  MulEquiv.isDomain k (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv

lemma exists_mul_eq_one {k : Type u} [Field k] (x : Γ(Spec (.of k), ⊤)) (hx : x ≠ 0) :
    ∃ v : Γ(Spec (.of k), ⊤), v * x = 1 := by
  let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  have hx' : e x ≠ 0 := fun h => hx (e.injective (by rw [h, map_zero]))
  refine ⟨e.symm (e x)⁻¹, e.injective ?_⟩
  rw [map_mul, map_one, RingEquiv.apply_symm_apply, inv_mul_cancel₀ hx']

lemma value_restrict {k : Type u} [Field k] {X : Over (Spec (.of k))}
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ X) (V : X.left.Opens) (s : Γ(X.left, ⊤))
    (h : w.left.appTop s = 1) :
    w.left.app V (X.left.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s) = 1 := by
  have := app_restrict w.left V (w.left ⁻¹ᵁ V) le_rfl s
  have e : (homOfLE (le_rfl : w.left ⁻¹ᵁ V ≤ w.left ⁻¹ᵁ V)) = 𝟙 _ := rfl
  rw [e] at this
  simp only [op_id, CategoryTheory.Functor.map_id, Category.comp_id] at this
  rw [this, h]
  exact map_one _

lemma exists_basis_of_finiteIndex {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] (Γ : AddSubgroup M) [Γ.FiniteIndex] :
    ∃ χ : Fin (Module.finrank ℤ M) → M, LinearIndependent ℤ χ ∧ (∀ i, χ i ∈ Γ) ∧
      ∀ K : AddSubgroup M, (∀ i, χ i ∈ K) → Γ ≤ K := by
  have hrank : Module.finrank ℤ Γ = Module.finrank ℤ M := Γ.finrank_eq_of_finiteIndex
  haveI : Module.Free ℤ Γ := inferInstanceAs (Module.Free ℤ Γ.toIntSubmodule)
  haveI : Module.Finite ℤ Γ := inferInstanceAs (Module.Finite ℤ Γ.toIntSubmodule)
  let b : Module.Basis (Fin (Module.finrank ℤ M)) ℤ Γ := Module.finBasisOfFinrankEq ℤ Γ hrank
  refine ⟨fun i => (b i : M), ?_, fun i => (b i).2, ?_⟩
  · have := b.linearIndependent.map' (AddMonoidHom.toIntLinearMap Γ.subtype)
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    exact this
  · intro K hK γ hγ
    have h1 : (⊤ : Submodule ℤ Γ).toAddSubgroup ≤ K.comap Γ.subtype := by
      rw [← b.span_eq, Submodule.span_int_eq_addSubgroupClosure]
      exact AddSubgroup.closure_le _ |>.2 (by rintro _ ⟨i, rfl⟩; exact hK i)
    exact h1 (show (⟨γ, hγ⟩ : Γ) ∈ (⊤ : Submodule ℤ Γ).toAddSubgroup from trivial)

lemma locallyOfFiniteType_torus {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    [Module.Finite ℤ M] : LocallyOfFiniteType (Tor k M).hom := by
  show LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  haveI : AddMonoid.FG M :=
    AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  haveI : Algebra.FiniteType k (AddMonoidAlgebra k M) := inferInstance
  exact RingHom.finiteType_algebraMap.2 this

lemma quasiCompact_torus {k : Type u} [Field k] {M : Type u} [AddCommGroup M] :
    QuasiCompact (Tor k M).hom := by
  show QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
  infer_instance

lemma locallyOfFiniteType_spec {k : Type u} [Field k] {R : Type u} [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] :
    LocallyOfFiniteType ((Spec (.of R)).asOver (Spec (.of k))).hom := by
  show LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k R)))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 ‹Algebra.FiniteType k R›

/-- The additive subgroup of characters `φ ∈ M` with `φ(t) = 1`. -/
noncomputable def charKernel {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ Tor k M) : AddSubgroup M where
  carrier := {φ | t.left.appTop (chr k φ) = 1}
  zero_mem' := charValue_zero t.left
  add_mem' := by
    intro φ ψ hφ hψ
    simp only [Set.mem_setOf_eq] at *
    rw [charValue_add, hφ, hψ, one_mul]
  neg_mem' := by
    intro φ hφ
    simp only [Set.mem_setOf_eq] at *
    have := charValue_add t.left (-φ) φ
    rw [neg_add_cancel, charValue_zero, hφ, mul_one] at this
    exact this.symm

end Helpers_lem_tzn1_qt_slice_exists
