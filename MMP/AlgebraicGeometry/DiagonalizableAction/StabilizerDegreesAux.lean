module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_stabilizer_degrees`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_stabilizer_degrees` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_stabilizer_degrees

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
attribute [local instance] Hom.group


attribute [local instance] Hom.group



noncomputable abbrev Tor (k : Type u) [Field k] (M : Type u) [AddCommMonoid M] :
    Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

lemma presheaf_map_top_injective {W : Scheme.{u}} (O : W.Opens) (hO : O = ⊤) :
    Function.Injective (W.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op) := by
  subst hO
  have : (homOfLE (le_top : (⊤ : W.Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this]
  intro x y h
  rw [op_id, W.presheaf.map_id] at h
  exact h



lemma isDomain_Γ_unit {k : Type u} [Field k] :
    IsDomain Γ((𝟙_ (Over (Spec (.of k)))).left, ⊤) :=
  MulEquiv.isDomain k (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv

lemma character_add {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ Tor k M) (φ ψ : M) :
    t.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M (φ + ψ))) =
      t.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M φ)) *
      t.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.of' k M ψ)) := by
  have : AddMonoidAlgebra.of' k M (φ + ψ) =
      AddMonoidAlgebra.of' k M φ * AddMonoidAlgebra.of' k M ψ := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
  rw [this, map_mul]
  exact map_mul (t.left.appTop).hom _ _

lemma character_zero {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ Tor k M) :
    t.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
      (AddMonoidAlgebra.of' k M 0)) = 1 := by
  have : AddMonoidAlgebra.of' k M 0 = 1 := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
  rw [this, map_one]
  exact map_one (t.left.appTop).hom

/-- The additive subgroup of characters `φ ∈ M` with `φ(t) = 1`. -/
noncomputable def characterKernel {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ Tor k M) : AddSubgroup M where
  carrier := {φ | t.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
    (AddMonoidAlgebra.of' k M φ)) = 1}
  zero_mem' := character_zero t
  add_mem' := by
    intro φ ψ hφ hψ
    simp only [Set.mem_setOf_eq] at *
    rw [character_add, hφ, hψ, one_mul]
  neg_mem' := by
    intro φ hφ
    simp only [Set.mem_setOf_eq] at *
    have := character_add t (-φ) φ
    rw [neg_add_cancel, character_zero, hφ, mul_one] at this
    exact this.symm

lemma eq_of_forall_appTop_inv_eq {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {ι : Type*} (a : ι → A) (hgen : Algebra.adjoin k (Set.range a) = ⊤) {Z : Scheme.{u}}
    (f g : Z ⟶ Spec (.of A))
    (hfg : f ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (h : ∀ i, f.appTop ((Scheme.ΓSpecIso (.of A)).inv (a i)) =
      g.appTop ((Scheme.ΓSpecIso (.of A)).inv (a i))) : f = g := by
  have key : ∀ b : A, f.appTop ((Scheme.ΓSpecIso (.of A)).inv b) =
      g.appTop ((Scheme.ΓSpecIso (.of A)).inv b) := by
    intro b
    have hb : b ∈ Algebra.adjoin k (Set.range a) := by rw [hgen]; trivial
    induction hb using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | algebraMap c =>
      have h1 := congr(Scheme.Hom.appTop $hfg)
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h1
      have h2 := congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k A))) c)
      have h3 := congr($h1 ((Scheme.ΓSpecIso (.of k)).inv c))
      have h4 : (Scheme.ΓSpecIso (.of A)).inv (algebraMap k A c) =
        (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom (algebraMap k A))))
          ((Scheme.ΓSpecIso (.of k)).inv c) := h2
      rw [h4]
      exact h3
    | add x y _ _ hx hy => simp [hx, hy]
    | mul x y _ _ hx hy => simp [hx, hy]
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of A)).inv]
  ext b
  exact key b

lemma left_comp_eq {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    (y x : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of A)).asOver (Spec (.of k))) :
    y.left ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      x.left ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
  have h1 := Over.w y
  have h2 := Over.w x
  simp only [OverClass.asOver_hom, specOverSpec_over] at h1 h2
  exact h1.trans h2.symm

end Helpers_lem_tzn1_qt_stabilizer_degrees
