module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_drop_units_model_fixed_point`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_drop_units_model_fixed_point` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_drop_units_model_fixed_point

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

  AlgebraicGeometry



lemma inj_restrict {Y : Scheme.{u}} (O : Y.Opens) (hO : O = ⊤) (h : O ≤ ⊤) :
    Function.Injective (Y.presheaf.map (homOfLE h).op) := by
  subst hO
  intro x y hxy
  have : (homOfLE h).op = 𝟙 _ := Subsingleton.elim _ _
  rw [this, Y.presheaf.map_id] at hxy
  exact hxy

/-- Two morphisms into `Spec k[Q]` that agree after `Spec k[θ]` and on the monomials `χ^q`
are equal, since `k[Q]` is spanned by the `χ^q` over the image of `k[ℕ^E]`. -/
lemma eq_of_forall_monomial {k : Type u} [CommRing k] {E Q : Type u} [AddCommMonoid Q]
    (θ : (E →₀ ℕ) →+ Q) {X : Scheme.{u}} (f g : X ⟶ Spec (.of (AddMonoidAlgebra k Q)))
    (hc : f ≫ Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)) =
      g ≫ Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
    (hq : ∀ q : Q, f.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
        (AddMonoidAlgebra.of' k Q q)) =
      g.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))) :
    f = g := by
  have hE : ∀ y : AddMonoidAlgebra k (E →₀ ℕ),
      f.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
        (AddMonoidAlgebra.mapDomainRingHom k θ y)) =
      g.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
        (AddMonoidAlgebra.mapDomainRingHom k θ y)) := by
    intro y
    have h3 := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))) y
    have h4 := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop hc)
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (E →₀ ℕ)))).inv y)
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h4
    have h5 : (Scheme.Hom.appTop (Spec.map
        (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) 
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (E →₀ ℕ)))).inv y) =
        (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
          (AddMonoidAlgebra.mapDomainRingHom k θ y) := h3.symm
    rw [h5] at h4
    exact h4
  apply ext_to_Spec
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  show f.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv x) =
    g.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv x)
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single q c =>
    have : (AddMonoidAlgebra.single q c : AddMonoidAlgebra k Q) =
        AddMonoidAlgebra.mapDomainRingHom k θ (AddMonoidAlgebra.single 0 c) *
          AddMonoidAlgebra.of' k Q q := by
      simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single]
    rw [this, map_mul, map_mul, map_mul, hE, hq]

/-- A constant `t` of `Spec k` pulled back to `Spec k[N]` is fixed by the monomial `χ^n` if and
only if `t = 0` or `n = 0`. -/
lemma monomial_mul_const_iff {k : Type u} [Field k] {N : Type u} [AddCommMonoid N] (n : N)
    (t : Γ(Spec (.of k), ⊤)) :
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N n) *
        (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k N)))).appTop t =
      (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k N)))).appTop t ↔
    (t ≠ 0 → n = 0) := by
  obtain ⟨r, rfl⟩ : ∃ r : k, t = (Scheme.ΓSpecIso (.of k)).inv r :=
    ⟨(Scheme.ΓSpecIso (.of k)).hom t, by simp⟩
  have h3 : (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k N)))).appTop
      ((Scheme.ΓSpecIso (.of k)).inv r) = (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv
        (algebraMap k (AddMonoidAlgebra k N) r) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k N)))) r).symm
  have hinj : ∀ (R : CommRingCat.{u}), Function.Injective (Scheme.ΓSpecIso R).inv.hom :=
    fun R x y h => by simpa using congrArg (Scheme.ΓSpecIso R).hom h
  have hne : ((Scheme.ΓSpecIso (.of k)).inv r ≠ 0) ↔ r ≠ 0 := by
    rw [ne_eq, ne_eq, ← (hinj (.of k)).eq_iff, map_zero]
  rw [h3, ← map_mul, (hinj _).eq_iff, hne]
  have h : algebraMap k (AddMonoidAlgebra k N) r = AddMonoidAlgebra.single 0 r := by
    simp [AddMonoidAlgebra.coe_algebraMap]
  rw [h]
  by_cases hr : r = 0
  · simp [hr]
  · simp only [AddMonoidAlgebra.of', MonoidHom.coe_mk, OneHom.coe_mk,
      AddMonoidAlgebra.single_mul_single, ne_eq, hr, not_false_eq_true, forall_const, one_mul]
    rw [add_zero]
    exact ⟨fun h => (AddMonoidAlgebra.single_left_inj hr).1 h, fun h => by rw [h]⟩


end Helpers_lem_tzn1_qt_drop_units_model_fixed_point
