module

public import Mathlib
public import MMP.Attr

/-!
Group completions of monoids and the base morphism of a chart, used to show that smooth schemes over
an SNC base are log smooth (`MMP/AlgebraicGeometry/Toroidal/LogSmooth/SmoothOverSncBase.lean`).
-/

@[expose] public section

namespace MMP.SmoothOverSncBaseLogSmooth

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




lemma lift_of'_aux' {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A) (m : M) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of m) = f m := by
  have := Algebra.GrothendieckAddGroup.lift.symm_apply_apply f
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at this
  exact DFunLike.congr_fun this m

lemma exists_of_sub_aux' {M : Type*} [AddCommMonoid M]
    (x : Algebra.GrothendieckAddGroup M) :
    ∃ a b : M, x = Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b := by
  induction x using AddLocalization.induction_on with
  | _ y =>
    obtain ⟨a, s⟩ := y
    refine ⟨a, s, ?_⟩
    have : (Algebra.GrothendieckAddGroup.of a : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk a 0 := rfl
    have h2 : (Algebra.GrothendieckAddGroup.of (s : M) : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk (s : M) 0 := rfl
    rw [this, h2, Algebra.GrothendieckAddGroup.mk_sub_mk]
    simp

lemma lift_injective_aux' {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A)
    (hf : Function.Injective f) : Function.Injective (Algebra.GrothendieckAddGroup.lift f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, b, rfl⟩ := exists_of_sub_aux' x
  rw [map_sub, lift_of'_aux', lift_of'_aux', sub_eq_zero] at hx
  rw [hf hx, sub_self]


/-- The structure morphism `u : V ⟶ 𝔸^r` of a base chart. -/
noncomputable abbrev baseMor {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) {r : ℕ} (V : B.Opens) (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))


end MMP.SmoothOverSncBaseLogSmooth
