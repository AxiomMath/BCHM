module

public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.Etale.AddMonoidAlgebra

/-!
Helpers of card `lem_tzn1_centred_chart_root_cover`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_centred_chart_root_cover` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_centred_chart_root_cover

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct




section PushoutAux

variable {k : Type u} [CommRing k] {R P Q S : Type u} [AddCommMonoid R] [AddCommMonoid P] [AddCommMonoid Q] [AddCommMonoid S]


/-- Over the zero ring every square of monoid algebras is a pushout. -/
lemma isPushout_mapDomainRingHom_of_subsingleton [Subsingleton k] (a : R →+ P)
    (c : R →+ Q) (f : P →+ S) (g : Q →+ S) :
    IsPushout (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k a))
      (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c))
      (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k f))
      (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k g)) := by
  haveI : ∀ (X : Type u) [AddCommMonoid X], Subsingleton (AddMonoidAlgebra k X) :=
    fun X _ => Module.subsingleton k _
  have h1 : ∀ (X Y : Type u) [AddCommMonoid X] [AddCommMonoid Y] (e : X →+ Y),
      IsIso (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k e)) := by
    intro X Y _ _ e
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨fun x y _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  haveI := h1 _ _ a
  haveI := h1 _ _ g
  exact IsPushout.of_horiz_isIso ⟨CommRingCat.hom_ext (RingHom.ext fun x => Subsingleton.elim _ _)⟩

end PushoutAux

section TensorAux

lemma one_tmul_injective' (G : Type*) [AddCommGroup G] [Module.IsTorsionFree ℤ G] :
    Function.Injective (fun x : G => (1 : ℚ) ⊗ₜ[ℤ] x) := by
  have h : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ G 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).2
      (TensorProduct.isBaseChange ℤ G ℚ)
  intro x y hxy
  have h0 : TensorProduct.mk ℤ ℚ G 1 (x - y) = 0 := by
    simpa [TensorProduct.tmul_sub, sub_eq_zero] using hxy
  obtain ⟨s, hs⟩ :=
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ G 1)).1 h0
  have hs0 : (s : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have : (s : ℤ) • (x - y) = 0 := hs
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hs0)

lemma tmul_one_injective (G : Type*) [AddCommGroup G] [Module.IsTorsionFree ℤ G] :
    Function.Injective (fun x : G => x ⊗ₜ[ℤ] (1 : ℚ)) := by
  intro x y hxy
  apply one_tmul_injective' G
  have := congrArg (TensorProduct.comm ℤ G ℚ) hxy
  simpa using this

lemma nsmul_injective_tensor (G : Type*) [AddCommGroup G] [Module.IsTorsionFree ℤ G]
    {N : ℕ} (hN : N ≠ 0) : Function.Injective (fun t : G ⊗[ℤ] ℚ => N • t) := by
  intro t t' h
  have h1 := congrArg (TensorProduct.comm ℤ G ℚ) h
  simp only [map_nsmul] at h1
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h1
  exact (TensorProduct.comm ℤ G ℚ).injective (smul_right_injective _ (Nat.cast_ne_zero.2 hN) h1)

end TensorAux

end Helpers_lem_tzn1_centred_chart_root_cover
