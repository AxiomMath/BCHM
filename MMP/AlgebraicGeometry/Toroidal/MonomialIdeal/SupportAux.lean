module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_monomial_ideal_support`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_monomial_ideal_support` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_monomial_ideal_support

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




lemma isUnit_of'_of {Q : Type u} [AddCommMonoid Q] (k : Type u) [CommRing k] (a : Q)
    (h : IsAddUnit a) : IsUnit (AddMonoidAlgebra.of' k Q a) := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨⟨AddMonoidAlgebra.of' k Q u.val, AddMonoidAlgebra.of' k Q (-u).val, ?_, ?_⟩, rfl⟩
  · simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, AddUnits.add_neg,
      mul_one]
    exact rfl
  · simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, AddUnits.neg_add,
      mul_one]
    exact rfl

lemma mem_basicOpen_of_mem_range_torus {k : Type u} [CommRing k] {Q : Type u}
    [AddCommMonoid Q] (q : Q) (z : Spec (.of (AddMonoidAlgebra k Q)))
    (hz : z ∈ Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))).base) :
    z ∈ (Spec (.of (AddMonoidAlgebra k Q))).basicOpen
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q)) := by
  obtain ⟨y, rfl⟩ := hz
  set t := Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))
  have hnat := congrArg (fun F => F.hom (AddMonoidAlgebra.of' k Q q))
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q)))))
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hnat
  have hu : IsUnit (t.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
      (AddMonoidAlgebra.of' k Q q))) := by
    rw [← hnat]
    have : (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q)))).hom (AddMonoidAlgebra.of' k Q q) =
        AddMonoidAlgebra.of' k _ (Algebra.GrothendieckAddGroup.of q) := by
      simp [AddMonoidAlgebra.of'_apply]
      rfl
    refine IsUnit.map (Scheme.ΓSpecIso _).inv.hom ?_
    rw [this]
    exact isUnit_of'_of k _ (AddGroup.isAddUnit _)
  have : y ∈ t ⁻¹ᵁ (Spec (.of (AddMonoidAlgebra k Q))).basicOpen
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q)) := by
    rw [Scheme.preimage_basicOpen]
    have h2 : (Spec (.of (AddMonoidAlgebra k (Algebra.GrothendieckAddGroup Q)))).basicOpen
        (t.app ⊤ ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
          (AddMonoidAlgebra.of' k Q q))) = ⊤ := Scheme.basicOpen_of_isUnit _ hu
    rw [h2]
    trivial
  exact this


end Helpers_lem_tzn1_monomial_ideal_support
