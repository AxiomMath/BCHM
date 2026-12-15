module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.MonomialBranchesAux

/-!
Helpers of card `lem_bsl_free_part_free_local_generator`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_free_part_free_local_generator` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_free_part_free_local_generator

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace




section Aux

variable {X : Scheme.{u}}

theorem map_homOfLE_refl {N : X.Modules} {O : X.Opens} (e : Γ(N, O)) :
    N.presheaf.map (homOfLE (le_refl O)).op e = e := by
  rw [show homOfLE (le_refl O) = 𝟙 O from rfl, op_id, N.presheaf.map_id]; rfl

theorem map_homOfLE_trans {N : X.Modules} {O P Q : X.Opens} (h : O ≤ P) (h' : P ≤ Q)
    (e : Γ(N, Q)) :
    N.presheaf.map (homOfLE h).op (N.presheaf.map (homOfLE h').op e) =
      N.presheaf.map (homOfLE (h.trans h')).op e := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl




end Aux

/-- In a local ring, if a set `T` generates the principal ideal `(u)` of a non-zero-divisor `u`,
then some element of `T` is a unit multiple of `u`. -/
theorem exists_mem_eq_unit_mul_of_span_eq_span_singleton {R : Type*} [CommRing R]
    [IsLocalRing R] (T : Set R) (u : R) (hu : ∀ z : R, z * u = 0 → z = 0)
    (h : Ideal.span T = Ideal.span {u}) : ∃ τ ∈ T, ∃ d : R, IsUnit d ∧ τ = d * u := by
  have hmem : u ∈ Ideal.span T := h ▸ Ideal.mem_span_singleton_self u
  obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.mp hmem
  have hg : ∀ i, ∃ d : R, d * u = (g i : R) := fun i =>
    Ideal.mem_span_singleton'.mp (h ▸ Ideal.subset_span (g i).2)
  choose d hd using hg
  have h1 : (1 - ∑ i, c i * d i) * u = 0 := by
    rw [sub_mul, one_mul, Finset.sum_mul]
    have : ∑ i, c i * d i * u = u :=
      (Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_assoc, hd]).trans hsum
    rw [this, sub_self]
  have h2 : ∑ i, c i * d i = 1 := by
    have := hu _ h1
    exact (sub_eq_zero.mp this).symm
  obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum (h2 ▸ isUnit_one :
    IsUnit (∑ i ∈ Finset.univ, c i * d i))
  exact ⟨g i, (g i).2, d i, isUnit_of_mul_isUnit_right hi, (hd i).symm⟩

section Gen

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]


end Gen

section Member

variable {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]





end Member

end Helpers_lem_bsl_free_part_free_local_generator
