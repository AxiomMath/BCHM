module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `prop_c01_pushforward_div_norm`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `prop_c01_pushforward_div_norm` is a card.
-/

@[expose] public section

namespace Helpers_prop_c01_pushforward_div_norm

universe u

open AlgebraicGeometry CategoryTheory




/-- If `B` is a domain of finite type over a domain `A`, with fraction fields `K` and `L`, and
`L` is algebraic over `K`, then `L` is finite over `K`: the subfield of `L` generated over `K` by
the images of finitely many algebra generators of `B` is finite over `K`, and being a field
containing the image of `B` it is all of `L`. -/
theorem finite_fractionRing_of_finiteType_of_isAlgebraic' {A B K L : Type*} [CommRing A]
    [IsDomain A] [CommRing B] [IsDomain B] [Field K] [Field L] [Algebra A B] [Algebra A K]
    [IsFractionRing A K] [Algebra B L] [IsFractionRing B L] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A B L] [Algebra.FiniteType A B]
    [Algebra.IsAlgebraic K L] : Module.Finite K L := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A B).FG)
  set T : Set L := algebraMap B L '' (s : Set B)
  have : Finite T := (s.finite_toSet.image (algebraMap B L)).to_subtype
  have hfd : FiniteDimensional K (IntermediateField.adjoin K T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  have hmemB : ∀ b : B, algebraMap B L b ∈ IntermediateField.adjoin K T := by
    intro b
    have hb : b ∈ Algebra.adjoin A (s : Set B) := hs ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin K T ⟨x, hx, rfl⟩
    | algebraMap a =>
      rw [← IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A K L]
      exact (IntermediateField.adjoin K T).algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have htop : IntermediateField.adjoin K T = ⊤ := by
    refine top_le_iff.mp fun z _ => ?_
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    exact div_mem (hmemB x) (hmemB y)
  rw [htop] at hfd
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional


end Helpers_prop_c01_pushforward_div_norm
