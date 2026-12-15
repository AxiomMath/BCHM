module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.Principalization.ResolutionPrincipalization

/-!
Supports of products of divisors and pullbacks of Cartier divisors, used for base modifications
swallowing a closed subset and principalizing ideals (`BaseModificationPrincipalization.lean`).
-/

@[expose] public section

namespace MMP.BaseModificationPrincipalization

universe u v

open CategoryTheory AlgebraicGeometry




/-- The support of a finite product of ideal sheaves is the union of the supports. -/
theorem coe_support_prod' {X : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (I : ι → X.IdealSheafData) :
    ((∏ j ∈ s, I j).support : Set X) = ⋃ j ∈ s, ((I j).support : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup,
      ih, Finset.set_biUnion_insert]

/-- The generic point of an integral scheme lies on no prime divisor. -/
theorem genericPoint_notMem_support_primeDivisor' {X : Scheme.{u}} [IsIntegral X]
    (E : AlgebraicGeometry.PrimeDivisor X) : genericPoint X ∉ E.support := by
  intro h
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
  have h3 : genericPoint X = E.genericPoint :=
    ((genericPoint_specializes _).antisymm (specializes_iff_mem_closure.mpr h)).eq
  have := E.coheight_genericPoint
  rw [← h3, Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y] at this
  exact absurd this (by decide)




/-- If the inverse image of `A · ∏ I_j` is effective Cartier, so is the inverse image of each
`I_j`. -/
theorem isEffectiveCartierDivisor_comap_of_mul_prod' {X Y : Scheme.{u}} (g : Y ⟶ X)
    {ι : Type*} [Fintype ι] (A : X.IdealSheafData) (I : ι → X.IdealSheafData)
    (h : Stacks.Divisors.IsEffectiveCartierDivisor ((A * ∏ j, I j).comap g)) (j : ι) :
    Stacks.Divisors.IsEffectiveCartierDivisor ((I j).comap g) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ I (Finset.mem_univ j), mul_left_comm, comap_mul] at h
  exact isEffectiveCartierDivisor_left_of_mul _ _ h

end MMP.BaseModificationPrincipalization
