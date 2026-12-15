module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.Relative
public import MMP.AlgebraicGeometry.MMP.Flip.RelativeNumericalFlopsLemmas
public import MMP.AlgebraicGeometry.Positivity.RelativeBigDecomposition
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness

/-!
Helpers of card `lem_bqp_zero_big_over_birational`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bqp_zero_big_over_birational` is a card.
-/

@[expose] public section

namespace Helpers_lem_bqp_zero_big_over_birational

open AlgebraicGeometry CategoryTheory

/-- On an integral proper scheme of dimension zero an invertible sheaf has a nonzero section. -/
theorem finrank_ne_zero_of_dim_zero_aux {κ : Type} [Field κ] {Z : Scheme.{0}}
    (g : Z ⟶ Spec (.of κ)) [IsProper g] [IsIntegral Z] [IsLocallyNoetherian Z]
    (hd : topologicalKrullDim Z = 0) (P : Z.Modules)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 P] :
    Module.finrank κ (cohomologyOverField κ g P 0) ≠ 0 := by
  have hall : ∀ x : Z, x = genericPoint Z := by
    intro x
    have hmin := Order.krullDim_nonpos_iff_forall_isMin.1 (le_of_eq hd)
    let W : TopologicalSpace.IrreducibleCloseds Z :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    let T : TopologicalSpace.IrreducibleCloseds Z :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ Z, isClosed_univ⟩
    have hTW : T ≤ W := hmin T fun _ _ => Set.mem_univ _
    have hx : IsGenericPoint x ⊤ := by
      change closure {x} = Set.univ
      exact Set.eq_univ_of_univ_subset hTW
    exact hx.eq (genericPoint_spec Z)
  obtain ⟨U, -, e, hxU, he⟩ := MMP.Intersection.exists_isTrivializingGenerator P
    (show genericPoint Z ∈ (⊤ : Z.Opens) from trivial)
  have hU : U = ⊤ := eq_top_iff.2 fun y _ => by rw [hall y]; exact hxU
  subst hU
  have he0 : e ≠ 0 := by
    intro h0
    have h1 := (he ⊤ le_rfl).1 (a₁ := (1 : Γ(Z, ⊤))) (a₂ := 0) (by
      simp only [MMP.Intersection.modules_map_id, h0, smul_zero])
    exact one_ne_zero h1
  haveI : SheafOfModules.IsCoherent P :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible Z P
  haveI := finiteDimensional_cohomologyOverField_of_isProper κ g P 0
  haveI : Nontrivial (cohomologyOverField κ g P 0) :=
    @Equiv.nontrivial _ _ (cohomologyOverFieldZeroIsoSections κ g P).toLinearEquiv.toEquiv
      ⟨⟨e, 0, he0⟩⟩
  exact (Module.finrank_pos (R := κ) (M := cohomologyOverField κ g P 0)).ne'


end Helpers_lem_bqp_zero_big_over_birational
