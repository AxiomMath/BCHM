module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.Surface.PointBlowupCurvePullback
public import MMP.AlgebraicGeometry.Intersection.Surface.Symmetry
public import MMP.AlgebraicGeometry.MMP.Threefold.CurveNegativity
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier

/-!
Helpers of card `prop_tsr_reduced_fibres`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `prop_tsr_reduced_fibres` is a card.
-/

@[expose] public section

namespace Helpers_prop_tsr_reduced_fibres

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MMP.Mori







/-- A generating set of a finite field extension contains a finite generating subset. -/
theorem exists_finset_subset_adjoin_eq_top {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (S : Set L) (h : IntermediateField.adjoin K S = ⊤) :
    ∃ T : Finset L, (T : Set L) ⊆ S ∧ IntermediateField.adjoin K (T : Set L) = ⊤ := by
  classical
  let b := Module.finBasis K L
  have hb : ∀ i, ∃ T : Finset L, (T : Set L) ⊆ S ∧
      b i ∈ IntermediateField.adjoin K (T : Set L) := by
    intro i
    have : b i ∈ IntermediateField.adjoin K S := h ▸ IntermediateField.mem_top
    exact IntermediateField.exists_finset_of_mem_adjoin this
  choose T hTS hTb using hb
  refine ⟨Finset.univ.biUnion T, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hx
    exact hTS i hi
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
    have hsp : Submodule.span K (Set.range b) ≤
        (IntermediateField.adjoin K ((Finset.univ.biUnion T : Finset L) : Set L)
          ).toSubalgebra.toSubmodule := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.adjoin.mono K _ _ (by
        intro y hy; exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩))
        (hTb i)
    exact hsp hx

/-- A locally Noetherian scheme has finitely many irreducible components in each quasi-compact
open. -/
theorem finite_irreducibleComponents_of_isLocallyNoetherian {X : Scheme.{u}}
    [IsLocallyNoetherian X] (U : X.Opens) (hU : IsCompact (U : Set X)) :
    (irreducibleComponents U).Finite := by
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 hU
  haveI : AlgebraicGeometry.IsNoetherian U.toScheme := {}
  haveI : TopologicalSpace.NoetherianSpace U := inferInstance
  exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

end Helpers_prop_tsr_reduced_fibres
