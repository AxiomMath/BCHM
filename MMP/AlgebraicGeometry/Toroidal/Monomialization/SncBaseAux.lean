module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `thm_tzn1_or_monomialization`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `thm_tzn1_or_monomialization` is a card.
-/

@[expose] public section

namespace Helpers_thm_tzn1_or_monomialization

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits TopologicalSpace




section MonomializationAux



/-- A closed nonempty subset of a quasi-sober `T₀` space has a point with no proper
generization in it. -/
theorem exists_maximal_point {X : Type*} [TopologicalSpace X] [QuasiSober X]
    [T0Space X] {T : Set X} (hT : IsClosed T) (hne : T.Nonempty) :
    ∃ b ∈ T, ∀ b' ∈ T, b' ⤳ b → b' = b := by
  haveI : QuasiSober T := hT.isClosedEmbedding_subtypeVal.quasiSober
  obtain ⟨t0, ht0⟩ := hne
  let x0 : T := ⟨t0, ht0⟩
  have hirr : IsIrreducible (irreducibleComponent x0) := isIrreducible_irreducibleComponent
  have hcl : IsClosed (irreducibleComponent x0) := isClosed_irreducibleComponent
  let ζ : T := hirr.genericPoint
  have hζ : closure ({ζ} : Set T) = irreducibleComponent x0 := hirr.closure_genericPoint hcl
  refine ⟨ζ.1, ζ.2, fun b' hb' hsp => ?_⟩
  let c' : T := ⟨b', hb'⟩
  have hsp' : c' ⤳ ζ := (subtype_specializes_iff c' ζ).2 hsp
  have h1 : irreducibleComponent x0 ⊆ closure ({c'} : Set T) := by
    rw [← hζ]
    exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hsp'))
      isClosed_closure
  have h2 : closure ({c'} : Set T) ⊆ irreducibleComponent x0 :=
    (irreducibleComponent_mem_irreducibleComponents x0).2 isIrreducible_singleton.closure h1
  have h3 : c' ∈ closure ({ζ} : Set T) := by
    rw [hζ]; exact h2 (subset_closure rfl)
  have h4 : ζ ⤳ c' := specializes_iff_mem_closure.2 h3
  exact congrArg Subtype.val (hsp'.antisymm h4).eq





end MonomializationAux

end Helpers_thm_tzn1_or_monomialization
