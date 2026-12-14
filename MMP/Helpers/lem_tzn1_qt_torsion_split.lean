module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_torsion_split`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_torsion_split` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_torsion_split

open AddMonoidAlgebra



/-- The torsion subgroup of an abelian group is finite when it lies in a finitely generated
submonoid. -/
theorem finite_torsion_of_fg {G : Type*} [AddCommGroup G] (M : AddSubmonoid G)
    (hM : M.FG) (hT : ∀ t ∈ AddCommGroup.torsion G, t ∈ M) :
    Finite (AddCommGroup.torsion G) := by
  obtain ⟨S, hSM, hSfin⟩ := (AddSubmonoid.fg_iff M).1 hM
  set H : AddSubgroup G := AddSubgroup.closure (S : Set G) with hH
  have hMH : ∀ x ∈ M, x ∈ H := by
    intro x hx
    rw [← hSM] at hx
    refine (AddSubmonoid.closure_le.2 ?_ : AddSubmonoid.closure S ≤ H.toAddSubmonoid) hx
    exact AddSubgroup.subset_closure
  have hHfg : H.FG := (AddSubgroup.fg_iff H).2 ⟨S, rfl, hSfin⟩
  haveI : AddGroup.FG H := (AddGroup.fg_iff_addSubgroup_fg H).2 hHfg
  haveI : Module.Finite ℤ H := Module.Finite.iff_addGroup_fg.2 inferInstance
  let T' : AddSubgroup H := (AddCommGroup.torsion G).addSubgroupOf H
  haveI : Module.Finite ℤ T'.toIntSubmodule := inferInstance
  haveI : AddGroup.FG T' := Module.Finite.iff_addGroup_fg.1 this
  haveI : Finite T' := AddCommGroup.finite_of_fg_isAddTorsion T' (by
    intro x
    have h1 := (AddCommGroup.mem_torsion _).1 x.2
    obtain ⟨n, hn, h⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 h1
    refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨n, hn, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    simpa using h)
  exact Finite.of_injective (fun t : AddCommGroup.torsion G =>
    (⟨⟨t.1, hMH _ (hT _ t.2)⟩, t.2⟩ : T')) (fun a b h => by
      have := congrArg (fun x : T' => (x.1 : H).1) h
      exact Subtype.ext this)

end Helpers_lem_tzn1_qt_torsion_split
