module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Principal
public import MMP.AlgebraicGeometry.Singularities.Snc.LocalEquations

/-!
Helpers of card `lem_tsr_res2_boundary_cartier`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_res2_boundary_cartier` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_res2_boundary_cartier

universe u

open CategoryTheory AlgebraicGeometry Opposite
open MMP.Mori TopologicalSpace Order





section Aux

variable {Y : Scheme.{u}}

/-- The generic point of an irreducible component is maximal for the generization order. -/
theorem isMax_componentGenericPoint (Z : irreducibleComponents Y) :
    IsMax (componentGenericPoint Y Z) := by
  intro b hb
  rw [Scheme.le_iff_specializes] at hb ⊢
  obtain ⟨Z', hZ', hbZ'⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure {b}) isIrreducible_singleton.closure
  have hb' : b ∈ Z' := hbZ' (subset_closure rfl)
  let Z2 : irreducibleComponents Y := ⟨Z', hZ'⟩
  have h1 : componentGenericPoint Y Z2 ⤳ b :=
    (isGenericPoint_componentGenericPoint Y Z2).specializes hb'
  have h2 : componentGenericPoint Y Z2 ⤳ componentGenericPoint Y Z := h1.trans hb
  have h3 : componentGenericPoint Y Z ∈ Z2.1 := by
    rw [← (isGenericPoint_componentGenericPoint Y Z2).def]
    exact specializes_iff_mem_closure.1 h2
  have h4 : Z.1 ⊆ Z2.1 := by
    rw [← (isGenericPoint_componentGenericPoint Y Z).def]
    exact closure_minimal (Set.singleton_subset_iff.2 h3)
      (isClosed_of_mem_irreducibleComponents _ Z2.2)
  have h5 : Z2.1 = Z.1 := (Z.2.eq_of_le Z2.2.1 h4).symm
  rw [specializes_iff_mem_closure, (isGenericPoint_componentGenericPoint Y Z).def, ← h5]
  exact hb'




/-- If `φ` generates `I_D` on every affine open inside `U`, it generates the stalk of `I_D` at
every point of `U`. -/
theorem stalk_suppIdeal_eq_span {D : Divisor Y} {U : Y.Opens} {φ : Γ(Y, U)}
    (hφ : ∀ (W : Y.affineOpens) (hWU : W.1 ≤ U),
      D.suppIdeal.ideal W = Ideal.span {Y.presheaf.map (homOfLE hWU).op φ})
    {x : Y} (hx : x ∈ U) :
    IdealSheafData.stalk D.suppIdeal x = Ideal.span {Y.presheaf.germ U x hx φ} := by
  obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset hx
  have hWU' : W ≤ U := hWU
  rw [IdealSheafData.stalk_eq_map_germ D.suppIdeal x ⟨W, hW⟩ hxW, hφ ⟨W, hW⟩ hWU',
    Ideal.map_span, Set.image_singleton]
  congr 2
  exact Y.presheaf.germ_res_apply (homOfLE hWU') x hxW φ

end Aux

end Helpers_lem_tsr_res2_boundary_cartier
