module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.IdealSheafComap
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.TopForms

/-!
Helpers of card `lem_tsr_kawamata_cover_pullback_divisors`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_kawamata_cover_pullback_divisors` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_kawamata_cover_pullback_divisors

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori





section Auxiliary

/-- A point of the support of a pull-back `B'` of `B` along `g` is mapped by `g` into `Supp B`. -/
theorem apply_mem_supp_of_mem_supp_isPullback {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] (g : Y ⟶ X) {B : Divisor X}
    {hB : ∀ Z : irreducibleComponents Y, g (componentGenericPoint Y Z) ∉ B.supp}
    {B' : Divisor Y} (h : B.IsPullback g hB B') {y : Y} (hy : y ∈ B'.supp) : g y ∈ B.supp := by
  obtain ⟨Q, hQ, hyQ⟩ := DivisorWithCoeffs.mem_supp_iff.mp hy
  have hη : g Q.genericPoint ∈ B.supp := by
    by_contra hne
    let U : X.Opens := ⟨(B.supp : Set X)ᶜ, B.supp.isClosed.isOpen_compl⟩
    have hφ : B.IsLocalEquation U 1 := fun E ⟨x, hxE, hxU⟩ => by
      rw [PrimeDivisor.ord_eq_ordUnit, map_one, PrimeDivisor.ordUnit_one]
      by_contra hBE
      exact hxU (DivisorWithCoeffs.support_subset_supp hBE hxE)
    have hE : (Q.support ∩ g ⁻¹ᵁ U).Nonempty := by
      refine ⟨Q.genericPoint, ?_, hne⟩
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    have h1 := h U 1 hφ Q hE
    rw [pullbackComponent_eq hB hφ (Q.map_componentGenericPoint_mem g hE)
      (mem_pointComponent _) 1 (by simp), map_one, PrimeDivisor.ordUnit_one] at h1
    exact hQ h1
  have hcl : Q.support ⊆ g ⁻¹' (B.supp : Set X) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact closure_minimal (Set.singleton_subset_iff.2 hη) (B.supp.isClosed.preimage g.continuous)
  exact hcl hyQ

/-- The stalk of the ideal sheaf of the principal closed subscheme `V(z₀)` of an affine scheme. -/
theorem stalk_ofIdealTop_span {V : Scheme.{u}} [IsAffine V] (z0 : Γ(V, ⊤)) (x : V) :
    IdealSheafData.stalk (Scheme.IdealSheafData.ofIdealTop (Ideal.span {z0})) x =
      Ideal.span {V.presheaf.germ ⊤ x trivial z0} := by
  rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ _ x ⟨⊤, isAffineOpen_top V⟩ trivial,
    Scheme.IdealSheafData.ofIdealTop_ideal]
  simp [Ideal.map_span]

/-- If `x` is outside the zero locus of `z₀`, it is outside the support of `V(z₀)`. -/
theorem notMem_support_ofIdealTop_span {V : Scheme.{u}} [IsAffine V] (z0 : Γ(V, ⊤))
    (x : V) (hx : IsUnit (V.presheaf.germ ⊤ x trivial z0)) :
    x ∉ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {z0})).support := by
  rw [← IdealSheafData.stalk_eq_top_iff_notMem_support, stalk_ofIdealTop_span,
    Ideal.span_singleton_eq_top]
  exact hx



end Auxiliary

end Helpers_lem_tsr_kawamata_cover_pullback_divisors
