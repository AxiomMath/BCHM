module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.Basic

/-!
Helpers of card `lem_tsr_res2_snc_chartwise`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_res2_snc_chartwise` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_res2_snc_chartwise

open CategoryTheory AlgebraicGeometry
open MMP.Mori
open TensorProduct Finset
open CategoryTheory.Limits TensorProduct




/-- The generic point of an integral scheme lies on no prime divisor. -/
theorem genericPoint_notMem_support_primeDivisor_aux {X : Scheme.{0}} [IsIntegral X]
    (E : AlgebraicGeometry.PrimeDivisor X) : genericPoint X ∉ E.support := by
  intro h
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
  have h3 : genericPoint X = E.genericPoint :=
    ((genericPoint_specializes _).antisymm (specializes_iff_mem_closure.mpr h)).eq
  have := E.coheight_genericPoint
  rw [← h3, Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y] at this
  exact absurd this (by decide)


section Lattice


theorem card_filter_lt_aux (m r : ℕ) (hr : r ≤ m) :
    (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card = r := by
  have := (Fin.card_filter_val_lt :
    (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card = min m r)
  simpa [Nat.min_eq_right hr] using this



end Lattice

section LocalData





/-- A smooth morphism is locally of finite type. -/
theorem locallyOfFiniteType_of_smooth_aux {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] :
    LocallyOfFiniteType f := inferInstance

/-- A scheme smooth over a locally noetherian scheme is locally noetherian. -/
theorem isLocallyNoetherian_of_smooth_aux {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f]
    [IsLocallyNoetherian Y] : IsLocallyNoetherian X := by
  haveI := locallyOfFiniteType_of_smooth_aux f
  exact LocallyOfFiniteType.isLocallyNoetherian f

/-- A point of an open `U` lies in the image of `U` under any isomorphism onto `U`. -/
theorem mem_range_iso_comp_aux {X S : Scheme.{0}} (U : X.Opens) (e : S ≅ U.toScheme)
    (z : X) (hz : z ∈ U) : z ∈ Set.range (e.hom ≫ U.ι).base := by
  have : z ∈ Set.range U.ι.base := by rw [Scheme.Opens.range_ι]; exact hz
  obtain ⟨y, hy⟩ := this
  refine ⟨e.inv.base y, ?_⟩
  rw [← hy]
  simp





end LocalData

end Helpers_lem_tsr_res2_snc_chartwise
