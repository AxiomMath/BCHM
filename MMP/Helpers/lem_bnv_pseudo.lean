module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforwardSections

/-!
Helpers of card `lem_bnv_pseudo`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bnv_pseudo` is a card.
-/

@[expose] public section

namespace Helpers_lem_bnv_pseudo

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips






/-- A divisor with local equations around every point of an open `O` has Cartier restriction
to `O`. -/
theorem isCartier_restrictOpen_of_forall_isLocalEquation {Y : Scheme.{0}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] {D : Divisor Y} {O : Y.Opens}
    (h : ∀ x ∈ O, ∃ U : Y.Opens, x ∈ U ∧ ∃ φ : (RationalFunctions Y)ˣ, D.IsLocalEquation U φ) :
    Divisor.IsCartier (D.restrictOpen O) := by
  intro x
  haveI : Nonempty O := ⟨x⟩
  have : IsDominant O.ι := Opens.isDominant_ι (O.isOpen.dense ⟨x.1, x.2⟩)
  obtain ⟨U, hxU, g, hg⟩ := h x.1 x.2
  obtain ⟨g', hg', hφg'⟩ := MMP.Positivity.exists_ord_eq_of_units g
  obtain ⟨φ', hφ'⟩ := MMP.Positivity.exists_units_of_ne_zero
    ((map_ne_zero (functionFieldMap O.ι)).2 hg')
  refine ⟨O.ι ⁻¹ᵁ U, hxU, φ', fun E hE => ?_⟩
  have hP : ((OpenWeilRestriction.primeDivisorMap O.ι E).support ∩ U).Nonempty := by
    rw [← PrimeDivisor.genericPoint_mem_iff]
    exact (congrArg (· ∈ U) (OpenWeilRestriction.genericPoint_primeDivisorMap O.ι E)).mpr
      ((E.genericPoint_mem_iff _).2 hE)
  rw [DivisorWithCoeffs.coeff_restrictOpen, hg _ hP, hφg', hφ',
    MMP.Positivity.ord_functionFieldMap_of_isIso O.ι E _
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm]

end Helpers_lem_bnv_pseudo
