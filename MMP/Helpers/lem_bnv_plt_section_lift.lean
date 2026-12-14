module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
public import MMP.AlgebraicGeometry.Morphisms.Birational.BirationalFunctionField

/-!
Helpers of card `lem_bnv_plt_section_lift`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bnv_plt_section_lift` is a card.
-/

@[expose] public section

namespace Helpers_lem_bnv_plt_section_lift

open CategoryTheory AlgebraicGeometry
attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral
open MMP.Mori MMP.Flips


attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral



section Aux




/-- The round-down of an `ℝ`-divisor with integral coefficients is that divisor. -/
theorem toRDivisor_roundDown_of_integral {Y : Scheme.{0}} (E : RDivisor Y)
    (h : ∀ P, ∃ z : ℤ, E P = z) :
    Divisor.toRDivisor (DivisorWithCoeffs.roundDown E) = E := by
  refine DivisorWithCoeffs.ext' fun P => ?_
  rw [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_roundDown]
  obtain ⟨z, hz⟩ := h P
  have : E.coeff P = z := hz
  rw [this]
  simp

theorem toRDivisor_injective_aux {Y : Scheme.{0}} :
    Function.Injective (Divisor.toRDivisor (X := Y)) := by
  intro E E' h
  refine DivisorWithCoeffs.ext' fun P => ?_
  have := congrArg (fun F : RDivisor Y => F.coeff P) h
  simpa [Divisor.coeff_toRDivisor] using this

theorem roundDown_toRDivisor_aux {Y : Scheme.{0}} (E : Divisor Y) :
    DivisorWithCoeffs.roundDown (Divisor.toRDivisor E) = E :=
  toRDivisor_injective_aux (toRDivisor_roundDown_of_integral _ fun P => ⟨E P, rfl⟩)

/-- A divisor whose restriction to an open `V` is Cartier has a local equation near every point
of `V`. -/
theorem exists_isLocalEquation_of_isCartier_restrictOpen {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {D : Divisor X} {V : X.Opens}
    (hD : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen V D)) {x : X} (hx : x ∈ V) :
    ∃ W : X.Opens, x ∈ W ∧ ∃ φ : (RationalFunctions X)ˣ, D.IsLocalEquation W φ := by
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have : IsDominant V.ι := Opens.isDominant_ι (V.isOpen.dense ⟨x, hx⟩)
  obtain ⟨W, hxW, φ', hφ'⟩ := hD ⟨x, hx⟩
  obtain ⟨g', hg', hφg'⟩ := MMP.Positivity.exists_ord_eq_of_units φ'
  obtain ⟨g, rfl⟩ := (functionFieldMap_bijective_of_isOpenImmersion V.ι ⊤
    ⟨⟨x, hx⟩, trivial⟩).2 g'
  obtain ⟨φ, hφ⟩ := MMP.Positivity.exists_units_of_ne_zero (g := g)
    (fun h0 => hg' (by rw [h0, map_zero]))
  refine ⟨V.ι ''ᵁ W, ⟨⟨x, hx⟩, hxW, rfl⟩, φ, fun E hE => ?_⟩
  have hEW : E.genericPoint ∈ V.ι ''ᵁ W := (E.genericPoint_mem_iff _).2 hE
  obtain ⟨y, hyW, hy⟩ := hEW
  obtain ⟨E₀, rfl⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff V.ι E).2 ⟨y, hy⟩
  have hgp : V.ι E₀.genericPoint = V.ι y :=
    (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm.trans hy.symm
  have hE₀ : (E₀.support ∩ (W : Set V)).Nonempty := by
    rw [← PrimeDivisor.genericPoint_mem_iff]
    have : E₀.genericPoint = y := V.ι.isOpenEmbedding.injective hgp
    change E₀.genericPoint ∈ W
    rw [this]
    exact hyW
  have h1 := hφ' E₀ hE₀
  rw [DivisorWithCoeffs.coeff_restrictOpen] at h1
  rw [h1, hφg', hφ, MMP.Positivity.ord_functionFieldMap_of_isIso V.ι E₀ _
    (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm]






theorem toRDivisor_smul_aux {Y : Scheme.{0}} (q : ℚ) (D : QDivisor Y) :
    QDivisor.toRDivisor (q • D) = (q : ℝ) • QDivisor.toRDivisor D := by
  ext Q
  change (((q • D) Q : ℚ) : ℝ) = (q : ℝ) * ((D Q : ℚ) : ℝ)
  simp


end Aux

end Helpers_lem_bnv_plt_section_lift
