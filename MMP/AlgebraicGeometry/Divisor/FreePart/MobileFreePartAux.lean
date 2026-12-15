module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Divisor.LocalSectionDivisor
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
Helpers of card `lem_bsl_free_part`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_free_part` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_free_part

open CategoryTheory AlgebraicGeometry Opposite
open MMP.Mori MMP.Flips




section Charts

variable {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y]

/-- The restriction to `W` of a rational function. -/
noncomputable def resRF' (W : Y.Opens) (u : RationalFunctions Y) :
    ToType ((rationalFunctionsPresheaf Y).obj (op W)) := fun Z => u Z.1

theorem resRF'_mul (W : Y.Opens) (u v : RationalFunctions Y) :
    resRF' W (u * v) = resRF' W u * resRF' W v := rfl

theorem resRF'_one (W : Y.Opens) : resRF' W (1 : RationalFunctions Y) = 1 := rfl



/-- The image in `𝒦_Y(W')` of the restriction of the local generator `f` is the restriction of the
rational function `φ`. -/
theorem toRat_map_eq_resRF' {W W' : Y.Opens} (hW : W' ≤ W) (f : Γ(Y, W))
    (φ : (RationalFunctions Y)ˣ)
    (hf : ∀ (Z : irreducibleComponents Y) (hZ : componentGenericPoint Y Z ∈ W),
      (φ : RationalFunctions Y) Z = (Y.presheaf.germ W _ hZ).hom f) :
    (toRationalFunctionsPresheaf Y).app (op W') (Y.presheaf.map (homOfLE hW).op f) =
      resRF' W' (φ : RationalFunctions Y) := by
  funext Z
  rw [toRationalFunctionsPresheaf_app_map]
  exact (hf Z.1 (hW Z.2)).symm


theorem res_res {W₁ W₂ W₃ : Y.Opens} (h₁ : W₂ ≤ W₁) (h₂ : W₃ ≤ W₂) (s : Γ(Y, W₁)) :
    (Y.presheaf.map (homOfLE h₂).op).hom ((Y.presheaf.map (homOfLE h₁).op).hom s) =
      (Y.presheaf.map (homOfLE (h₂.trans h₁)).op).hom s := by
  rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]
  rfl

end Charts

section Charts'

variable {Y : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- **Charts of the Weil divisor of an effective Cartier divisor.** An effective Cartier divisor
`J` on `Y` has a Weil divisor `D` with, near every point `x`, a local generator `f` of the ideal
`J` whose associated rational function is a local equation of `D`. -/
theorem exists_divisor_charts (J : Y.IdealSheafData)
    (hJ : Stacks.Divisors.IsEffectiveCartierDivisor J) :
    ∃ D : Divisor Y, ∀ x : Y, ∃ (W : Y.Opens) (_ : x ∈ W) (f : Γ(Y, W))
      (ha : ∀ (Z : irreducibleComponents Y) (hZ : componentGenericPoint Y Z ∈ W),
        (Y.presheaf.germ W _ hZ).hom f ≠ 0),
      (∀ (y : Y) (hy : y ∈ W),
        IdealSheafData.stalk J y = Ideal.span {(Y.presheaf.germ W y hy).hom f}) ∧
      D.IsLocalEquation W (MMP.Threefold.Resolution.sectionUnit f ha) := by
  classical
  choose W hW hxW f hf hspan using
    Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor J hJ
  have hgerm : ∀ x y (hy : y ∈ W x), IdealSheafData.stalk J y =
      Ideal.span {(Y.presheaf.germ (W x) y hy).hom (f x)} := by
    intro x y hy
    rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ J y ⟨W x, hW x⟩ hy, hspan,
      Ideal.map_span, Set.image_singleton]
  have ha : ∀ x (Z : irreducibleComponents Y) (hZ : componentGenericPoint Y Z ∈ W x),
      (Y.presheaf.germ (W x) _ hZ).hom (f x) ≠ 0 := fun x Z hZ =>
    nonZeroDivisors.ne_zero (Stacks.Divisors.germ_mem_nonZeroDivisors (hW x) (hf x) _ hZ)
  obtain ⟨D, hD⟩ := MMP.Threefold.Resolution.exists_divisor_isLocalEquation_sectionUnit W
    (fun x => ⟨x, hxW x⟩) f ha
    fun i j y hi hj => Ideal.span_singleton_eq_span_singleton.1
      ((hgerm i y hi).symm.trans (hgerm j y hj))
  exact ⟨D, fun x => ⟨W x, hxW x, f x, ha x, hgerm x, hD x⟩⟩



end Charts'


end Helpers_lem_bsl_free_part
