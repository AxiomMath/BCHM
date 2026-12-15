module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Divisor.Principal
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NefWeakModelStep

/-!
Helpers of card `lem_bcv_scaling_step_descent`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_scaling_step_descent` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_scaling_step_descent

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips




section Aux

/-- A curve contracted by `f` is contracted by every composite `f ≫ h`. -/
theorem isContractedBy_comp_aux {k : Type} [Field k] {X Z U : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {C : ProperCurve sX} {f : X ⟶ Z} (h : Z ⟶ U)
    (hC : C.IsContractedBy f) : C.IsContractedBy (f ≫ h) := fun x hx => by
  simp only [Scheme.Hom.comp_base, TopCat.comp_app, hC x hx]

/-- The degree of the class of a contracted curve. -/
theorem degree_relativeClass_aux {k : Type} [Field k] {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {f : X ⟶ Z} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (C : ProperCurve sX)
    (hC : C.IsContractedBy f) :
    RelativeNumericalCurveClasses.degree sX f L (C.relativeClass f hC) = C.degree k L := by
  rw [ProperCurve.relativeClass, RelativeNumericalCurveClasses.degree_relativeNumericalClass]
  exact OneCycle.degree_cycle ℝ L C


/-- If `φ` composed with an isomorphism `g` is the rational map of `f`, then `φ` is the rational
map of `f ≫ g⁻¹`. -/
theorem eq_toRationalMap_of_compHom_eq {X Y Z : Scheme.{0}} (φ : X.RationalMap Y)
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsIso g] (h : φ.compHom g = f.toRationalMap) :
    φ = (f ≫ inv g).toRationalMap := by
  have h1 : (φ.compHom g).compHom (inv g) = φ := by
    obtain ⟨φ, rfl⟩ := Scheme.PartialMap.toRationalMap_surjective φ
    rw [← Scheme.RationalMap.compHom_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap]
    congr 1
    ext <;> simp [Scheme.PartialMap.compHom]
  rw [← h1, h]
  rw [Scheme.Hom.toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    Scheme.Hom.toPartialMap_compHom]

/-- The pull-back of a Cartier divisor is the pull-back of the corresponding `ℝ`-divisor. -/
theorem isRCartierPullback_toRDivisor {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X} {B : Divisor X}
    (hBc : B.IsCartier)
    {hB : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ B.supp}
    {B' : Divisor Y} (h : B.IsPullback f hB B') :
    IsRCartierPullback f (Divisor.toRDivisor B) (Divisor.toRDivisor B') :=
  ⟨1, fun _ => 1, fun _ => B, fun _ => B', fun _ => hBc, by simp, fun _ => ⟨hB, h⟩, by simp⟩

end Aux

end Helpers_lem_bcv_scaling_step_descent
