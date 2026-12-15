module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Canonical.Basic
public import MMP.AlgebraicGeometry.MMP.Threefold.Canonical
public import MMP.AlgebraicGeometry.Positivity.RelativeNefSum
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyExistence

/-!
Helpers of card `lem_bsl_bad_plt_canonical_choice`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bsl_bad_plt_canonical_choice` is a card.
-/

@[expose] public section

namespace Helpers_lem_bsl_bad_plt_canonical_choice

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips





section Aux


/-- A principal divisor is numerically trivial, hence nef over any base. -/
theorem isRelativelyNef_principal {k : Type u} [Field k] {Y V : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} [QuasiCompact sY] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {g : Y ⟶ V} (ψ : (RationalFunctions Y)ˣ) :
    IsRelativelyNef k sY g (Divisor.toRDivisor (principalDivisor ψ)) := by
  have hcart := Divisor.isCartier_principalDivisor ψ
  refine ⟨1, fun _ => 1, fun _ => principalDivisor ψ, fun _ => hcart, by simp, fun C _ x hx => ?_⟩
  obtain ⟨hL, d, -, hd, rfl⟩ := hx
  have h0 := Divisor.degreeOn_eq_zero_of_linearlyEquivalent sY C.ι C.dim_le hcart
    (Divisor.linearlyEquivalent_principalDivisor_zero ψ)
  have h1 := (hd 0).eq_degreeOn
  simp [h1, h0]


end Aux

end Helpers_lem_bsl_bad_plt_canonical_choice
