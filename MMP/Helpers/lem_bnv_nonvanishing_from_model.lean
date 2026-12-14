module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts

/-!
Helpers of card `lem_bnv_nonvanishing_from_model`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bnv_nonvanishing_from_model` is a card.
-/

@[expose] public section

namespace Helpers_lem_bnv_nonvanishing_from_model

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori





section Aux

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- The pull-back of a unit of `K(X)` to a unit of `K(Y)` along `π`. -/
noncomputable def pullbackRingHom (π : Y ⟶ X) [IsDominant π] :
    RationalFunctions X →+* RationalFunctions Y :=
  (rationalFunctionsEquivFunctionField Y).symm.toRingHom.comp
    ((functionFieldMap π).comp (rationalFunctionsEquivFunctionField X).toRingHom)

noncomputable def pullbackUnit (π : Y ⟶ X) [IsDominant π] (φ : (RationalFunctions X)ˣ) :
    (RationalFunctions Y)ˣ :=
  Units.map (pullbackRingHom π).toMonoidHom φ

theorem pullbackUnit_surjective (π : Y ⟶ X) [IsDominant π] (hπ : IsBirationalMorphism π) :
    Function.Surjective (pullbackUnit π) := by
  have hb := hπ.functionFieldMap_bijective
  have hg : Function.Bijective (pullbackRingHom π) :=
    (rationalFunctionsEquivFunctionField Y).symm.bijective.comp
      (hb.comp (rationalFunctionsEquivFunctionField X).bijective)
  let e := RingEquiv.ofBijective _ hg
  intro χ
  exact ⟨(Units.mapEquiv e.toMulEquiv).symm χ, (Units.mapEquiv e.toMulEquiv).apply_symm_apply χ⟩



theorem isRCartier_of_isRCartierPullback {π : Y ⟶ X} {D : RDivisor X} {P : RDivisor Y}
    (h : MMP.Flips.IsRCartierPullback π D P) : MMP.Fourfold.RDivisor.IsRCartier D := by
  obtain ⟨m, r, L, L', hL, hD, -, -⟩ := h
  exact ⟨m, r, L, hL, fun Γ => by rw [hD, MMP.Fourfold.coeff_sum_smul_toRDivisor]⟩

end Aux



section Push

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]



end Push

end Helpers_lem_bnv_nonvanishing_from_model
