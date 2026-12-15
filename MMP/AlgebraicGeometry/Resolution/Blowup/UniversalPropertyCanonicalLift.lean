module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.BlowupSequence

/-!
# The universal property of the blow-up

Let `X` be a scheme, `I` a quasi-coherent ideal sheaf on `X` and `b : Bl_I X ⟶ X` the blow-up
of `X` along `I`. For a morphism `g : T ⟶ X` such that the inverse image ideal `g⁻¹ I · 𝒪_T` is
invertible (that is, `g⁻¹ V(I)` is an effective Cartier divisor on `T`), there is a unique
morphism `T ⟶ Bl_I X` over `X`.

## Main results

* `existsUnique_comp_blowUpToBase_eq'`: the universal property of the blow-up.

## Implementation notes

The ideal sheaf is recorded as `I : X.IdealSheafData`, a quasi-coherent ideal sheaf; no coherence
hypothesis is imposed. The inverse image ideal `g⁻¹ I · 𝒪_T` is `I.comap g`, and its invertibility
is `Stacks.Divisors.IsEffectiveCartierDivisor (I.comap g)`.

## References

* [The Stacks Project, Tag 0806][stacks-project]
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- **Universal property of the blow-up** (Stacks 0806). If `g : T ⟶ X` pulls the ideal sheaf
`I` back to an invertible ideal `g⁻¹ I · 𝒪_T`, then `g` factors uniquely through the blow-up
`Bl_I X ⟶ X`. -/
@[mmp "lem_tsr_lib_blowup_universal"]
public theorem existsUnique_comp_blowUpToBase_eq' {X T : Scheme.{u}} (I : X.IdealSheafData)
    (g : T ⟶ X) (hg : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap g)) :
    ∃! h : T ⟶ blowUp I, h ≫ blowUpToBase I = g :=
  ⟨blowUpLift I g hg, blowUpLift_comp I g hg, fun h hh => blowUpLift_unique I g hg h hh⟩

end MMP
