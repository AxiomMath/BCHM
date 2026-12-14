module
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap
public import StacksFrontier.AlgebraicGeometry.Blowup.RegularSurfaceBlowupGlobal

/-!
# Basic properties of the blow-up along an arbitrary centre

For a scheme `X` and a closed subscheme `Z ⊆ X` with quasi-coherent ideal sheaf `I`, the blow-up
`b : X' = Bl_I X ⟶ X` of `X` along `I` is an isomorphism over the open complement `X ∖ Z`, and
the inverse image ideal `b⁻¹ I · 𝒪_{X'}` is an invertible `𝒪_{X'}`-module, i.e. the exceptional
divisor `b⁻¹(Z)` is an effective Cartier divisor. The morphism `b` is an isomorphism when `Z = ∅`,
and `X' = ∅` when `I = 0`.

## Main results

* `isIso_blowUpToBase_restrict_and_isEffectiveCartierDivisor_exceptionalIdeal`: the blow-up `b`
  is an isomorphism over `X ∖ Z`, the ideal `b⁻¹ I · 𝒪_{X'}` is invertible, `b` is an
  isomorphism when `Z = ∅`, and `X' = ∅` when `I = 0`.

## Implementation notes

The closed subscheme `Z` is recorded by its ideal sheaf `I : X.IdealSheafData`, so `X ∖ Z` is
the open `I.support.compl`, `Z = ∅` reads `I.support = ⊥`, and `I = 0` reads `I = ⊥`. The
inverse image ideal `b⁻¹ I · 𝒪_{X'}` is `AlgebraicGeometry.exceptionalIdeal I`, and its
invertibility is `Stacks.Divisors.IsEffectiveCartierDivisor`, which is by definition the
invertibility of the ideal sheaf of the closed subscheme it cuts out.

## References

* [The Stacks Project, Tag 02OS][stacks-project]
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

/-- **Blow-ups along arbitrary centres** (Stacks 02OS). For a closed subscheme of `X` with
ideal sheaf `I`, the blow-up `b : Bl_I X ⟶ X` restricts to an isomorphism over the complement of
the centre, the inverse image ideal `b⁻¹ I · 𝒪` is an effective Cartier divisor (an invertible
ideal sheaf), `b` is an isomorphism if the centre is empty, and `Bl_I X` is empty if `I = 0`. -/
@[mmp "lem_tsr_lib_blowup_exceptional"]
public theorem isIso_blowUpToBase_restrict_and_isEffectiveCartierDivisor_exceptionalIdeal
    {X : Scheme.{u}} (I : X.IdealSheafData) :
    IsIso (blowUpToBase I ∣_ I.support.compl) ∧
      Stacks.Divisors.IsEffectiveCartierDivisor (exceptionalIdeal I) ∧
      (I.support = ⊥ → IsIso (blowUpToBase I)) ∧
      (I = ⊥ → IsEmpty (blowUp I)) := by
  refine ⟨isIso_blowUpToBase_restrict_compl_support I,
    Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I, fun h => ?_, fun h => ?_⟩
  · have hU : I.support.compl = ⊤ := by
      ext x
      simp [h]
    have := isIso_blowUpToBase_restrict_compl_support I
    rw [hU] at this
    exact (MMP.Mori.isBiregular_top_iff _).mp this
  · subst h
    exact isEmpty_blowUp_bot X

end MMP
