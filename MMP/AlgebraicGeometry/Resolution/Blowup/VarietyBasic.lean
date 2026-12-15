module

public import MMP.AlgebraicGeometry.Resolution.Blowup.VarietyProjective

/-!
# Basic properties of blow-ups of varieties

Let `X` be a variety over a field `k` with structure morphism `f`, and let `I` be a non-zero ideal
sheaf on `X`. Then `blowUp I`, with structure morphism `blowUpToBase I ≫ f`, is a variety over
`k`, the blow-up `blowUpToBase I : blowUp I ⟶ X` is projective, the inverse image of `I` on
`blowUp I` is an invertible ideal sheaf, and `blowUpToBase I` is an isomorphism over the
complement of the support of `I`.

## Main results

* `isVariety_blowUp_and_isProjective_and_isEffectiveCartierDivisor_and_isIso`: the blow-up of a
  variety along a non-zero ideal sheaf is a variety, projective over the base, with invertible
  inverse image ideal, and an isomorphism away from the support of the ideal.

## Implementation notes

The blow-up is `AlgebraicGeometry.blowUp I` with structure morphism
`AlgebraicGeometry.blowUpToBase I`. Ideal sheaves are `Scheme.IdealSheafData`, and "non-zero" is
`I ≠ ⊥`. A variety is locally noetherian, so every ideal sheaf on it is of finite type, hence
coherent; no coherence hypothesis is needed. That the ideal sheaf of `I.comap (blowUpToBase I)`
is an invertible `𝒪`-module is `Stacks.Divisors.IsEffectiveCartierDivisor`. The complement of the
support of `I` is `I.support.compl`, and being an isomorphism over it means that the restriction
`blowUpToBase I ∣_ I.support.compl` is an isomorphism. Projectivity is
`AlgebraicGeometry.IsProjective` ([Stacks, Tag 01W8]).

## References

* [Stacks, Tags 02ND, 02NS, 0806]
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Blowup

/-- **Basic properties of blow-ups.** Let `X` be a variety over `k` with structure morphism `f`
and `I ≠ ⊥` an ideal sheaf on `X`. Then `blowUp I`, with structure morphism `blowUpToBase I ≫ f`,
is a variety over `k`; `blowUpToBase I` is projective; the inverse image of `I` on `blowUp I` is
an invertible ideal (an effective Cartier divisor); and `blowUpToBase I` is an isomorphism over
the complement of the support of `I`. -/
@[mmp "lem_tsr_lib_blowup_basic"]
public theorem isVariety_blowUp_and_isProjective_and_isEffectiveCartierDivisor_and_isIso
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsVariety k f]
    (I : X.IdealSheafData) (hI : I ≠ ⊥) :
    IsVariety k (blowUpToBase I ≫ f) ∧ IsProjective (blowUpToBase I) ∧
      Stacks.Divisors.IsEffectiveCartierDivisor (I.comap (blowUpToBase I)) ∧
      IsIso (blowUpToBase I ∣_ I.support.compl) := by
  obtain ⟨hvar, hproj, -⟩ :=
    MMP.Flips.ResolutionInputs.isVariety_blowUp_and_isProjective_and_isBirational f I hI
  exact ⟨hvar, hproj, Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I,
    isIso_blowUpToBase_restrict_compl_support I⟩

end MMP.Blowup

end
