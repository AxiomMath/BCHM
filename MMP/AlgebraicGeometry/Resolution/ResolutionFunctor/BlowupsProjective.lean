module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Defs
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective

/-!
# The blow-ups of a resolution functor are projective

Let `𝓑𝓡` be a resolution functor over a field `k`, `X` a disjoint union of varieties over `k`,
and `𝓑𝓡(X) = (X_i, Z_i)_{i ≤ r}` with blow-ups `π_i : X_{i+1} = B_{Z_i}X_i → X_i`. Then every
`π_i`, `i < r`, is projective.

Indeed `X` is of finite type over `k`, hence noetherian. If `X_i` is locally noetherian, the
ideal sheaf of `Z_i` is of finite type, so the blow-up `π_i` is projective, in particular of
finite type, and `X_{i+1}` is again locally noetherian.

## Main results

* `ResolutionFunctor.isGrothendieckProjective_blowUpToBase_of_toFun_eq_append_cons`:
  the blow-ups of `𝓑𝓡(X)` are projective.

## Implementation notes

The `i`-th step of `𝓑𝓡(X)` is singled out by writing `𝓑𝓡(X) = 𝐏 ⋆ (Z, 𝐂)` with
`ClosedBlowupSequence.append`: `𝐏` is the blow-up sequence `X_i → ⋯ → X_0 = X` of length `i`,
`Z` is the centre `Z_i ⊆ X_i = 𝐏.target`, and `𝐂` is the rest of the sequence, starting with
`X_{i+1} = B_{Z}X_i`. The blow-up `π_i` is `AlgebraicGeometry.blowUpToBase Z`.

In [kollar2007], Thm. 3.36, `X` is a variety over `ℂ` with `X_sm ≠ ∅`, which makes each `X_i` a
variety and each centre nonzero. Neither is needed: the blow-up of a locally noetherian scheme
along any ideal sheaf is projective (the blow-up along the zero ideal sheaf is empty). So the
statement is made over any field and for any disjoint union of varieties `X`, the domain of `𝓑𝓡`.

## References

* [J. Kollár, *Lectures on resolution of singularities*][kollar2007], Thm. 3.36
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Resolution.ResolutionFunctor

private theorem isLocallyNoetherian_target {X : Scheme.{u}}
    (P : ClosedBlowupSequence X) (hX : IsLocallyNoetherian X) : IsLocallyNoetherian P.target := by
  induction P with
  | nil X => exact hX
  | cons Z B ih =>
    haveI := hX
    have hft : Z.IsFiniteType := TwoStepTower.isFiniteType_of_isLocallyNoetherian Z
    haveI : IsProper (blowUpToBase Z) := TwoStepTower.isProper_blowUpToBase hft
    exact ih (LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase Z))

/-- **The blow-ups of a resolution are projective.** Let `𝓑𝓡` be a resolution functor over `k`
and `X` a disjoint union of varieties over `k`. If `𝓑𝓡(X) = 𝐏 ⋆ (Z, 𝐂)`, i.e. `Z` is the centre
blown up on `X_i = 𝐏.target` at the `i`-th step, `i = 𝐏.length`, then the blow-up
`π_i : B_Z X_i ⟶ X_i` is projective. -/
@[mmp "lem_tsr_res2_br_blowups_projective"]
public theorem isGrothendieckProjective_blowUpToBase_of_toFun_eq_append_cons {k : Type u}
    [Field k] (BR : ResolutionFunctor k) {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    (hX : IsDisjointUnionOfVarieties sX) (P : ClosedBlowupSequence X)
    (Z : P.target.IdealSheafData) (C : ClosedBlowupSequence (blowUp Z))
    (h : BR.toFun sX hX = P.append (.cons Z C)) :
    IsGrothendieckProjective (blowUpToBase Z) := by
  haveI : LocallyOfFiniteType sX := hX.1
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : IsLocallyNoetherian P.target := isLocallyNoetherian_target P inferInstance
  exact Stacks.Blowup.isProjective_blowUpToBase Z
    (TwoStepTower.isFiniteType_of_isLocallyNoetherian Z)

end MMP.Resolution.ResolutionFunctor
