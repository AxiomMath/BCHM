module
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Defs
public import MMP.AlgebraicGeometry.Resolution.Blowup.ExceptionalArbitraryCentre

/-!
# The centres of a resolution functor have nonzero ideal sheaves

Let `𝓑𝓡` be a resolution functor over a field `k`, `X` a disjoint union of varieties over `k`
whose smooth locus `X_sm` is nonempty, and `𝓑𝓡(X) = (X_i, Z_i)_{i ≤ r}`. Then for every `i < r`
the ideal sheaf of the centre `Z_i ⊆ X_i` is nonzero.

If the ideal sheaf of `Z_i` were zero, the blow-up `X_{i+1} = B_{Z_i}X_i` would be empty, hence so
would be every later `X_j`, each being a scheme over `X_{j-1}`; in particular `X_r = ∅`.
But the composite `Π : X_r → X` restricts to an isomorphism `Π⁻¹(X_sm) ≅ X_sm ≠ ∅`.

## Main results

* `ResolutionFunctor.ne_bot_of_toFun_eq_append_cons`: the centres of `𝓑𝓡(X)` have nonzero ideal
  sheaves.

## Implementation notes

The `i`-th step of `𝓑𝓡(X)` is singled out by writing `𝓑𝓡(X) = 𝐏 ⋆ (Z, 𝐂)` with
`ClosedBlowupSequence.append`: `𝐏` is the blow-up sequence `X_i → ⋯ → X_0 = X` of length `i`, `Z`
is the centre `Z_i ⊆ X_i = 𝐏.target`, and `𝐂` is the rest of the sequence, starting with
`X_{i+1} = B_{Z}X_i`. Closed subschemes are ideal sheaves
(`AlgebraicGeometry.Scheme.IdealSheafData`), the zero ideal sheaf being `⊥`.

The statement is made over any field `k`, for any disjoint union of varieties `X` over `k` and
every centre `Z_i`: the emptiness of `X_r` contradicts `X_sm ≠ ∅` without assuming that `k = ℂ`,
that `X` is a variety, or that `X_i` is a variety.

## References

* [J. Kollár, *Lectures on resolution of singularities*][kollar2007], Thm. 3.36
-/

open CategoryTheory AlgebraicGeometry MMP.Mori

universe u

namespace MMP.Resolution.ResolutionFunctor

private theorem target_append {X : Scheme.{u}} (P : ClosedBlowupSequence X)
    (C : ClosedBlowupSequence P.target) : (P.append C).target = C.target := by
  induction P with
  | nil X => rfl
  | cons Z B ih => exact ih C

private theorem eq_bot_of_isEmpty_target {X : Scheme.{u}} (B : ClosedBlowupSequence X)
    (hB : IsEmpty B.target) (U : X.Opens) (hU : IsIso (B.toBase ∣_ U)) : U = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  haveI := hU
  obtain ⟨y, -⟩ := (inferInstance : Surjective (B.toBase ∣_ U)).surj ⟨x, hx⟩
  exact (hB.false y.1).elim

/-- **The centres of a resolution are nonzero.** Let `𝓑𝓡` be a resolution functor over `k` and
`X` a disjoint union of varieties over `k` with nonempty smooth locus. If
`𝓑𝓡(X) = 𝐏 ⋆ (Z, 𝐂)`, i.e. `Z` is the centre blown up on `X_i = 𝐏.target` at the `i`-th step,
`i = 𝐏.length`, then the ideal sheaf of `Z` is nonzero. -/
@[mmp "lem_tsr_res2_br_centre_nonzero"]
public theorem ne_bot_of_toFun_eq_append_cons {k : Type u} [Field k] (BR : ResolutionFunctor k)
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (hX : IsDisjointUnionOfVarieties sX)
    (hsm : smoothLocus sX ≠ ⊥) (P : ClosedBlowupSequence X) (Z : P.target.IdealSheafData)
    (C : ClosedBlowupSequence (blowUp Z))
    (h : BR.toFun sX hX = P.append (.cons Z C)) :
    Z ≠ ⊥ := by
  rintro rfl
  haveI := (MMP.isIso_blowUpToBase_restrict_and_isEffectiveCartierDivisor_exceptionalIdeal
    (⊥ : P.target.IdealSheafData)).2.2.2 rfl
  have hE : IsEmpty (BR.toFun sX hX).target := by
    rw [h, target_append]
    exact ⟨fun y => this.false (C.toBase y)⟩
  exact hsm (eq_bot_of_isEmpty_target _ hE _ (BR.isIso_toBase_restrict_smoothLocus sX hX))

end MMP.Resolution.ResolutionFunctor
