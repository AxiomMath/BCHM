module
public import MMP.AlgebraicGeometry.Resolution.Blowup.VarietyBasic
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.CentreNonzero

/-!
# The schemes of the resolution of a variety are varieties

Let `𝓑𝓡` be a resolution functor over a field `k`, `X` a variety over `k` whose smooth locus
`X_sm` is nonempty, and `𝓑𝓡(X) = (X_i, Z_i)_{i ≤ r}`. Then every `X_i`, a `k`-scheme by
`X_i → X → Spec k`, is a variety over `k`.

By induction on `i`: the ideal sheaf of every centre `Z_i` on a variety `X_i` is nonzero, since
otherwise `X_{i+1}` and hence `X_r` would be empty, while `Π⁻¹(X_sm) ≅ X_sm ≠ ∅`; and the blow-up
of a variety along a nonzero ideal sheaf is a variety
(`Blowup.isVariety_blowUp_and_isProjective_and_isEffectiveCartierDivisor_and_isIso`).

## Main results

* `Resolution.ResolutionFunctor.isVariety_truncate_toBase_comp`: every `X_i` is a variety.

## Implementation notes

[Kollár, Thm. 3.36] is stated over `ℂ`; here the statement is made over an arbitrary field `k`.
The scheme `X_i` is the target of the truncation `(𝓑𝓡(X)).truncate i`, with structure morphism
`((𝓑𝓡(X)).truncate i).toBase ≫ s_X`. Since `truncate i` is the whole sequence for `i ≥ r`, the
bound `i ≤ r` is not needed. Since `𝓑𝓡` is only defined on disjoint unions of varieties, the
fact that `X` is one is passed explicitly as the hypothesis `hX`.

## References

* [J. Kollár, *Lectures on resolution of singularities*, Thm. 3.36]
-/

open CategoryTheory AlgebraicGeometry MMP.Mori

universe u

namespace MMP.Resolution

/-- Every truncation of a blow-up sequence of a variety, all of whose centres are nonzero, has a
variety as its last scheme. -/
private theorem isVariety_truncate_toBase_comp_aux {k : Type u} [Field k] :
    ∀ {X : Scheme.{u}} (B : ClosedBlowupSequence X) (f : X ⟶ Spec (.of k))
      [AlgebraicGeometry.IsVariety k f],
      (∀ (P : ClosedBlowupSequence X) (Z : P.target.IdealSheafData)
        (C : ClosedBlowupSequence (blowUp Z)), B = P.append (.cons Z C) → Z ≠ ⊥) →
      ∀ i : ℕ, AlgebraicGeometry.IsVariety k ((B.truncate i).toBase ≫ f) := by
  intro X B
  induction B with
  | nil X =>
    intro f _ _ i
    change AlgebraicGeometry.IsVariety k (𝟙 X ≫ f)
    rw [Category.id_comp]
    infer_instance
  | cons Z B ih =>
    intro f _ hB i
    have hZ : Z ≠ ⊥ := hB (.nil _) Z B rfl
    obtain ⟨hv, -⟩ := MMP.Blowup.isVariety_blowUp_and_isProjective_and_isEffectiveCartierDivisor_and_isIso
      f Z hZ
    cases i with
    | zero =>
      change AlgebraicGeometry.IsVariety k (𝟙 _ ≫ f)
      rw [Category.id_comp]
      infer_instance
    | succ i =>
      have := ih (blowUpToBase Z ≫ f) (fun P Z' C h => hB (.cons Z P) Z' C (by
        exact congrArg (ClosedBlowupSequence.cons Z) h))
        i
      change AlgebraicGeometry.IsVariety k (((B.truncate i).toBase ≫ blowUpToBase Z) ≫ f)
      rwa [Category.assoc]

/-- **The schemes of the resolution of a variety are varieties.** Let `𝓑𝓡` be a resolution
functor over `k` and `X` a variety over `k` with nonempty smooth locus. Then for every `i`, the
`i`-th scheme `X_i` of `𝓑𝓡(X)`, with structure morphism `X_i → X → Spec k`, is a variety
over `k`. -/
@[mmp "lem_tsr_res2_br_varieties"]
public theorem ResolutionFunctor.isVariety_truncate_toBase_comp {k : Type u} [Field k]
    (BR : ResolutionFunctor k) {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    [AlgebraicGeometry.IsVariety k sX] (hX : IsDisjointUnionOfVarieties sX)
    (hsm : (smoothLocus sX : Set X).Nonempty) (i : ℕ) :
    AlgebraicGeometry.IsVariety k (((BR.toFun sX hX).truncate i).toBase ≫ sX) := by
  refine isVariety_truncate_toBase_comp_aux (BR.toFun sX hX) sX ?_ i
  intro P Z C h
  refine ResolutionFunctor.ne_bot_of_toFun_eq_append_cons BR sX hX ?_ P Z C h
  intro h0
  obtain ⟨x, hx⟩ := hsm
  have : x ∈ (⊥ : X.Opens) := h0 ▸ hx
  exact this

end MMP.Resolution
