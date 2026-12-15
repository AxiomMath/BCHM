module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Defs
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Varieties
public import MMP.AlgebraicGeometry.MMP.Abundance.Basic

/-!
# The resolution of a variety is birational

Let $\mathcal{BR}$ be a resolution functor over a field $k$ and $X$ a variety over $k$ whose
smooth locus $X_{sm}$ is nonempty. Then the composite $\Pi : X_r \to X$ of the blow-up sequence
$\mathcal{BR}(X)$, where $X_r$ is the target of its last blow-up, is a birational morphism.

Indeed $\Pi$ restricts to an isomorphism $\Pi^{-1}(X_{sm}) \to X_{sm}$; the open $X_{sm}$ is
nonempty in the irreducible scheme $X$, hence dense, and $X_r$ is a variety, so the nonempty open
$\Pi^{-1}(X_{sm})$ is dense in $X_r$ as well.

## Main results

* `ResolutionFunctor.isBirationalMorphism_toBase`: the composite `(BR.toFun sX hX).toBase` is a
  birational morphism.

## Implementation notes

Kollár [Kollar2007] works over $\mathbb{C}$; here the statement is made over an arbitrary field
$k$, keeping the hypothesis that $X_{sm}$ is nonempty. Since $\mathcal{BR}$ is only defined on
disjoint unions of varieties, the hypothesis `IsDisjointUnionOfVarieties sX` is passed explicitly.
Birationality of a morphism is `Mori.IsBirationalMorphism`.

## References

* [J. Kollár, *Lectures on resolution of singularities*][Kollar2007], Thm. 3.36
-/

open CategoryTheory AlgebraicGeometry MMP.Mori

universe u

namespace MMP.Resolution

/-- Truncating a blow-up sequence at its length gives the whole sequence. -/
private theorem truncate_length_aux {X : Scheme.{u}} (B : ClosedBlowupSequence X) :
    B.truncate B.length = B := by
  induction B with
  | nil _ => rfl
  | cons Z B ih =>
    change ClosedBlowupSequence.cons Z (B.truncate B.length) = _
    rw [ih]

/-- **The resolution of a variety is birational.** Let $\mathcal{BR}$ be a resolution functor
over $k$ and $X$ a variety over $k$ with nonempty smooth locus. Then the composite
$\Pi : X_r \to X$ of the blow-up sequence $\mathcal{BR}(X)$ is a birational morphism. -/
@[mmp "lem_tsr_res2_br_birational"]
public theorem ResolutionFunctor.isBirationalMorphism_toBase {k : Type u} [Field k]
    (BR : ResolutionFunctor k) {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    [AlgebraicGeometry.IsVariety k sX] (hX : IsDisjointUnionOfVarieties sX)
    (hsm : (smoothLocus sX : Set X).Nonempty) :
    IsBirationalMorphism (BR.toFun sX hX).toBase := by
  have hv := BR.isVariety_truncate_toBase_comp sX hX hsm (BR.toFun sX hX).length
  rw [truncate_length_aux] at hv
  have hirr : IrreducibleSpace (BR.toFun sX hX).target := by
    have := hv.toIsIntegral
    infer_instance
  have hirrX : IrreducibleSpace X := by
    have := (inferInstance : AlgebraicGeometry.IsVariety k sX).toIsIntegral
    infer_instance
  have hiso := BR.isIso_toBase_restrict_smoothLocus sX hX
  have hU : (((BR.toFun sX hX).toBase ⁻¹ᵁ smoothLocus sX : (BR.toFun sX hX).target.Opens) :
      Set (BR.toFun sX hX).target).Nonempty := by
    obtain ⟨x, hx⟩ := hsm
    exact ⟨((inv ((BR.toFun sX hX).toBase ∣_ smoothLocus sX)) ⟨x, hx⟩).1,
      ((inv ((BR.toFun sX hX).toBase ∣_ smoothLocus sX)) ⟨x, hx⟩).2⟩
  refine MMP.Flips.isBirationalMorphism_of_isIso_resLE (BR.toFun sX hX).toBase _ _ hU hsm le_rfl ?_
  rwa [Scheme.Hom.resLE_eq_morphismRestrict]

end MMP.Resolution
