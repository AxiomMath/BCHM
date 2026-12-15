module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Defs
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Varieties

/-!
# The resolution of a variety is a smooth variety

Let $\mathcal{BR}$ be a resolution functor over a field $k$, and let $X$ be a variety over $k$,
with structure morphism $s_X : X \to \operatorname{Spec} k$, whose smooth locus is nonempty. The
functor sends $X$ to a sequence of blow-ups $X_r \to \dots \to X_0 = X$; write $\Pi : X_r \to X$
for their composite, so that $X_r$ is a $k$-scheme via $s_X \circ \Pi$. Then $X_r$ is a smooth
variety over $k$.

The scheme $X_r$ is smooth over $k$ because a resolution functor is required to make the last
scheme of the sequence of blow-ups smooth over $k$, and $X_r$ is a variety since every scheme of
the sequence is one.

## Main results

* `ResolutionFunctor.isSmoothVariety_toBase_comp`: the last scheme $X_r$ of the sequence of
  blow-ups $\mathcal{BR}(X)$ is a smooth variety over $k$.

## Implementation notes

The statement in [KollarResolution], Thm. 3.36, is over $\mathbb{C}$; here $k$ is an arbitrary
field. The theorem takes as an explicit argument a proof that $X$ is a disjoint union of
varieties, since $\mathcal{BR}$ is only defined on disjoint unions of varieties. A smooth variety
is a variety whose structure morphism is smooth.

## References

* [J. Kollár, *Lectures on resolution of singularities*][KollarResolution], Thm. 3.36
-/

open CategoryTheory AlgebraicGeometry MMP.Mori

universe u

namespace MMP.Resolution

private theorem truncate_length {X : Scheme.{u}} (B : ClosedBlowupSequence X) :
    B.truncate B.length = B := by
  induction B with
  | nil _ => rfl
  | cons Z B ih =>
    change ClosedBlowupSequence.cons Z (B.truncate B.length) = _
    rw [ih]

/-- **The resolution of a variety is a smooth variety.** Let `𝓑𝓡` be a resolution functor over
`k` and `X` a variety over `k` with nonempty smooth locus. Then the last scheme `X_r` of `𝓑𝓡(X)`,
with structure morphism `X_r → X → Spec k`, is a smooth variety over `k`. -/
@[mmp "lem_tsr_res2_br_smooth"]
public theorem ResolutionFunctor.isSmoothVariety_toBase_comp {k : Type u} [Field k]
    (BR : ResolutionFunctor k) {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    [AlgebraicGeometry.IsVariety k sX] (hX : IsDisjointUnionOfVarieties sX)
    (hsm : (smoothLocus sX : Set X).Nonempty) :
    IsSmoothVariety k ((BR.toFun sX hX).toBase ≫ sX) := by
  have h1 := ResolutionFunctor.isVariety_truncate_toBase_comp BR sX hX hsm
    (BR.toFun sX hX).length
  rw [truncate_length] at h1
  haveI : LocallyOfFinitePresentation ((BR.toFun sX hX).toBase ≫ sX) :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType
      (f := (BR.toFun sX hX).toBase ≫ sX)).mpr h1.toLocallyOfFiniteType
  haveI : Smooth ((BR.toFun sX hX).toBase ≫ sX) :=
    (isSmoothScheme_iff _).1 (BR.isSmoothScheme_toBase_comp sX hX)
  exact IsSmoothVariety.mk

end MMP.Resolution
