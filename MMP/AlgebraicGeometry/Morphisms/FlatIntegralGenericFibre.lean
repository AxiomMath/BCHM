module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr

/-!
# Flat schemes over an integral base with integral generic fibre

Let $T$ be an integral scheme with generic point $\eta$, and let $g : Z \to T$ be a flat morphism.
If the generic fibre $Z_\eta = Z \times_T \operatorname{Spec} \kappa(\eta)$ is integral, then $Z$
itself is integral.

## Main results

* `isIntegral_of_flat_of_isIntegral_fiber_genericPoint`: a flat morphism to an integral scheme
  whose generic fibre is integral has integral source.

## Implementation notes

The generic fibre is the scheme-theoretic fibre `Scheme.Hom.fiber` of $g$ over the generic point
`genericPoint` of $T$. No finiteness hypothesis is needed. Irreducibility of $Z$ holds because a
flat morphism is generalizing, so every point of $Z$ is a specialization of a point of the generic
fibre, whose image is irreducible. Reducedness holds because the inclusion
$\operatorname{Spec} \kappa(\eta) \to T$ is quasi-compact and scheme-theoretically dominant, hence
so is its flat base change, the inclusion of the generic fibre into $Z$.

## References

* [Stacks Project, Tag 0BCM](https://stacks.math.columbia.edu/tag/0BCM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- Let `T` be an integral scheme and `g : Z ⟶ T` a flat morphism whose generic fibre
`g.fiber (genericPoint T)` is integral. Then `Z` is integral. -/
@[mmp "lem_tzn2_stacks_flat_integral"]
public theorem isIntegral_of_flat_of_isIntegral_fiber_genericPoint {Z T : Scheme.{u}}
    (g : Z ⟶ T) [Flat g] [IsIntegral T] [IsIntegral (g.fiber (genericPoint T))] :
    IsIntegral Z := by
  let η : T := genericPoint T
  have hirr : IrreducibleSpace Z := by
    let j : g.fiber η ⟶ Z := g.fiberι η
    have hRange : IsIrreducible (Set.range j) := by
      simpa [j, Set.image_univ] using
        (IrreducibleSpace.isIrreducible_univ (g.fiber η)).image j j.continuous.continuousOn
    have hdense : closure (Set.range j) = Set.univ := by
      apply Set.eq_univ_iff_forall.mpr
      intro x _ htmem
      rcases htmem with ⟨ht, hsub⟩
      obtain ⟨z, hzx, hη⟩ := AlgebraicGeometry.Flat.generalizingMap g
        (genericPoint_specializes (g x))
      exact hzx.mem_closed ht (hsub ⟨(g.fiberHomeo η).symm ⟨z, hη⟩, by simp [j]⟩)
    have hZ : IsIrreducible (Set.univ : Set Z) := by
      rw [← hdense]
      exact hRange.closure
    exact { toPreirreducibleSpace := ⟨hZ.2⟩, toNonempty := ⟨hZ.1.some⟩ }
  have hred : IsReduced Z := by
    let i := T.fromSpecResidueField η
    have : IsDominant i := by
      simp [isDominant_iff, denseRange_iff_closure_range, T.range_fromSpecResidueField, η, i]
    have : IsSchemeTheoreticallyDominant i := .of_isDominant i
    have : QuasiCompact i := ⟨fun U _ _ => (Set.toFinite (i ⁻¹' U)).isCompact⟩
    have : IsReduced (pullback g i) := by
      simpa [Scheme.Hom.fiber, η, i] using
        (inferInstance : IsReduced (g.fiber (genericPoint T)))
    exact IsSchemeTheoreticallyDominant.isReduced (pullback.fst g i)
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end MMP
