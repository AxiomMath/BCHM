module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Pullbacks.MainComponent
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# The main component of a base change is projective

Let `g : Z ⟶ B` and `β : B' ⟶ B` be morphisms of schemes with `B'` irreducible, and let `Z'` be the
main component of `Z ×_B B'` (`genericFiberMainComponent`). If `β` is projective, then the
projection `Z' ⟶ Z`, the inclusion of `Z'` into `Z ×_B B'` followed by the first projection, is
projective: the first projection `Z ×_B B' ⟶ Z` is a base change of `β`, and a closed immersion
followed by a projective morphism is projective.

## Main results

* `isGrothendieckProjective_genericFiberMainComponent_subschemeι_comp_fst`: if `β` is
  projective, then `Z' ⟶ Z` is projective.

## Implementation notes

Abramovich and Karu work with varieties, `g` dominant and `β` birational. None of this is needed:
projectivity is stable under base change, and composing the closed immersion
`Z' ⟶ Z ×_B B'` with a closed immersion `Z ×_B B' ⟶ ℙ_Z(ℰ)` over `Z` gives a closed immersion
over `Z`, so no quasi-compactness or quasi-separatedness of `Z` is required.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

/-- **The main component of a base change is projective.** If `β : B' ⟶ B` is projective, then
the projection `Z' ⟶ Z` from the main component `Z'` of `Z ×_B B'` is projective. -/
@[mmp "lem_tzn1_main_component_projective"]
public theorem isGrothendieckProjective_genericFiberMainComponent_subschemeι_comp_fst
    {Z B B' : Scheme.{u}} (g : Z ⟶ B) (β : B' ⟶ B) [IrreducibleSpace B']
    (hβ : IsGrothendieckProjective β) :
    IsGrothendieckProjective ((genericFiberMainComponent g β).subschemeι ≫ pullback.fst g β) := by
  obtain ⟨E, h1, h2, hqc, i, hi, hcomp⟩ := IsProjective.pullback_fst g hβ
  exact ⟨E, h1, h2, hqc, _ ≫ i, inferInstance, by rw [Category.assoc, hcomp]⟩

end MMP

end
