module
public import MMP.AlgebraicGeometry.Divisor.Basic

/-!
# The graph embedding of a morphism of projective varieties

Let `g : Z ⟶ B` be a morphism of projective varieties over a field `k`. Then there are an
integer `N` and a closed immersion `Z ⟶ ℙ^N_B = ℙ^N × B` over `B`; that is, `g` is a projective
morphism in the sense of `AlgebraicGeometry.IsProjectiveMorphism`. The embedding is the
composite of the graph `Z ⟶ Z ×_k B`, a closed immersion because `B` is separated over `k`, with
`j × 𝟙_B` for a closed immersion `j : Z ⟶ ℙ^N_k`.

## Main results

* `Mori.isProjectiveMorphism_of_isProjectiveVariety`: a `k`-morphism of projective varieties is
  a closed immersion into some `ℙ^N_B` followed by the projection to `B`.

## Implementation notes

* The varieties are taken over an arbitrary field `k`; the statement needs no hypothesis on `k`
  such as `k = ℂ`.
* The product `ℙ^N × B` is the relative projective space `ℙ^N_B`, the base change of `ℙ^N_ℤ` to
  `B`, which is the product of `ℙ^N_k` with `B` over `k`. The existence of a closed immersion
  `Z ⟶ ℙ^N_B` over `B` is then exactly `AlgebraicGeometry.IsProjectiveMorphism g`.

## References

* [J. Włodarczyk, *Cobordant blow-ups*](https://arxiv.org/abs/2203.03090)
* [Stacks Project, Tag 01KS](https://stacks.math.columbia.edu/tag/01KS)
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- **Graph embedding.** Let `g : Z ⟶ B` be a morphism of projective varieties over a field `k`.
Then there are `N` and a closed immersion of `Z` into the relative projective space `ℙ^N_B`
over `B`, i.e. `g` is a projective morphism. -/
@[mmp "lem_tzn1_graph_embedding"]
public theorem isProjectiveMorphism_of_isProjectiveVariety {k : Type u} [Field k] {Z B : Scheme.{u}}
    {sZ : Z ⟶ Spec (.of k)} {sB : B ⟶ Spec (.of k)} (hZ : IsProjectiveVariety k sZ)
    (hB : IsProjectiveVariety k sB) (g : Z ⟶ B) (hg : g ≫ sB = sZ) :
    IsProjectiveMorphism g := by
  have := hB.toIsVariety
  exact IsProjectiveMorphism.of_comp g sB (hg ▸ hZ.isProjective)

end MMP.Mori
