module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Flip.RelativeNumericalFlopsLemmas

/-!
# Dimension of a scheme with fibres of bounded dimension

Let `g : W ⟶ T` be a morphism of schemes locally of finite type over a field `k`, with `W`
irreducible. If every fibre `g⁻¹(t)` has dimension at most `d`, then
`dim W ≤ dim \overline{g(W)} + d`. The fibre `W_η` of `g` over the generic point `η` of
`\overline{g(W)}` satisfies `dim W = dim W_η + dim \overline{g(W)}` and `dim W_η ≤ d`.

## Main results

* `topologicalKrullDim_le_closure_range_add_of_fiber_le`: if all fibres of `g` have dimension at
  most `d`, then `dim W ≤ dim \overline{g(W)} + d`.

## Implementation notes

Dimensions are topological Krull dimensions, valued in `WithBot ℕ∞`; the fibre `g⁻¹(t)` is the
scheme-theoretic fibre `g.fiber t`, whose underlying space is homeomorphic to the set-theoretic
fibre. Rather than varieties, `W` and `T` are arbitrary `k`-schemes locally of finite type, with
`W` irreducible.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- **Fibre dimension bound.** Let `g : W ⟶ T` be a morphism of `k`-schemes locally of finite type,
with `W` irreducible. If every fibre of `g` has dimension at most `d`, then
`dim W ≤ dim \overline{g(W)} + d`. -/
@[mmp "lem_cbf_stacks_fibre_dimension_bound"]
public theorem topologicalKrullDim_le_closure_range_add_of_fiber_le {k : Type u} [Field k]
    {W T : Scheme.{u}} (sW : W ⟶ Spec (.of k)) (sT : T ⟶ Spec (.of k))
    [IrreducibleSpace W] [LocallyOfFiniteType sW] [LocallyOfFiniteType sT]
    (g : W ⟶ T) (hg : g ≫ sT = sW) (d : ℕ)
    (hd : ∀ t : T, topologicalKrullDim (g.fiber t) ≤ d) :
    topologicalKrullDim W ≤ topologicalKrullDim (closure (Set.range g.base)) + d := by
  rw [MMP.Flips.topologicalKrullDim_eq_fiber_add_closure_range g k sW sT hg, add_comm]
  exact add_le_add_right (hd _) _

end MMP
