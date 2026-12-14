module

public import StacksFrontier.AlgebraicGeometry.TwistedSheaf.Dimension

/-!
# Schemes of finite type over a field have natural-number dimension

A quasi-compact scheme `X` locally of finite type over a field `k` has finite Krull dimension:
it is covered by finitely many affine opens `Spec A` with `A` a finitely generated `k`-algebra,
each of dimension at most `trdeg_k A`. If `X` is moreover nonempty, its dimension is not `⊥`
either, so `dim X` is a natural number. This is the form in which the dimension of a variety
enters codimension computations, such as `dim X - 2` in the definition of an exceptional
divisor.

## Main results

* `AlgebraicGeometry.exists_topologicalKrullDim_eq_natCast_of_locallyOfFiniteType`: a nonempty
  quasi-compact scheme locally of finite type over a field has dimension `n` for some `n : ℕ`.

## Implementation notes

Only nonemptiness of `X` is assumed, not integrality: the closure of any point is an irreducible
closed subset, so the poset of irreducible closed subsets is nonempty. A variety, being
integral, satisfies this through the instance `[IsIntegral X] → Nonempty X`.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- A nonempty quasi-compact scheme locally of finite type over a field has natural-number
dimension. -/
theorem exists_topologicalKrullDim_eq_natCast_of_locallyOfFiniteType {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [CompactSpace X]
    [Nonempty X] : ∃ n : ℕ, topologicalKrullDim X = n := by
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.1 <| Order.krullDim_ne_bot_iff.2
    ⟨TopologicalSpace.IrreducibleCloseds.closureSingleton (Classical.arbitrary X)⟩
  lift n to ℕ using by
    rintro rfl; exact topologicalKrullDim_ne_top_of_locallyOfFiniteType k f hn.symm
  exact ⟨n, hn.symm⟩

end AlgebraicGeometry
