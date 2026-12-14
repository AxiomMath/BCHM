module

public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersectionLeadingTerm

/-!
# Dimension of an integral scheme locally of finite type over a field

An integral scheme `X` locally of finite type over a field `k` has natural-number Krull
dimension. It is nonempty, so its dimension is not `⊥`; and every integral closed subscheme of a
scheme locally of finite type over `k`, `X` itself among them, has finite dimension. Unlike the
quasi-compact statement `AlgebraicGeometry.exists_topologicalKrullDim_eq_natCast`, no
quasi-compactness is assumed: integrality replaces it.

## Main results

* `AlgebraicGeometry.exists_topologicalKrullDim_eq_natCast_of_isIntegral`: an integral scheme
  locally of finite type over a field has natural-number dimension.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- An integral scheme locally of finite type over a field has natural-number dimension. -/
theorem exists_topologicalKrullDim_eq_natCast_of_isIntegral {k : Type u} [Field k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX] [IsIntegral X] :
    ∃ n : ℕ, topologicalKrullDim X = n := by
  have hlt := topologicalKrullDim_lt_top_of_isIntegral k sX (𝟙 X)
  induction hd : topologicalKrullDim X using WithBot.recBotCoe with
  | bot =>
    exact ((Order.krullDim_eq_bot_iff.mp hd).false
      (TopologicalSpace.IrreducibleCloseds.closureSingleton (genericPoint X))).elim
  | coe d =>
    lift d to ℕ using fun h ↦ hlt.ne (by rw [hd, h]; rfl)
    exact ⟨d, rfl⟩

end AlgebraicGeometry
