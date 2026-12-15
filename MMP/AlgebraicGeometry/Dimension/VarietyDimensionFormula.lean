module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Dimension.HeightCoheight
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction

/-!
# The dimension formula on a variety

Let `X` be an integral scheme locally of finite type over a field `k` (for instance a variety
over `k`), and let `W ⊆ X` be an irreducible closed subset with generic point `η`. Then
`dim W + dim 𝒪_{X,η} = dim X`, and the codimension of `W` in `X` is `dim 𝒪_{X,η}`. In
particular `dim 𝒪_{X,x} = dim X` at every closed point `x`, and `W` has codimension one if and
only if `dim 𝒪_{X,η} = 1`, if and only if `dim W + 1 = dim X`.

## Main results

* `dimension_formula_of_isGenericPoint`: the dimension formula and its consequences.

## Implementation notes

Dimensions of spaces are `topologicalKrullDim`, dimensions of local rings are `ringKrullDim`,
and the codimension of `W` is `codimension W`, the coheight of `W` among irreducible closed
subsets. Codimension one is characterised by `dim W + 1 = dim X` rather than
`dim W = dim X - 1`; the two are equivalent since all dimensions involved are finite. The
hypotheses are integrality of `X` and local finite type of the structure morphism; separatedness
and quasi-compactness are not assumed.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
* [Stacks Project, Tag 02IZ](https://stacks.math.columbia.edu/tag/02IZ)
-/

open AlgebraicGeometry Topology TopologicalSpace Order

universe u

namespace MMP

/-- **Dimension formula on a variety.** Let `X` be an integral scheme locally of finite type over
a field `k` and `W` an irreducible closed subset of `X` with generic point `η`. Then
`dim W + dim 𝒪_{X,η} = dim X`; the codimension of `W` is `dim 𝒪_{X,η}`; the local ring at every
closed point has dimension `dim X`; and `W` has codimension one iff `dim 𝒪_{X,η} = 1`, iff
`dim W + 1 = dim X`. -/
@[mmp "lem_tsr_lib_variety_dimension_formula"]
public theorem dimension_formula_of_isGenericPoint {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType f]
    {W : IrreducibleCloseds X} {η : X} (hη : IsGenericPoint η (W : Set X)) :
    topologicalKrullDim (W : Set X) + ringKrullDim (X.presheaf.stalk η) = topologicalKrullDim X ∧
    (codimension W : WithBot ℕ∞) = ringKrullDim (X.presheaf.stalk η) ∧
    (∀ x : X, IsClosed {x} → ringKrullDim (X.presheaf.stalk x) = topologicalKrullDim X) ∧
    (codimension W = 1 ↔ ringKrullDim (X.presheaf.stalk η) = 1) ∧
    (ringKrullDim (X.presheaf.stalk η) = 1 ↔
      topologicalKrullDim (W : Set X) + 1 = topologicalKrullDim X) := by
  letI : X.Over (Spec (.of k)) := ⟨f⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType f)
  have key : ∀ x : X, ((height x : ℕ∞) : WithBot ℕ∞) + ringKrullDim (X.presheaf.stalk x) =
      topologicalKrullDim X := fun x ↦ by
    have h := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight f x
    rwa [MMP.topologicalKrullDim_closure_singleton_eq_height, ← ringKrullDim_stalk_eq_coheight]
      at h
  have hWη : topologicalKrullDim (W : Set X) = height η := by
    rw [← hη.def, MMP.topologicalKrullDim_closure_singleton_eq_height]
  have hcodim : (codimension W : WithBot ℕ∞) = ringKrullDim (X.presheaf.stalk η) := by
    have hEq : (irreducibleSetEquivPoints (α := X)).symm η = W := IrreducibleCloseds.ext hη.def
    rw [codimension_eq_coheight, ← hEq, Order.coheight_orderIso, ringKrullDim_stalk_eq_coheight]
  have hfin : height η ≠ ⊤ := by
    have h1 := MMP.krullDim_lt_top_of_isIntegral k X
    have h2 : ((height η : ℕ∞) : WithBot ℕ∞) ≤ krullDim X := Order.height_le_krullDim η
    intro h
    rw [h] at h2
    exact (h2.trans_lt h1).ne rfl
  refine ⟨hWη ▸ key η, hcodim, fun x hx ↦ ?_, ?_, ?_⟩
  · simpa [Scheme.height_of_isClosed hx] using key x
  · rw [← hcodim]
    exact_mod_cast Iff.rfl
  · rw [hWη, ← key η, ringKrullDim_stalk_eq_coheight]
    have : ((1 : ℕ∞) : WithBot ℕ∞) = 1 := rfl
    rw [← this, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_inj, WithBot.coe_inj]
    constructor
    · intro h
      rw [h]
    · intro h
      rw [add_comm, add_comm (height η)] at h
      exact ((WithTop.add_right_inj hfin).mp h).symm

end MMP
