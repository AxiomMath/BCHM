module

public import MMP.AlgebraicGeometry.MMP.Flip.RelativeNumericalFlopsLemmas

/-!
# The dimension of the generic fibre

Let `π : X ⟶ U` be a dominant morphism, locally of finite type, from an irreducible scheme `X`
to an irreducible scheme `U` which is locally of finite type over a field `k`, and let `η` be the
generic point of `U`. The generic fibre `X_η = X ×_U Spec κ(η)` satisfies
`dim X = dim X_η + dim U`, equivalently `dim X_η = dim X - dim U`.

The dimensions `dim X`, `dim U` and `dim X_η` are transcendence degrees: `X` is locally of finite
type over `k` through `π`, so `dim X = trdeg_k κ(X)` and `dim U = trdeg_k κ(U)`, while `X_η` is
irreducible, locally of finite type over `κ(η) = κ(U)` with function field `κ(X)`, so
`dim X_η = trdeg_{κ(U)} κ(X)`; transcendence degree is additive in the tower `k ⊆ κ(U) ⊆ κ(X)`.

## Main results

* `topologicalKrullDim_eq_fiber_genericPoint_add`: `dim X = dim X_η + dim U`.

## Implementation notes

In [BCHM], `dim X = dim X_η + dim U` is stated for a dominant projective morphism from a
normal complex variety to a complex variety. `topologicalKrullDim_eq_fiber_genericPoint_add`
assumes only that `X` and `U` are irreducible, that `U` is locally of finite type over a field `k`,
and that `π` is dominant and locally of finite type; it does not assume projectivity, normality,
separatedness, or that `k = ℂ`. The morphism `π` is not required to be a morphism over `k`; `X` is
regarded as a `k`-scheme through `π`. Dimensions are `topologicalKrullDim`, valued in `WithBot ℕ∞`,
so `dim X_η = dim X - dim U` is stated additively as `dim X = dim X_η + dim U`. Here `X_η` is
`π.fiber (genericPoint U)`, using `AlgebraicGeometry.Scheme.Hom.fiber`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- **The dimension of the generic fibre.** For a dominant morphism `π : X ⟶ U`, locally of
finite type, from an irreducible scheme to an irreducible scheme locally of finite type over a
field, the generic fibre `X_η` over the generic point `η` of `U` satisfies
`dim X = dim X_η + dim U`. -/
@[mmp "lem_bpr_generic_fibre_dimension"]
public theorem topologicalKrullDim_eq_fiber_genericPoint_add {k : Type u} [Field k]
    {X U : Scheme.{u}} (π : X ⟶ U) (sU : U ⟶ Spec (.of k)) [IrreducibleSpace X]
    [IrreducibleSpace U] [LocallyOfFiniteType π] [LocallyOfFiniteType sU] [IsDominant π] :
    topologicalKrullDim X =
      topologicalKrullDim (π.fiber (genericPoint U)) + topologicalKrullDim U := by
  have hd : closure (Set.range π.base) = Set.univ := π.denseRange.closure_range
  have h1 : π.base (genericPoint X) = genericPoint U := by
    have h := (genericPoint_spec X).image π.continuous
    rw [Set.image_univ, hd] at h
    exact h.eq (genericPoint_spec U)
  have h2 := MMP.Flips.topologicalKrullDim_eq_fiber_add_closure_range (h := π) k (π ≫ sU) sU rfl
  rw [h1, hd] at h2
  rw [h2]
  congr 1
  exact (Homeomorph.Set.univ U).isHomeomorph.topologicalKrullDim_eq

end MMP.Mori

end
