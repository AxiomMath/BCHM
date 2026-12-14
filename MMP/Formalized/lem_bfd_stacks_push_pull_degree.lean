module
public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.Base
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.FiniteLocallyFreeFibreDegree

/-!
# The push-pull formula for a finite locally free morphism over a field

Let `k` be a field and `p : X' ⟶ X` a morphism of schemes locally of finite type over `k` which
is finite locally free of constant rank `d`. Then `p` is flat of relative dimension `0` and
proper, so it has a flat pull-back `p^* : Z_m(X) → Z_m(X')` and a proper push-forward
`p_* : Z_m(X') → Z_m(X)` on cycles of every dimension `m`, and

  `p_* p^* α = d • α`   for every `α ∈ Z_m(X)`.

## Main results

* `properPushforward_flatPullback_fieldChowSituation`: `p_* p^* α = d • α` for cycles over the
  Chow situation `Stacks.Chow.fieldChowSituation k` of the field `k`.

## Implementation notes

Cycles are `Stacks.Chow.CycleGroup (Stacks.Chow.fieldChowSituation k) sX m`, the cycles on `X`
of delta-dimension `m`, which over a field is the ordinary dimension. The flat pull-back along a
morphism of relative dimension `0` lands in delta-dimension `m + 0`, so the left-hand side is
transported along `m + 0 = m`.

The statement specializes
`Stacks.Chow.properPushforward_flatPullback_of_isFiniteLocallyFreeOfRank`, which holds over any
Chow situation, to the Chow situation of a field.

## References

* [Stacks Project, Tag 02RH](https://stacks.math.columbia.edu/tag/02RH)
-/

universe u

open CategoryTheory AlgebraicGeometry Stacks.Chow

namespace MMP.Chow

/-- Let `p : X' ⟶ X` be a morphism of schemes locally of finite type over a field `k` which is
finite locally free of rank `d`. Then for every cycle `α` of dimension `m` on `X`,
`p_* p^* α = d • α`. -/
@[mmp "lem_bfd_stacks_push_pull_degree"]
public theorem properPushforward_flatPullback_fieldChowSituation {k : Type u} [Field k]
    {X' X : Scheme.{u}} (sX' : X' ⟶ Spec (.of k)) [LocallyOfFiniteType sX']
    (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX] (p : X' ⟶ X) (d : ℕ)
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank p d] (hbase : p ≫ sX = sX') (m : ℤ)
    (α : CycleGroup (fieldChowSituation k) sX m) :
    letI : LocallyOfFiniteType p :=
      Stacks.Morphisms.locallyOfFiniteType_of_isFiniteLocallyFreeOfRank p d
    letI : Flat p := Stacks.Morphisms.flat_of_isFiniteLocallyFreeOfRank p d
    letI : IsProper p := Stacks.Morphisms.isProper_of_isFiniteLocallyFreeOfRank p d
    (add_zero m ▸ properPushforward (fieldChowSituation k) sX' sX p hbase (m + ((0 : ℕ) : ℤ))
          (flatPullback (fieldChowSituation k) sX' sX p hbase 0
            (Stacks.Morphisms.relativeDimension_zero_of_isFiniteLocallyFreeOfRank p d) m α) :
        CycleGroup (fieldChowSituation k) sX m) = (d : ℤ) • α :=
  properPushforward_flatPullback_of_isFiniteLocallyFreeOfRank (fieldChowSituation k) sX' sX p d
    hbase m (add_zero m) α

end MMP.Chow
