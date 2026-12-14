module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import MMP.Attr

/-!
# Closed points of schemes locally of finite type over a field

Let `k` be a field and `X` a scheme locally of finite type over `k`, with structure morphism
`f : X ⟶ Spec k`. The closed points of `X` are described as follows:

* when `k` is algebraically closed, a point `x ∈ X` is closed if and only if its residue field
  is `k`, that is, the residue field map `κ(f x) ⟶ κ(x)` is bijective (the residue field
  `κ(f x)` of the unique point of `Spec k` is `k` itself);
* every nonempty closed subset of `X` contains a closed point of `X`;
* a `k`-morphism between schemes locally of finite type over `k` maps closed points to closed
  points.

## Main results

* `closedPoints_of_locallyOfFiniteType_field`: the characterisation of closed points over an
  algebraically closed field, the existence of closed points in nonempty closed subsets, and the
  preservation of closed points by `k`-morphisms.

## Implementation notes

Only the first clause assumes `k` algebraically closed; the other two hold over any field. The
condition `κ(x) = k` is expressed as bijectivity of
`Scheme.Hom.residueFieldMap f x : κ(f x) ⟶ κ(x)`, the canonical map from the residue field of the
image point of `Spec k`, which is canonically `k`.

## References

* [The Stacks Project](https://stacks.math.columbia.edu), Properties of Schemes, section *Jacobson
  schemes*; Morphisms of Schemes, section *Morphisms of finite type into Jacobson schemes*
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP

/-- **Closed points of schemes locally of finite type over a field.** Over an algebraically
closed field `k`, a point of a `k`-scheme `X` locally of finite type is closed iff its residue
field is `k`; every nonempty closed subset of such a scheme contains a closed point; and a
`k`-morphism of schemes locally of finite type over `k` maps closed points to closed points. -/
@[mmp "lem_tsr_lib_closed_points"]
public theorem closedPoints_of_locallyOfFiniteType_field (k : Type u) [Field k] :
    (∀ [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X),
      IsClosed ({x} : Set X) ↔ Function.Bijective (f.residueFieldMap x)) ∧
    (∀ {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (Z : Set X),
      IsClosed Z → Z.Nonempty → ∃ x ∈ Z, IsClosed ({x} : Set X)) ∧
    (∀ {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
      [LocallyOfFiniteType f] [LocallyOfFiniteType g] (h : X ⟶ Y), h ≫ g = f →
      ∀ x : X, IsClosed ({x} : Set X) → IsClosed ({h x} : Set Y)) := by
  refine ⟨fun {_} X f _ x => ?_, fun {X} f _ Z hZ hne => ?_, fun {X Y} f g _ _ h hh x hx => ?_⟩
  · have := LocallyOfFiniteType.jacobsonSpace f
    have hcomp := (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f x).symm
    have he : IsIso ((Spec (.of k)).fromSpecResidueField (f x)) :=
      Flat.isIso_of_surjective_of_mono _
    constructor
    · intro hx
      have h1 := SpecMap_residueFieldIsoBase_inv f x hx
      have : IsIso (Spec.map (f.residueFieldMap x)) := by
        have : Spec.map (f.residueFieldMap x) =
            Spec.map (residueFieldIsoBase f x hx).inv ≫
              inv ((Spec (.of k)).fromSpecResidueField (f x)) := by
          rw [h1, hcomp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        rw [this]
        infer_instance
      have : IsIso (Scheme.Spec.map (f.residueFieldMap x).op) := this
      have := isIso_of_fully_faithful Scheme.Spec (f.residueFieldMap x).op
      have : IsIso (f.residueFieldMap x) := (isIso_op_iff _).mp this
      exact (ConcreteCategory.isIso_iff_bijective _).mp this
    · intro hb
      have : IsIso (f.residueFieldMap x) := (ConcreteCategory.isIso_iff_bijective _).mpr hb
      have : LocallyOfFiniteType (X.fromSpecResidueField x ≫ f) := by
        rw [hcomp]
        infer_instance
      exact isClosed_singleton_iff_locallyOfFiniteType.mpr
        (locallyOfFiniteType_of_comp (X.fromSpecResidueField x) f)
  · have := LocallyOfFiniteType.jacobsonSpace f
    by_contra hcon
    push Not at hcon
    have hempty : Z ∩ closedPoints X = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hy hy' => hcon y hy hy'
    have := closure_inter_closedPoints hZ
    rw [hempty, closure_empty] at this
    exact hne.ne_empty this.symm
  · have := LocallyOfFiniteType.jacobsonSpace g
    subst hh
    have := locallyOfFiniteType_of_comp h g
    exact h.closedPoints_subset_preimage_closedPoints hx

end MMP

end
