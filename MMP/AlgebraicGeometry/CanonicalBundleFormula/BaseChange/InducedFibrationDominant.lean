module
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibration

/-!
# Dominance of the projection from the closure of the generic fibre

Let `f : X ⟶ Y` and `α : Y' ⟶ Y` be dominant morphisms of schemes with `X` and `Y'`
irreducible, and let `Z` be the closure, with its reduced structure, of the image of
`X ×_Y Spec k(Y') → X ×_Y Y'`, where `Spec k(Y') → Y'` is the canonical morphism from the
spectrum of the stalk at the generic point of `Y'`. Then the projection `Z → X` is dominant.

## Main results

* `isDominant_subschemeι_comp_pullback_fst`: the projection `Z → X` is dominant.

## Implementation notes

The scheme `Z` need not be integral. In [Ambro2004] `f` is a proper surjective morphism of normal
varieties and `α` is generically finite; `isDominant_subschemeι_comp_pullback_fst` assumes only
that `f` and `α` are dominant and that `X` and `Y'` are irreducible.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace MMP.Flips

/-- Let `f : X ⟶ Y` and `α : Y' ⟶ Y` be dominant, with `X` and `Y'` irreducible, and let `Z` be
the closure, with its reduced structure, of the image of `X ×_Y Spec k(Y') → X ×_Y Y'`. Then the
projection `Z → X` is dominant. -/
@[mmp "lem_cbf_induced_fibration_dominates"]
public theorem isDominant_subschemeι_comp_pullback_fst {X Y Y' : Scheme.{u}} [IrreducibleSpace X]
    [IrreducibleSpace Y'] (f : X ⟶ Y) (α : Y' ⟶ Y) [IsDominant f] [IsDominant α] :
    IsDominant ((Scheme.IdealSheafData.vanishingIdeal
      ⟨closure (Set.range (pullback.map f (Y'.fromSpecStalk (genericPoint Y') ≫ α) f α (𝟙 X)
        (Y'.fromSpecStalk (genericPoint Y')) (𝟙 Y) (by simp) (by simp))),
        isClosed_closure⟩).subschemeι ≫ pullback.fst f α) := by
  set g := pullback.map f (Y'.fromSpecStalk (genericPoint Y') ≫ α) f α (𝟙 X)
    (Y'.fromSpecStalk (genericPoint Y')) (𝟙 Y) (by simp) (by simp) with hg
  have key : ∀ {A : Type u} {B : Type u} [TopologicalSpace A] [TopologicalSpace B]
      [IrreducibleSpace A] [QuasiSober A] [T0Space B] (h : A → B) (hc : Continuous h)
      (hd : DenseRange h), IsGenericPoint (h (genericPoint A)) (Set.univ : Set B) := by
    intro A B _ _ _ _ _ h hc hd
    have := (genericPoint_spec A).image hc
    rw [Set.image_univ, hd.closure_range] at this
    exact this
  have h1 : f (genericPoint X) = α (genericPoint Y') :=
    (key f f.continuous IsDominant.denseRange).eq (key α α.continuous IsDominant.denseRange)
  obtain ⟨y0, hy0⟩ : ∃ y, Y'.fromSpecStalk (genericPoint Y') y = genericPoint Y' :=
    ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f)
    (g := Y'.fromSpecStalk (genericPoint Y') ≫ α) (genericPoint X) y0
    (by rw [Scheme.Hom.comp_apply, hy0]; exact h1)
  have hmem : g z ∈ Set.range (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure (Set.range g), isClosed_closure⟩).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact subset_closure ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := hmem
  have hx : ((Scheme.IdealSheafData.vanishingIdeal
      ⟨closure (Set.range g), isClosed_closure⟩).subschemeι ≫ pullback.fst f α) w
      = genericPoint X := by
    rw [Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply, hg, pullback.lift_fst,
      Category.comp_id]
    exact hz1
  refine ⟨?_⟩
  rw [DenseRange, dense_iff_closure_eq]
  have hsub : ({genericPoint X} : Set X) ⊆ Set.range _ :=
    Set.singleton_subset_iff.2 ⟨w, hx⟩
  have := closure_mono hsub
  rw [(genericPoint_spec X).def] at this
  exact Set.eq_univ_of_univ_subset this

end MMP.Flips

end
