module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Pullbacks.MainComponent

/-!
# The main component of a base change dominates the new base

Let `g : Z ⟶ B` be a dominant morphism with `Z` irreducible and `β : B' ⟶ B` a dominant
morphism with `B'` irreducible. The main component `Z'` of `Z ×_B B'`, the closure of the fibre
of the second projection over the generic point `η'` of `B'`, maps dominantly to `B'`: the
fibre over `η'` is nonempty, since `β` sends `η'` to the generic point of `B`, which is the image
of the generic point of `Z`; so the image of `Z'` contains `η'` and is dense.

## Main results

* `isDominant_genericFiberMainComponent_snd`: the composite
  `(genericFiberMainComponent g β).subschemeι ≫ pullback.snd g β` is dominant.

## Implementation notes

Abramovich and Karu state this for varieties, with `g` dominant and `β` birational. Only the
irreducibility of `Z` and `B'` and the dominance of `g` and `β` are used: they force the generic
point of `B'` and the generic point of `Z` to have the same image in `B`, so that the fibre over
the generic point of `B'` is nonempty.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

/-- **The main component dominates the new base.** If `g : Z ⟶ B` and `β : B' ⟶ B` are
dominant with `Z` and `B'` irreducible, the projection from the main component of `Z ×_B B'`
to `B'` is dominant. -/
@[mmp "lem_tzn1_main_component_dominant"]
public theorem isDominant_genericFiberMainComponent_snd {Z B B' : Scheme.{u}} (g : Z ⟶ B)
    (β : B' ⟶ B) [IrreducibleSpace Z] [IrreducibleSpace B'] [IsDominant g] [IsDominant β] :
    IsDominant ((genericFiberMainComponent g β).subschemeι ≫ pullback.snd g β) := by
  have hB' : IsGenericPoint (genericPoint B') (Set.univ : Set B') :=
    genericPoint_spec B'
  have hZ' : IsGenericPoint (genericPoint Z) (Set.univ : Set Z) := genericPoint_spec Z
  have h1 : IsGenericPoint (g (genericPoint Z)) (Set.univ : Set B) := by
    have := hZ'.image g.continuous
    have e : closure (g '' (Set.univ : Set Z)) = Set.univ := by
      rw [Set.image_univ]; exact (denseRange_iff_closure_range.mp (IsDominant.denseRange (f := g)))
    rwa [e] at this
  have h2 : IsGenericPoint (β (genericPoint B')) (Set.univ : Set B) := by
    have := hB'.image β.continuous
    have e : closure (β '' (Set.univ : Set B')) = Set.univ := by
      rw [Set.image_univ]; exact (denseRange_iff_closure_range.mp (IsDominant.denseRange (f := β)))
    rwa [e] at this
  have heq : g (genericPoint Z) = β (genericPoint B') := h1.eq h2
  obtain ⟨p, -, hp⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := β) _ _ heq
  have hpm : p ∈ ((genericFiberMainComponent g β).support : Set ↑(pullback g β)) := by
    unfold genericFiberMainComponent
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact subset_closure hp
  rw [← Scheme.IdealSheafData.range_subschemeι] at hpm
  obtain ⟨q, hq⟩ := hpm
  refine ⟨?_⟩
  rw [denseRange_iff_closure_range]
  refine Set.eq_univ_of_univ_subset ?_
  have : genericPoint B' ∈ Set.range ((genericFiberMainComponent g β).subschemeι ≫
      pullback.snd g β) := ⟨q, by simp [hq, hp]⟩
  rw [← hB'.def]
  exact closure_mono (Set.singleton_subset_iff.mpr this)

end MMP

end
