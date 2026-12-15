module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.SemistableReduction.BaseChangeMainComponent

/-!
# The main component of a base change dominates the new base

Let `f : X ⟶ B` and `a : B₁ ⟶ B` be morphisms of schemes with `B₁` irreducible, `η₁` the
generic point of `B₁`, and `M` the main component of `X ×_B B₁`, the closure of the fibre
`pr₂⁻¹(η₁)` of the second projection. If this fibre is irreducible, then the restriction
`pr₂|_M : M ⟶ B₁` is dominant: its image contains `η₁`, whose closure is `B₁`.

## Main results

* `isDominant_baseChangeMainComponent_subschemeι_comp_snd`: if the generic fibre of
  `pullback.snd f a` is nonempty, then `(baseChangeMainComponent f a).subschemeι ≫
  pullback.snd f a` is dominant.

## Implementation notes

Abramovich and Karu assume the generic fibre `pr₂⁻¹(η₁)` irreducible. The argument uses only
that it is nonempty, which an irreducible set is, so the statement assumes nonemptiness of the set
`(pullback.snd f a).base ⁻¹' {genericPoint B₁}`. Some such hypothesis is needed: if the generic
fibre is empty then so is the main component, and the empty scheme does not dominate the
nonempty `B₁`. The hypotheses that the schemes are varieties and that `f` and `a` are dominant
are not used.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

/-- **The main component dominates the base.** For morphisms of schemes `f : X ⟶ B` and
`a : B₁ ⟶ B` with `B₁` irreducible, if the fibre of `pullback.snd f a` over the generic point
of `B₁` is nonempty (for instance irreducible), then the restriction of the second projection
to the main component `(baseChangeMainComponent f a).subscheme` is dominant. -/
@[mmp "lem_tzn2_main_component_dominant"]
public theorem isDominant_baseChangeMainComponent_subschemeι_comp_snd {X B B₁ : Scheme.{u}}
    (f : X ⟶ B) (a : B₁ ⟶ B) [IrreducibleSpace B₁]
    (h : ((pullback.snd f a).base ⁻¹' {genericPoint B₁}).Nonempty) :
    IsDominant ((baseChangeMainComponent f a).subschemeι ≫ pullback.snd f a) := by
  have hB' : IsGenericPoint (genericPoint B₁) (Set.univ : Set B₁) :=
    genericPoint_spec B₁
  obtain ⟨p, hp⟩ := h
  have hpm : p ∈ ((baseChangeMainComponent f a).support : Set ↑(pullback f a)) := by
    unfold baseChangeMainComponent genericFiberMainComponent
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact subset_closure hp
  rw [← Scheme.IdealSheafData.range_subschemeι] at hpm
  obtain ⟨q, hq⟩ := hpm
  refine ⟨?_⟩
  rw [denseRange_iff_closure_range]
  refine Set.eq_univ_of_univ_subset ?_
  have : genericPoint B₁ ∈ Set.range ((baseChangeMainComponent f a).subschemeι ≫
      pullback.snd f a) := ⟨q, by simpa [hq] using hp⟩
  rw [← hB'.def]
  exact closure_mono (Set.singleton_subset_iff.mpr this)

end MMP

end
