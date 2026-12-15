module
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Intersection.OneCyclePushforward
public import MMP.AlgebraicGeometry.MMP.Flip.RelativeNumericalFlopsLemmas

/-!
# Curves lift along proper surjections from quasi-projective varieties

Let `h : Y ⟶ X` be a proper surjective morphism of varieties over a field `k`, with `Y`
quasi-projective, and let `C' ⊆ X` be an irreducible curve. Then there is an irreducible curve
`C ⊆ Y` with `h(C) = C'`.

Take for the generic point of `C` a point `c` of the fibre of `h` over the generic point `c'` of
`C'` that is closed in that fibre; it exists because the fibre is nonempty and quasi-compact. The
residue field extension `κ(c) / κ(c')` is then finite, so `{c}⁻` has the same dimension as `{c'}⁻`,
and `h({c}⁻) = {c'}⁻` since `h` is closed.

## Main results

* `exists_curve_image_eq_of_isProper_of_surjective`: the lifting of irreducible curves.

## Implementation notes

An irreducible curve is recorded by its generic point `c`: the curve is the closure `{c}⁻`, and
that it is a curve is the statement that the reduced closed subscheme `curveSubschemeAt c` has
dimension one, as for `IsProperCurve`. The curves need not be proper over `k`. The image `h(C)` is
the set-theoretic image `h '' {c}⁻`, which is closed because `h` is proper. That `h` is a morphism
of `k`-varieties is `h ≫ sX = sY`. [BCHM] works over `ℂ`; the argument works over any field.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §2.4
-/

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

universe u

namespace MMP.Mori

namespace Internal.BqpLiftCurve

private theorem topologicalKrullDim_curveSubschemeAt {X : Scheme} (x : X) :
    topologicalKrullDim (curveSubschemeAt x) = topologicalKrullDim (closure ({x} : Set X)) := by
  have hmem (t) : curveSubschemeAtι x t ∈ closure ({x} : Set X) :=
    range_curveSubschemeAtι x ▸ ⟨t, rfl⟩
  refine IsHomeomorph.topologicalKrullDim_eq (Set.codRestrict _ _ hmem) <|
    isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨(curveSubschemeAtι x).isClosedEmbedding.isEmbedding.codRestrict _ hmem, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨t, rfl⟩ := (range_curveSubschemeAtι x).symm ▸ hy
  exact ⟨t, rfl⟩

private theorem closure_range_curveSubschemeAtι_comp {V W : Scheme} (u : V ⟶ W) (v : V) :
    closure (Set.range (curveSubschemeAtι v ≫ u)) = closure {u v} := by
  have : Set.range (curveSubschemeAtι v ≫ u) = u '' Set.range (curveSubschemeAtι v) := by
    rw [← Set.range_comp]; rfl
  rw [this, range_curveSubschemeAtι, closure_image_closure u.continuous, Set.image_singleton]

private theorem topologicalKrullDim_eq_zero_of_subsingleton (T : Type*) [TopologicalSpace T]
    [Nonempty T] [Subsingleton T] : topologicalKrullDim T = 0 := by
  refine le_antisymm (topologicalKrullDim_zero_of_discreteTopology T) ?_
  obtain ⟨x⟩ := ‹Nonempty T›
  have : Nonempty (IrreducibleCloseds T) :=
    ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact Order.krullDim_nonneg

private theorem exists_eq_of_specializes_of_mem_fiber {V W : Scheme} (u : V ⟶ W)
    [QuasiCompact u] {η : W} (hη : η ∈ Set.range u) :
    ∃ v, u v = η ∧ ∀ w, v ⤳ w → u w = u v → w = v := by
  have : CompactSpace (u ⁻¹' {η}) := (u.fiberHomeo η).compactSpace
  obtain ⟨x, hx⟩ := hη
  obtain ⟨p, -, hp⟩ := IsClosed.exists_closed_singleton (X := u ⁻¹' {η}) isClosed_univ
    ⟨⟨x, hx⟩, trivial⟩
  refine ⟨p.1, p.2, fun w hvw hw => congrArg Subtype.val
    (?_ : (⟨w, hw.trans p.2⟩ : u ⁻¹' {η}) = p)⟩
  have := specializes_iff_mem_closure.mp
    (IsInducing.subtypeVal.specializes_iff.mp hvw : p ⤳ ⟨w, hw.trans p.2⟩)
  rwa [hp.closure_eq] at this

private theorem topologicalKrullDim_curveSubschemeAt_eq (k : Type u) [Field k]
    {V W : Scheme.{u}} (u : V ⟶ W) (sV : V ⟶ Spec (.of k)) (sW : W ⟶ Spec (.of k))
    (hu : u ≫ sW = sV) [LocallyOfFiniteType sV] [LocallyOfFiniteType sW] {v : V}
    (hv : ∀ w, v ⤳ w → u w = u v → w = v) :
    topologicalKrullDim (curveSubschemeAt v) = topologicalKrullDim (curveSubschemeAt (u v)) := by
  set ι := curveSubschemeAtι v
  have : IsIntegral (curveSubschemeAt v) :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure v
  have hgen : ι (genericPoint _) = v :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure v
  rw [MMP.Flips.topologicalKrullDim_eq_fiber_add_closure_range (ι ≫ u) k (ι ≫ sV) sW
    (by rw [Category.assoc, hu]), closure_range_curveSubschemeAtι_comp,
    topologicalKrullDim_curveSubschemeAt]
  have hfib : (ι ≫ u) ⁻¹' {(ι ≫ u) (genericPoint _)} ⊆ {genericPoint _} := fun c hc =>
    ι.isClosedEmbedding.injective <| (hv _
      (by have := (genericPoint_specializes c).map ι.continuous; rwa [hgen] at this)
      ((hc : u (ι c) = u (ι (genericPoint _))).trans (congrArg u hgen))).trans hgen.symm
  have e := (ι ≫ u).fiberHomeo ((ι ≫ u) (genericPoint _))
  have := (Set.subsingleton_singleton.anti hfib).coe_sort
  have : Subsingleton ((ι ≫ u).fiber ((ι ≫ u) (genericPoint _))) := e.injective.subsingleton
  have : Nonempty ((ι ≫ u).fiber ((ι ≫ u) (genericPoint _))) := ⟨e.symm ⟨genericPoint _, rfl⟩⟩
  rw [topologicalKrullDim_eq_zero_of_subsingleton, zero_add]

end Internal.BqpLiftCurve

open Internal.BqpLiftCurve

/-- **Curves lift along proper surjections from quasi-projective varieties.** Let
`h : Y ⟶ X` be a proper surjective morphism of `k`-varieties with `Y` quasi-projective, and let
`{c'}⁻ ⊆ X` be an irreducible curve. Then there is an irreducible curve `{c}⁻ ⊆ Y` with
`h({c}⁻) = {c'}⁻`. -/
@[mmp "lem_bqp_lift_curve"]
public theorem exists_curve_image_eq_of_isProper_of_surjective {k : Type u} [Field k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hX : IsVariety k sX) (hY : IsQuasiProjectiveVariety k sY) (h : Y ⟶ X) (hh : h ≫ sX = sY)
    [IsProper h] [Surjective h] {c' : X} (hc' : topologicalKrullDim (curveSubschemeAt c') = 1) :
    ∃ c : Y, topologicalKrullDim (curveSubschemeAt c) = 1 ∧
      h '' closure ({c} : Set Y) = closure ({c'} : Set X) := by
  have : LocallyOfFiniteType sX := hX.toLocallyOfFiniteType
  have : LocallyOfFiniteType sY := by rw [← hh]; infer_instance
  obtain ⟨v, rfl, hv⟩ := exists_eq_of_specializes_of_mem_fiber h (h.surjective c')
  refine ⟨v, (topologicalKrullDim_curveSubschemeAt_eq k h sY sX hh hv).trans hc', ?_⟩
  rw [← Set.image_singleton, h.isClosedMap.closure_image_eq_of_continuous h.continuous]

end MMP.Mori
