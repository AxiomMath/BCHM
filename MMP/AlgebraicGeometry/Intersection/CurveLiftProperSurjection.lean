module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.OneCycles
public import MMP.AlgebraicGeometry.Intersection.OneCyclePushforward
public import MMP.AlgebraicGeometry.MMP.Flip.RelativeNumericalFlopsLemmas

/-!
# Lifting a proper curve along a proper surjection

Let `k` be a field. A proper curve on a `k`-scheme is an integral closed subscheme of dimension one
which is proper over `k`. For a proper surjective morphism `q : W ⟶ Y` of `k`-schemes with `Y`
locally of finite type over `k`, every proper curve `C` on `Y` is the image under `q` of a proper
curve on `W`: for the generic point `η` of `C` and any point `v` of the fibre `q⁻¹(η)` closed in
`q⁻¹(η)`, the closure of `v` in `W` is a proper curve whose image under `q` is `C`.

## Main results

* `ProperCurve.exists_lift_of_surjective`: for a proper surjective morphism `q : W ⟶ Y` of
  `k`-schemes with `Y` locally of finite type over `k`, every proper curve on `Y` is the image
  under `q` of a proper curve on `W`.

## Implementation notes

A proper curve `C : ProperCurve sY` on `Y`, for the structure morphism `sY : Y ⟶ Spec (.of k)`,
is recorded by its generic point `C.point`. The morphism `q` is closed and continuous, so for
proper curves `C'` on `W` and `C` on `Y`, `q` maps the closure of `C'.point` onto the closure of
`C.point` exactly when `q C'.point = C.point`.

The scheme `Y` is assumed locally of finite type over `k`, and `W` is locally of finite type over
`k` because `q` is proper. Neither `W` nor `Y` is assumed integral or separated.
-/

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace

universe u

namespace MMP.Mori

namespace Internal.CurveLift

/-- The dimension of the reduced closure `curveSubschemeAt x` of a point `x` equals the dimension
of the closure of `{x}` as a subspace. -/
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

/-- For a morphism `u : V ⟶ W` and a point `v` of `V`, the image under `u` of the closure of `v`
has the same closure as the point `u v`. -/
private theorem closure_range_curveSubschemeAtι_comp {V W : Scheme} (u : V ⟶ W) (v : V) :
    closure (Set.range (curveSubschemeAtι v ≫ u)) = closure {u v} := by
  have : Set.range (curveSubschemeAtι v ≫ u) = u '' Set.range (curveSubschemeAtι v) := by
    rw [← Set.range_comp]; rfl
  rw [this, range_curveSubschemeAtι, closure_image_closure u.continuous, Set.image_singleton]

/-- A nonempty space with at most one point has dimension zero. -/
private theorem topologicalKrullDim_eq_zero_of_subsingleton (T : Type*) [TopologicalSpace T]
    [Nonempty T] [Subsingleton T] : topologicalKrullDim T = 0 := by
  refine le_antisymm (topologicalKrullDim_zero_of_discreteTopology T) ?_
  obtain ⟨x⟩ := ‹Nonempty T›
  have : Nonempty (IrreducibleCloseds T) :=
    ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact Order.krullDim_nonneg

/-- Over every point `η` of its image, a quasi-compact morphism has a point `v` closed in the
fibre over `η`. -/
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

/-- For a morphism `u` of schemes locally of finite type over `k` and a point `v` closed in its
fibre, the closures of `v` and of `u v` have the same dimension. -/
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

/-- For `u : V ⟶ W` proper over `S` and `v ∈ V` such that the closure of `u v` is proper over `S`,
the closure of `v` is proper over `S`. -/
private theorem isProper_curveSubschemeAtι_comp {S V W : Scheme.{u}} (u : V ⟶ W) (sV : V ⟶ S)
    (sW : W ⟶ S) (hu : u ≫ sW = sV) [IsProper u] (v : V)
    [IsProper (curveSubschemeAtι (u v) ≫ sW)] : IsProper (curveSubschemeAtι v ≫ sV) := by
  set φ := curveSubschemeAtι v ≫ u
  have hker : φ.ker = Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {u v}) := by
    rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range]
    exact congrArg _ (Closeds.ext (by
      rw [Closeds.coe_closure, Closeds.coe_closure, closure_range_curveSubschemeAtι_comp]))
  have : IsProper (φ.toImage ≫ φ.imageι) := by rw [Scheme.Hom.toImage_imageι]; infer_instance
  have : IsProper φ.toImage := IsProper.of_comp _ φ.imageι
  have : IsProper (φ.imageι ≫ sW) := by
    change IsProper (φ.ker.subschemeι ≫ sW)
    rwa [hker]
  rw [← hu, ← Category.assoc]
  change IsProper (φ ≫ sW)
  rw [← φ.toImage_imageι, Category.assoc]
  infer_instance

end Internal.CurveLift

open Internal.CurveLift in
/-- **Lifting a proper curve along a proper surjection.** Let `q : W ⟶ Y` be a proper surjective
morphism of `k`-schemes, with `Y` locally of finite type over `k`. Every proper curve `C ⊆ Y` is
the image `q(C')` of a proper curve `C' ⊆ W`: `q` maps the generic point of `C'` to the generic
point of `C`. -/
@[mmp "lem_bcv_model_curve_lift"]
public theorem ProperCurve.exists_lift_of_surjective {k : Type u} [Field k] {W Y : Scheme.{u}}
    {sW : W ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [LocallyOfFiniteType sY] (q : W ⟶ Y)
    (hq : q ≫ sY = sW) [IsProper q] [Surjective q] (C : ProperCurve sY) :
    ∃ C' : ProperCurve sW, q C'.point = C.point := by
  subst hq
  have : LocallyOfFiniteType (q ≫ sY) := inferInstance
  obtain ⟨η, hη⟩ := C
  obtain ⟨v, rfl, hv⟩ := exists_eq_of_specializes_of_mem_fiber q (q.surjective η)
  have := hη.isProper
  exact ⟨⟨v, (topologicalKrullDim_curveSubschemeAt_eq k q (q ≫ sY) sY rfl hv).trans hη.dim_eq,
    isProper_curveSubschemeAtι_comp q (q ≫ sY) sY rfl v⟩, rfl⟩

end MMP.Mori
