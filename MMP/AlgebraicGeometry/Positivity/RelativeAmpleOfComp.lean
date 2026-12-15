module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree

/-!
# Relative ampleness and composition of morphisms

Let `X` be a normal, locally Noetherian scheme with quasi-compact underlying space, let
`π₁ : X ⟶ U₁` and `g : U₁ ⟶ U` be morphisms of schemes, and let `L` be a Cartier divisor on `X`.
If `L` is `(π₁ ≫ g)`-ample, then `L` is `π₁`-ample.

## Main results

* `IsRelativelyAmpleCartier.of_comp`: a Cartier divisor on `X` that is ample relative to a
  composite `π₁ ≫ g` is ample relative to `π₁`.

## Implementation notes

[Stacks, Tag 0C4L] is stated for varieties, with `g` separated and `π₁ ≫ g` proper; these
hypotheses serve only to make `π₁` quasi-compact. Since `X` is locally Noetherian with
quasi-compact underlying space (hence Noetherian), every open subscheme of `X` is quasi-compact,
so `π₁` is quasi-compact with no hypothesis on `g`, and `IsRelativelyAmpleCartier.of_comp` is
stated without them.

## References

* [Stacks: Tag 0C4L](https://stacks.math.columbia.edu/tag/0C4L)
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- Let `X` be a normal, locally Noetherian scheme with quasi-compact underlying space, and let
`π₁ : X ⟶ U₁` and `g : U₁ ⟶ U` be morphisms of schemes. If a Cartier divisor `L` on `X` is
`(π₁ ≫ g)`-ample, then `L` is `π₁`-ample. -/
@[mmp "lem_bsl_stacks_relative_ample_factor"]
public theorem IsRelativelyAmpleCartier.of_comp {X U₁ U : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] (π₁ : X ⟶ U₁) (g : U₁ ⟶ U) {L : Divisor X}
    (hL : IsRelativelyAmpleCartier (π₁ ≫ g) L) : IsRelativelyAmpleCartier π₁ L := by
  obtain ⟨hc, hamp⟩ := hL
  refine ⟨hc, ?_⟩
  haveI := hc.isInvertibleModule_divisorialSheaf
  haveI : IsNoetherian X := ⟨⟩
  haveI : QuasiCompact π₁ := quasiCompact_of_noetherianSpace_source π₁
  have h1 : Stacks.RelativeAmple.IsRelativelyAmple π₁ L.divisorialSheaf :=
    ⟨inferInstance, fun V hV =>
      (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_of_forall_exists_isAmple π₁ _
        inferInstance (fun x => by
          obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset
            (x := g x) (U := ⊤) (Set.mem_univ _)
          obtain ⟨V', hV', hxV', hsub⟩ := exists_isAffineOpen_mem_and_subset
            (x := x) (U := g ⁻¹ᵁ W) hxW
          refine ⟨V', hV', hxV', ?_⟩
          have hle : π₁ ⁻¹ᵁ V' ≤ (π₁ ≫ g) ⁻¹ᵁ W := fun y hy => hsub hy
          haveI : CompactSpace (π₁ ⁻¹ᵁ V') :=
            isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
          exact Stacks.RelativeAmpleComposition.isAmple_restrict_of_le hle _
            (hamp W hW) inferInstance)).2 V hV⟩
  exact h1.2

end MMP.Flips
