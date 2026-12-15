module
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompEqOfPartialIso

/-!
# A common resolution of a map over `U` commutes with the maps to `U`

Let `π : X ⟶ U` and `πY : Y ⟶ U` be morphisms, `φ : X ⤏ Y` a rational map over `U` and
`(W, p, q)` a common resolution of `φ`. Then the two morphisms `W ⟶ U` agree: `p ≫ π = q ≫ πY`.
Indeed they agree as rational maps, hence on a dense open subset of the reduced scheme `W`, and `U`
is separated.

## Main results

* `Mori.IsCommonResolution.comp_eq_comp_of_isOver`: `p ≫ π = q ≫ πY`.

## Implementation notes

That `U` is a variety is used only through its separatedness, which is the hypothesis
`[U.IsSeparated]`; the statement fails without it (the affine line mapping to the line with a
doubled origin through either of its two charts). That `φ` is a map over `U` is
`Flips.RationalMap.IsOver`, which says `πY ∘ φ = π` as rational maps. The birationality of `φ`
and the normality of `X` and `Y` are not needed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- If `(W, p, q)` is a common resolution of a rational map `φ : X ⤏ Y` over a separated
scheme `U` (via `π : X ⟶ U` and `πY : Y ⟶ U`), then `p ≫ π = q ≫ πY`. -/
@[mmp "lem_bcv_model_common_resolution_base"]
public theorem IsCommonResolution.comp_eq_comp_of_isOver {k : Type u} [Field k]
    {X Y W U : Scheme.{u}} [U.IsSeparated] {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {p : W ⟶ X} {q : W ⟶ Y}
    (hW : IsCommonResolution sX sY φ p q) (hφ : Flips.RationalMap.IsOver π πY φ) :
    p ≫ π = q ≫ πY := by
  have := hW.isNormalVariety.1
  have : IsReduced W := inferInstance
  obtain ⟨h, ⟨e, he, he'⟩, hq⟩ := hW.exists_isInverse_compHom
  have h1 : e.toPartialMap.equiv p.toPartialMap := Scheme.PartialMap.toRationalMap_eq_iff.mp he
  have h2 : ((e.symm.toPartialMap.compHom q).compHom πY).equiv π.toPartialMap := by
    refine Scheme.PartialMap.toRationalMap_eq_iff.mp ?_
    rw [Scheme.RationalMap.compHom_toRationalMap, Scheme.RationalMap.compHom_toRationalMap]
    show (e.symm.toRationalMap.compHom q).compHom πY = π.toRationalMap
    rw [he', hq]
    exact hφ
  obtain ⟨V, hV, hVA, hVA', hV1⟩ := h1
  obtain ⟨V', hV', hV'B, hV'B', hV'1⟩ := h2
  simp [Scheme.PartialMap.restrict] at hV1 hV'1
  refine comp_eq_of_partialIso p π (q ≫ πY) (A := e.source) (B := e.target)
    e.iso hV hVA hV' hV'B ?_ ?_
  · have k1 : W.homOfLE (show V ≤ ⊤ from hVA') ≫ (⊤ : W.Opens).ι = V.ι := Scheme.homOfLE_ι W _
    exact hV1.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) k1))
  · have k1 : X.homOfLE (show V' ≤ ⊤ from hV'B') ≫ (⊤ : X.Opens).ι = V'.ι := Scheme.homOfLE_ι X _
    calc X.homOfLE hV'B ≫ e.iso.inv ≫ e.source.ι ≫ q ≫ πY
        = X.homOfLE hV'B ≫ ((e.iso.inv ≫ e.symm.target.ι) ≫ q) ≫ πY := by
          simp only [Category.assoc]
          rfl
      _ = V'.ι ≫ π :=
          hV'1.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ π) k1))

end MMP.Mori
