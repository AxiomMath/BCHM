module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.Defs
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.RootFieldIsField
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.BaseFieldAlgClosed
public import MMP.AlgebraicGeometry.Geometrically.IntegralGenericFibreAlgClosure
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.FormOrders
public import MMP.AlgebraicGeometry.Morphisms.Etale.DivisorLiftAux
import all MMP.AlgebraicGeometry.Resolution.Surface.SncPointsCompletions

/-!
# The root cover has geometrically integral generic fibre

Let `f : X ⟶ Y` be a contraction of integral schemes (dominant, with `𝒪_Y ≅ f_* 𝒪_X`) from a normal
scheme `X`, and let `(b, φ)` be normalized for `f` (`Flips.IsNormalizedData`) with `b ≥ 1`. Let
`L = k(X)[t]/(t^b - φ)` be the root field and `π : X̃ ⟶ X` the normalization of `X` in `L`, the
root cover of `f` (`Flips.rootCoverAut`), with `f̃ = π ≫ f`. If `k(X)` contains all `b`-th roots of
unity and `k(Y)` has characteristic zero, then the generic fibre `X̃_η ⟶ Spec k(Y)` of `f̃` is
geometrically integral.

## Main results

* `Flips.IsNormalizedData.geometricallyIntegral_fiberToSpecResidueField_normalization`:
  the generic fibre of the root cover `X̃ ⟶ Y` is geometrically integral over `k(Y)`.

## Implementation notes

[Ambro2004] states this for a klt-trivial fibration of complex varieties with normalized data
`(b, φ, D)`. Here `X` and `Y` are integral, `X` is normal, `f` is dominant with `f.app U` an
isomorphism for every open `U ⊆ Y` (`f_* 𝒪_X = 𝒪_Y`), `(b, φ)` is normalized with `b ≥ 1`, the
group `μ_b` of `b`-th roots of unity lies in `k(X)` (the hypothesis that `t^b - 1` splits over
`k(X)`, which replaces `μ_b ⊆ ℂ ⊆ ℂ(X)`), and `k(Y)` has characteristic zero (through a structure
morphism `Y ⟶ Spec k` with `CharZero k`).

The root cover is spelled as in `Flips.rootCoverAut`: `X̃` is the relative normalization
`AlgebraicGeometry.Scheme.Hom.normalization` of `j : Spec L ⟶ Spec k(X) ⟶ X`, `π` is
`j.fromNormalization` and `f̃` is `j.fromNormalization ≫ f`. The generic fibre over `k(Y)` is
`f̃.fiberToSpecResidueField (genericPoint Y)` and geometric integrality is Mathlib's
`AlgebraicGeometry.GeometricallyIntegral`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

section Normalization

/-- The normalization of an integral scheme in a field extension of its function field is
dominant over the scheme. -/
private theorem isDominant_fromNormalization_of_algebra {Z : Scheme.{u}} [IsIntegral Z]
    (L : Type u) [Field L] [Algebra Z.functionField L] (j : Spec (.of L) ⟶ Z)
    (hj : j = Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L)) ≫
      Z.fromSpecStalk (genericPoint Z))
    [QuasiCompact j] [QuasiSeparated j] : IsDominant j.fromNormalization := by
  subst hj
  set j := Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L)) ≫
      Z.fromSpecStalk (genericPoint Z)
  let pt : Spec (.of L) := IsLocalRing.closedPoint L
  have hmem : genericPoint Z ∈ Set.range j.fromNormalization := ⟨j.toNormalization pt, by
    rw [← Scheme.Hom.comp_apply, j.toNormalization_fromNormalization]
    exact MMP.Resolution.fromSpecStalk_genericPoint_apply Z _⟩
  exact ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset
    (genericPoint_closure Z ▸ closure_mono (Set.singleton_subset_iff.mpr hmem)))⟩

/-- The function field of the normalization of an integral scheme `Z` in a field extension `L` of
its function field maps to `L`, compatibly with the maps from `k(Z)`. -/
private theorem exists_ringHom_functionField_normalization {Z : Scheme.{u}} [IsIntegral Z]
    (L : Type u) [Field L] [Algebra Z.functionField L] (j : Spec (.of L) ⟶ Z)
    (hj : j = Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L)) ≫
      Z.fromSpecStalk (genericPoint Z))
    [QuasiCompact j] [QuasiSeparated j] [IsIntegral j.normalization]
    [IsDominant j.fromNormalization] :
    ∃ Φ : j.normalization.functionField →+* L, ∀ a : Z.functionField,
      Φ (functionFieldMap j.fromNormalization a) = algebraMap Z.functionField L a := by
  subst hj
  set φ := CommRingCat.ofHom (algebraMap Z.functionField L)
  set j := Spec.map φ ≫ Z.fromSpecStalk (genericPoint Z)
  let X := j.normalization
  have hsub : Subsingleton ↥(Spec (CommRingCat.of L)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum L))
  let pt : Spec (.of L) := IsLocalRing.closedPoint L
  have hgen : genericPoint X = j.toNormalization pt :=
    MMP.Resolution.genericPoint_normalization_eq_toNormalization j
  have hsp : j.toNormalization pt ⤳ genericPoint X := hgen ▸ specializes_refl _
  let Φ : X.functionField →+* L := (X.presheaf.stalkSpecializes hsp ≫
    j.toNormalization.stalkMap pt ≫ (stalkClosedPointIso (.of L)).hom).hom
  have hle : ∀ (V : X.Opens) (hV : genericPoint X ∈ V), ⊤ ≤ j.toNormalization ⁻¹ᵁ V := by
    intro V hV y _
    rw [Subsingleton.elim y pt]
    change j.toNormalization pt ∈ V
    rwa [← hgen]
  have hΦ : ∀ (V : X.Opens) (hV : genericPoint X ∈ V) (t : Γ(X, V)),
      Φ (X.presheaf.germ V _ hV t) =
        (j.toNormalization.appLE V ⊤ (hle V hV) ≫ (Scheme.ΓSpecIso (.of L)).hom).hom t := by
    intro V hV t
    change (stalkClosedPointIso (.of L)).hom.hom (j.toNormalization.stalkMap pt
      (X.presheaf.stalkSpecializes hsp (X.presheaf.germ V _ hV t))) = _
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply, Scheme.Hom.germ_stalkMap_apply,
      ← TopCat.Presheaf.germ_res_apply _ (homOfLE (hle V hV)) pt trivial,
      ← germ_stalkClosedPointIso_hom]
    rfl
  refine ⟨Φ, fun a => ?_⟩
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.germ_exist Z.presheaf
    (show Z.presheaf.stalk (genericPoint Z) from a)
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have hjtop := MMP.Resolution.top_le_preimage_fromSpecStalk_genericPoint Z φ hU
  have hηX : genericPoint X ∈ j.fromNormalization ⁻¹ᵁ U := by
    rw [hgen]
    exact MMP.Resolution.top_le_preimage_toNormalization j hjtop trivial
  have : Nonempty (j.fromNormalization ⁻¹ᵁ U) := ⟨⟨_, hηX⟩⟩
  have h1 := AlgebraicGeometry.functionFieldMap_germToFunctionField_app j.fromNormalization s
  change functionFieldMap j.fromNormalization (Z.presheaf.germ U _ hU s) = _ at h1
  rw [h1]
  change Φ (X.presheaf.germ _ _ hηX _) = _
  rw [hΦ, MMP.Resolution.appLE_toNormalization_fromNormalization_app_apply j hjtop,
    MMP.Resolution.appLE_fromSpecStalk_genericPoint_ΓSpecIso Z φ U hjtop]
  rfl

/-- If a field `F` over `K` maps to a `K`-algebra `L` in which every `K`-algebraic element comes
from `K`, compatibly with `K`, then `K` is algebraically closed in `F`. -/
private theorem algebraicClosure_eq_bot_of_ringHom {K F L : Type*} [Field K] [Field F]
    [Algebra K F] [CommRing L] [Nontrivial L] [Algebra K L] (Φ : F →+* L)
    (hΦ : ∀ c : K, Φ (algebraMap K F c) = algebraMap K L c)
    (h : ∀ u : L, IsAlgebraic K u → ∃ c : K, algebraMap K L c = u) :
    algebraicClosure K F = ⊥ := by
  refine eq_bot_iff.mpr fun z hz => ?_
  let Φ' : F →ₐ[K] L := { Φ with commutes' := hΦ }
  have hzΦ : IsAlgebraic K (Φ z) :=
    (isAlgebraic_algHom_iff Φ' Φ.injective).mpr (mem_algebraicClosure_iff.mp hz)
  obtain ⟨c, hc⟩ := h (Φ z) hzΦ
  exact IntermediateField.mem_bot.mpr ⟨c, Φ.injective (by rw [← hc]; exact hΦ c)⟩

end Normalization

/-- **The root cover has geometrically integral generic fibre.** Let `f : X ⟶ Y` be a dominant
morphism of integral schemes with `X` normal and `f.app U` an isomorphism for every open `U`, and
let `(b, φ)` be normalized for `f` with `b ≥ 1`. Suppose `t^b - 1` splits over `k(X)` and `Y`
lies over a field `k` of characteristic zero. Let `X̃` be the normalization of `X` in
`L = k(X)[t]/(t^b - φ)`. Then the generic fibre of `X̃ ⟶ X ⟶ Y` over `k(Y)` is geometrically
integral. -/
@[mmp "lem_msp_root_cover_geometrically_integral"]
public theorem IsNormalizedData.geometricallyIntegral_fiberToSpecResidueField_normalization
    {k : Type u} [Field k] [CharZero k] {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IsIntegral Y]
    (sY : Y ⟶ Spec (.of k)) {f : X ⟶ Y} [IsDominant f] (hf : ∀ U : Y.Opens, IsIso (f.app U))
    {b : ℕ} {φ : (RationalFunctions X)ˣ} (hφ : IsNormalizedData f b φ) (hb : 0 < b)
    (hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits) :
    GeometricallyIntegral
      (((Spec.map (CommRingCat.ofHom (algebraMap X.functionField
          (AdjoinRoot (Polynomial.X ^ b -
            C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))))) ≫
        X.fromSpecStalk (genericPoint X)).fromNormalization ≫ f).fiberToSpecResidueField
        (genericPoint Y)) := by
  classical
  have hfield : IsField (AdjoinRoot (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) :=
    hφ.isField_adjoinRoot hb hsplit
  haveI : Fact (Irreducible (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) :=
    ⟨AdjoinRoot.isField_iff_irreducible.mp hfield⟩
  haveI : CharZero Y.functionField :=
    charZero_of_injective_ringHom
      (f := ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫
        Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom) (RingHom.injective _)
  haveI : CharZero X.functionField :=
    charZero_of_injective_ringHom (f := functionFieldMap f) (RingHom.injective _)
  have hb' : (b : X.functionField) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hex := hφ.exists_algebraMap_eq_of_isAlgebraic_adjoinRoot hf hb' hsplit
  set j := Spec.map (CommRingCat.ofHom (algebraMap X.functionField
          (AdjoinRoot (Polynomial.X ^ b -
            C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))))) ≫
        X.fromSpecStalk (genericPoint X) with hjdef
  haveI : IsDominant j.fromNormalization :=
    isDominant_fromNormalization_of_algebra _ j rfl
  haveI : IsIntegral j.normalization := inferInstance
  obtain ⟨Φ, hΦ⟩ := exists_ringHom_functionField_normalization _ j rfl
  refine MMP.geometricallyIntegral_fiberToSpecResidueField_genericPoint_of_algebraicClosure_eq_bot
    sY (j.fromNormalization ≫ f) ?_
  letI := (functionFieldMap f).toAlgebra
  letI := (functionFieldMap (j.fromNormalization ≫ f)).toAlgebra
  have hcomm : ∀ c : Y.functionField,
      Φ (functionFieldMap (j.fromNormalization ≫ f) c) =
        algebraMap Y.functionField _ c := by
    intro c
    rw [Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply, hΦ]
    rfl
  exact algebraicClosure_eq_bot_of_ringHom Φ hcomm hex

end MMP.Flips
