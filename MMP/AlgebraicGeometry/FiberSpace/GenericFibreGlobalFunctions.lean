module
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs

/-!
# Global functions on the base changes of the generic fibre of a contraction

Let `f : X ⟶ Y` be a contraction of varieties over a field `k`, that is a proper morphism with
`𝒪_Y ≅ f_* 𝒪_X`, let `η` be the generic point of `Y` and `X_η = X ×_Y Spec κ(η)` the generic
fibre of `f`. For every `κ(η)`-algebra `R`, the base change `X_η ×_{κ(η)} Spec R` has ring of
global functions `R`: the structure morphism `X_η ×_{κ(η)} Spec R ⟶ Spec R` is an isomorphism on
global sections.

The isomorphism follows from flat base change for global sections, applied twice. The morphism
`Spec κ(η) ⟶ Y` is flat (the local ring at `η` is the field `κ(η)`) and `f` is quasi-compact
and quasi-separated, so `Γ(X_η, 𝒪) = Γ(f⁻¹ V, 𝒪_X) ⊗_{Γ(V, 𝒪_Y)} κ(η) = κ(η)` for an affine
open `V ⊆ Y`. Every `κ(η)`-algebra is flat, and `X_η` is quasi-compact and quasi-separated over
`κ(η)`, so `Γ(X_η ×_{κ(η)} Spec R, 𝒪) = Γ(X_η, 𝒪) ⊗_{κ(η)} R = R`.

## Main results

* `IsContraction.isIso_appTop_pullback_snd_fiberToSpecResidueField_genericPoint`:
  the ring of global functions of `X_η ×_{κ(η)} Spec R` is `R`.

## Implementation notes

For normal complex varieties `X` and `Y`, with `κ(η) = ℂ(Y)`, the result specialises to a field
extension `L ⊇ ℂ(Y)` in place of `R`. Normality is not needed, the base field `k` is arbitrary,
and `R` is any commutative `κ(η)`-algebra. The generic fibre is
`AlgebraicGeometry.Scheme.Hom.fiber` at `genericPoint Y`, over `Spec κ(η)` by
`AlgebraicGeometry.Scheme.Hom.fiberToSpecResidueField`; the residue field `κ(η)` is the function
field of `Y`. That the ring of global functions is `R` is expressed by the second projection
`X_η ×_{κ(η)} Spec R ⟶ Spec R` inducing an isomorphism on global sections.

## References

* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP.Flips.IsContraction

/-- Let `f : X ⟶ Y` be a contraction of varieties over `k`, `η = genericPoint Y` and
`X_η = f.fiber η` the generic fibre, over `Spec κ(η)` by `f.fiberToSpecResidueField η`. For every
commutative `κ(η)`-algebra `R`, the second projection `X_η ×_{κ(η)} Spec R ⟶ Spec R` is an
isomorphism on global sections: the ring of global functions of `X_η ×_{κ(η)} Spec R` is `R`. -/
@[mmp "lem_cbf_stacks_generic_fibre_global_functions"]
public theorem isIso_appTop_pullback_snd_fiberToSpecResidueField_genericPoint {k : Type u} [Field k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} [IrreducibleSpace Y]
    {f : X ⟶ Y} (hf : IsContraction k sY sX f)
    (R : Type u) [CommRing R] [Algebra (Y.residueField (genericPoint Y)) R] :
    IsIso (pullback.snd (f.fiberToSpecResidueField (genericPoint Y))
      (Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField (genericPoint Y)) R)))).appTop := by
  haveI : IsIntegral Y := hf.isVariety_target.toIsIntegral
  haveI := hf.isProper
  haveI hg : Flat (Y.fromSpecResidueField (genericPoint Y)) := by
    have hbij : Function.Bijective (Y.residue (genericPoint Y)).hom := by
      refine ⟨?_, IsLocalRing.residue_surjective⟩
      rw [injective_iff_map_eq_zero]
      intro a ha
      have : a ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk (genericPoint Y)) :=
        (IsLocalRing.residue_eq_zero_iff a).mp ha
      rwa [(IsLocalRing.isField_iff_maximalIdeal_eq).mp (Field.toIsField _)] at this
    have : IsIso (Y.residue (genericPoint Y)) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
    have := flat_fromSpecStalk Y (genericPoint Y)
    dsimp only [Scheme.fromSpecResidueField]
    infer_instance
  obtain ⟨V, hV, hηV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Y) (U := ⊤) (x := genericPoint Y) trivial
  have H := (IsPullback.of_hasPullback f (Y.fromSpecResidueField (genericPoint Y))).flip
  have hgV : (⊤ : (Spec (Y.residueField (genericPoint Y))).Opens) ≤
      Y.fromSpecResidueField (genericPoint Y) ⁻¹ᵁ V := by
    intro z _
    simpa using hηV
  have hUY : (⊤ : (f.fiber (genericPoint Y)).Opens) =
      pullback.snd f (Y.fromSpecResidueField (genericPoint Y)) ⁻¹ᵁ ⊤ ⊓
        pullback.fst f (Y.fromSpecResidueField (genericPoint Y)) ⁻¹ᵁ (f ⁻¹ᵁ V) := by
    rw [Scheme.Hom.preimage_top, top_inf_eq, ← Scheme.Hom.comp_preimage, pullback.condition,
      Scheme.Hom.comp_preimage, top_le_iff.mp hgV, Scheme.Hom.preimage_top]
    rfl
  have s := isIso_pushoutSection_of_isQuasiSeparated_of_flat_left H le_rfl hgV hUY
    hV (isAffineOpen_top _) (f.isCompact_preimage hV.isCompact)
    (f.isQuasiSeparated_preimage hV.isQuasiSeparated)
  have hP := (isIso_pushoutSection_iff H _ _ _).mp s
  have hfV : IsIso (f.appLE V (f ⁻¹ᵁ V) le_rfl) := by
    rw [← Scheme.Hom.app_eq_appLE]; exact hf.isIso_app V
  have e1 := hP.flip.isIso_inr_of_isIso
  have key : ∀ {V W : Scheme.{u}} (m : V ⟶ W) (e : (⊤ : V.Opens) ≤ m ⁻¹ᵁ (⊤ : W.Opens)),
      m.appLE ⊤ ⊤ e = m.appTop := fun m _ => m.appLE_eq_app
  haveI e2 : IsIso (f.fiberToSpecResidueField (genericPoint Y)).appTop :=
    Eq.mp (congrArg IsIso (key _ _)) e1
  have hqc : ∀ {Z : Scheme.{u}} (g : Z ⟶ Y), QuasiCompact (pullback.snd f g) :=
    fun _ => inferInstance
  have hqs : ∀ {Z : Scheme.{u}} (g : Z ⟶ Y), QuasiSeparated (pullback.snd f g) :=
    fun _ => inferInstance
  haveI : QuasiCompact (f.fiberToSpecResidueField (genericPoint Y)) := hqc _
  haveI : QuasiSeparated (f.fiberToSpecResidueField (genericPoint Y)) := hqs _
  haveI hfl : Flat (Spec.map (CommRingCat.ofHom
      (algebraMap (Y.residueField (genericPoint Y)) R))) :=
    Flat.SpecMap_iff.mpr (by
      change (algebraMap (Y.residueField (genericPoint Y)) R).Flat
      rw [RingHom.flat_algebraMap_iff]; infer_instance)
  have hc : IsCompact (⊤ : (f.fiber (genericPoint Y)).Opens).1 := by
    have := (quasiCompact_iff_compactSpace (f.fiberToSpecResidueField (genericPoint Y))).mp
      inferInstance
    exact isCompact_univ
  have hqs' : IsQuasiSeparated (⊤ : (f.fiber (genericPoint Y)).Opens).1 := by
    have := (quasiSeparated_iff_quasiSeparatedSpace
      (f.fiberToSpecResidueField (genericPoint Y))).mp inferInstance
    exact isQuasiSeparated_univ
  have h := IsPullback.of_hasPullback (f.fiberToSpecResidueField (genericPoint Y))
    (Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField (genericPoint Y)) R)))
  have hiso := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right h (UY := ⊤)
    (by simp) (by simp) (by simp) (isAffineOpen_top _) (isAffineOpen_top _) hc hqs'
  have hP' := (isIso_pushoutSection_iff h _ _ _).mp hiso
  have e3 := hP'.isIso_inr_of_isIso (inst := Eq.mpr (congrArg IsIso (key _ _)) e2)
  exact Eq.mp (congrArg IsIso (key _ _)) e3

end MMP.Flips.IsContraction

end
