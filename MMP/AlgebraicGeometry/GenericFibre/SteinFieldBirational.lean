module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.GenericFibre.SteinField
public import MMP.AlgebraicGeometry.GenericFibre.Normal
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap
public import MMP.AlgebraicGeometry.Morphisms.SteinFactorization

/-!
# The Stein field is a birational invariant

Let `π : X ⟶ U` be a morphism to an integral scheme with generic point `η`, and let
`f : X' ⟶ X` be a proper birational morphism from an integral scheme to a normal integral
locally noetherian scheme. Write `X_η` and `X'_η` for the generic fibres of `π` and `π ∘ f`, and
`f_η : X'_η ⟶ X_η` for the base change of `f`. Then pulling back global functions along `f_η`
is an isomorphism `Γ(X_η, 𝒪) ≅ Γ(X'_η, 𝒪)` of Stein fields
`AlgebraicGeometry.Scheme.Hom.steinField π ≅ AlgebraicGeometry.Scheme.Hom.steinField (f ≫ π)`.

The isomorphism follows from Zariski's main theorem in its weak form: `f_η` is proper and
birational and `X_η` is a normal integral scheme, so `f_η_* 𝒪_{X'_η} = 𝒪_{X_η}`.

## Main results

* `Scheme.Hom.isIso_appTop_pullbackMap_fiber_genericPoint`: the map of Stein fields induced
  by a proper birational morphism is an isomorphism.

## Implementation notes

The base change `f_η` is the map of pullbacks `pullback.map` induced by `f`, the identity of
`U` and the identity of `Spec κ(η)`, and `f_η^*` is its map on global sections `appTop`.

The isomorphism is proved in greater generality than in [BCHM], where `π` is a surjective
projective morphism of normal projective complex varieties and `f` is a projective birational
morphism from a normal projective variety. Here `U` and `X'` are integral, `X` is integral, normal
and locally noetherian, and `f` is proper and birational; no base field, projectivity or
surjectivity of `π`, or normality of `X'` is assumed. If `π` is not dominant both generic fibres
are empty and the statement is trivial.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP.Scheme.Hom

/-- Flat base change along an affine `g : Z ⟶ U`: if `f` is quasi-compact and quasi-separated and
`f.app W` is an isomorphism for all `W`, then the base change of `f` along `g` is an isomorphism
on sections over the preimage of any affine `W` lying over an affine `V` containing the image of
`g`. -/
private theorem isIso_app_pullbackMap_preimage_of_isIso_app {X X' U Z : Scheme.{u}}
    (π : X ⟶ U) (f : X' ⟶ X) (g : Z ⟶ U) [Flat g] [IsAffine Z]
    [QuasiCompact f] [QuasiSeparated f] (hf : ∀ W : X.Opens, IsIso (f.app W))
    {V : U.Opens} (hV : IsAffineOpen V) {W : X.Opens} (hW : IsAffineOpen W) (hWV : W ≤ π ⁻¹ᵁ V)
    (hgV : (⊤ : Z.Opens) ≤ g ⁻¹ᵁ V) :
    IsIso ((pullback.map (f ≫ π) g π g f (𝟙 _) (𝟙 _) (by simp) (by simp)).app
      (pullback.fst π g ⁻¹ᵁ W)) := by
  set φ := pullback.map (f ≫ π) g π g f (𝟙 _) (𝟙 _) (by simp) (by simp) with hφ
  have hW'V : f ⁻¹ᵁ W ≤ (f ≫ π) ⁻¹ᵁ V := by
    rw [Scheme.Hom.comp_preimage]; exact f.preimage_mono hWV
  have H := (IsPullback.of_hasPullback π g).flip
  have H' := (IsPullback.of_hasPullback (f ≫ π) g).flip
  have hUY : pullback.fst π g ⁻¹ᵁ W = pullback.snd π g ⁻¹ᵁ ⊤ ⊓ pullback.fst π g ⁻¹ᵁ W :=
    (top_inf_eq _).symm
  have hφfst : φ ≫ pullback.fst π g = pullback.fst (f ≫ π) g ≫ f := by simp [hφ]
  have hφsnd : φ ≫ pullback.snd π g = pullback.snd (f ≫ π) g := by simp [hφ]
  have hUY' : φ ⁻¹ᵁ (pullback.fst π g ⁻¹ᵁ W) =
      pullback.snd (f ≫ π) g ⁻¹ᵁ ⊤ ⊓ pullback.fst (f ≫ π) g ⁻¹ᵁ (f ⁻¹ᵁ W) := by
    rw [Scheme.Hom.preimage_top, top_inf_eq, ← Scheme.Hom.comp_preimage φ, hφfst,
      Scheme.Hom.comp_preimage]
  have s := isIso_pushoutSection_of_isQuasiSeparated_of_flat_left H hWV hgV hUY (iX := g)
    hV (isAffineOpen_top Z) hW.isCompact hW.isQuasiSeparated
  have s' := isIso_pushoutSection_of_isQuasiSeparated_of_flat_left H' hW'V hgV hUY' (iX := g)
    hV (isAffineOpen_top Z) (f.isCompact_preimage hW.isCompact)
    (f.isQuasiSeparated_preimage hW.isQuasiSeparated)
  have hfW : IsIso (f.appLE W (f ⁻¹ᵁ W) le_rfl) := by
    rw [← Scheme.Hom.app_eq_appLE]; exact hf W
  let m := pushout.map (g.appLE V ⊤ hgV) (π.appLE V W hWV) (g.appLE V ⊤ hgV)
    ((f ≫ π).appLE V (f ⁻¹ᵁ W) hW'V) (𝟙 _) (f.appLE W (f ⁻¹ᵁ W) le_rfl) (𝟙 _) (by simp)
    (by simp [Scheme.Hom.appLE_comp_appLE])
  have hm : IsIso m := by infer_instance
  have key : pushoutSection H hWV hgV hUY ≫ φ.appLE _ _ le_rfl =
      m ≫ pushoutSection H' hW'V hgV hUY' := by
    apply pushout.hom_ext
    · simp [m, Scheme.Hom.appLE_comp_appLE, hφsnd]
    · simp [m, Scheme.Hom.appLE_comp_appLE, hφfst]
  rw [Scheme.Hom.app_eq_appLE]
  have : IsIso (pushoutSection H hWV hgV hUY ≫ φ.appLE _ _ le_rfl) := by rw [key]; infer_instance
  exact IsIso.of_isIso_comp_left (pushoutSection H hWV hgV hUY) _

/-- Flat base change along an affine flat `g : Z ⟶ U` preserves `f_* 𝒪_{X'} = 𝒪_X` on global
sections, for `f` quasi-compact and quasi-separated. -/
private theorem isIso_appTop_pullbackMap_of_isIso_app {X X' U Z : Scheme.{u}}
    (π : X ⟶ U) (f : X' ⟶ X) (g : Z ⟶ U) [Flat g] [IsAffine Z]
    [QuasiCompact f] [QuasiSeparated f] (hf : ∀ W : X.Opens, IsIso (f.app W))
    (hg : ∀ V : U.Opens, (V : Set U).Nonempty → (⊤ : Z.Opens) ≤ g ⁻¹ᵁ V) :
    IsIso (pullback.map (f ≫ π) g π g f (𝟙 _) (𝟙 _) (by simp) (by simp)).appTop := by
  set φ := pullback.map (f ≫ π) g π g f (𝟙 _) (𝟙 _) (by simp) (by simp) with hφ
  set p := pullback.fst π g
  let ψ : (TopCat.Sheaf.pushforward CommRingCat p.base).obj (pullback π g).sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat p.base).obj
        ((TopCat.Sheaf.pushforward CommRingCat φ.base).obj (pullback (f ≫ π) g).sheaf) :=
    (TopCat.Sheaf.pushforward CommRingCat p.base).map ⟨φ.c⟩
  let ι := {W : X.Opens // IsAffineOpen W ∧
    ∃ V : U.Opens, IsAffineOpen V ∧ W ≤ π ⁻¹ᵁ V ∧ (⊤ : Z.Opens) ≤ g ⁻¹ᵁ V}
  have hB : TopologicalSpace.Opens.IsBasis (Set.range (fun i : ι => i.1)) := by
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro O x hx
    obtain ⟨V, hV, hxV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (X := U) (U := ⊤) (x := π x) trivial
    obtain ⟨W, hW, hxW, hWO⟩ :=
      exists_isAffineOpen_mem_and_subset (X := X) (U := O ⊓ π ⁻¹ᵁ V) (x := x) ⟨hx, hxV⟩
    refine ⟨W, ⟨⟨W, hW, V, hV, ?_, hg V ⟨_, hxV⟩⟩, rfl⟩, hxW, ?_⟩
    · intro y hy; exact (hWO hy).2
    · intro y hy; exact (hWO hy).1
  have hψ : IsIso ψ := by
    refine TopCat.Sheaf.isIso_iff_isIso_basis hB (fun i => ?_)
    obtain ⟨W, hW, V, hV, hWV, hgV⟩ := i
    exact isIso_app_pullbackMap_preimage_of_isIso_app π f g hf hV hW hWV hgV
  have : IsIso ψ.hom := (ObjectProperty.isIso_hom_iff ψ).mpr hψ
  exact NatIso.isIso_app_of_isIso ψ.hom (Opposite.op ⊤)

/-- The residue map at a point with field stalk is an isomorphism, so `Spec κ(s) ⟶ S` is flat. -/
private theorem flat_fromSpecResidueField_of_isField {S : Scheme.{u}} (s : S)
    (hs : IsField (S.presheaf.stalk s)) : Flat (S.fromSpecResidueField s) := by
  have hbij : Function.Bijective (S.residue s).hom := by
    refine ⟨?_, IsLocalRing.residue_surjective⟩
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : a ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk s) :=
      (IsLocalRing.residue_eq_zero_iff a).mp ha
    rwa [(IsLocalRing.isField_iff_maximalIdeal_eq).mp hs] at this
  have : IsIso (S.residue s) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have := flat_fromSpecStalk S s
  dsimp only [Scheme.fromSpecResidueField]
  infer_instance

/-- **Zariski's main theorem** for a proper birational morphism of integral schemes onto a normal
one: `f.app W` is an isomorphism for every open `W`. -/
private theorem isIso_app_of_isProper_of_isBirationalMorphism {X X' : Scheme.{u}}
    [IsIntegral X] [IsNormal X] [IsIntegral X'] (f : X' ⟶ X) [IsProper f]
    (hf : MMP.Mori.IsBirationalMorphism f) (W : X.Opens) : IsIso (f.app W) := by
  have hbir := MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hf
  have : IsIso (f.fiberToSpecResidueField (genericPoint X)) :=
    isIso_fiberToSpecResidueField_genericPoint_of_isBirational f hbir
  have : IsIso (f.fiberToSpecResidueField (genericPoint X)).c :=
    PresheafedSpace.c_isIso_of_iso (f.fiberToSpecResidueField (genericPoint X)).toPshHom
  have : IsIso (f.fiberToSpecResidueField (genericPoint X)).appTop :=
    NatIso.isIso_app_of_isIso _ (Opposite.op ⊤)
  have hc : IsIso f.c := Stacks.SteinFactorization.isIso_c_of_isNormal f
    (fun x hx ↦ by simpa [genericPoints_eq_singleton] using hbir.1.mapsTo hx) inferInstance
  exact NatIso.isIso_app_of_isIso f.c (Opposite.op W)

/-- **The Stein field does not change under a birational modification.** Let `π : X ⟶ U` be a
morphism to an integral scheme with generic point `η`, and `f : X' ⟶ X` a proper birational
morphism from an integral scheme to a normal integral locally noetherian scheme. Then the base
change `f_η : X'_η ⟶ X_η` of `f` to the generic fibres induces an isomorphism
`π.steinField ⟶ (f ≫ π).steinField` on global sections. -/
@[mmp "lem_bfd_birational_stein_field"]
public theorem isIso_appTop_pullbackMap_fiber_genericPoint {X X' U : Scheme.{u}}
    [IsIntegral U] [IsIntegral X] [IsNormal X] [IsLocallyNoetherian X] [IsIntegral X']
    (π : X ⟶ U) (f : X' ⟶ X) [IsProper f] (hf : MMP.Mori.IsBirationalMorphism f) :
    IsIso (show π.steinField ⟶ (f ≫ π).steinField from
      (pullback.map (f ≫ π) (U.fromSpecResidueField (genericPoint U)) π
        (U.fromSpecResidueField (genericPoint U)) f (𝟙 _) (𝟙 _) (by simp) (by simp)).appTop) := by
  have : Flat (U.fromSpecResidueField (genericPoint U)) :=
    flat_fromSpecResidueField_of_isField _ (Field.toIsField _)
  refine isIso_appTop_pullbackMap_of_isIso_app π f (U.fromSpecResidueField (genericPoint U))
    (isIso_app_of_isProper_of_isBirationalMorphism f hf) fun V hV ↦ ?_
  intro z _
  have hη : genericPoint U ∈ (V : Set U) := by
    rw [(genericPoint_spec U).mem_open_set_iff V.isOpen]
    simpa using hV
  simpa using hη

end MMP.Scheme.Hom

end
