module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Modules.TotalQuotientSheaf
public import MMP.AlgebraicGeometry.CohenMacaulay.SerreDuality

/-!
# Hartogs extension for locally free modules on Cohen--Macaulay schemes

Let `X` be a locally Noetherian Cohen--Macaulay scheme and `ℰ` a finite locally free
`𝒪_X`-module. If `W ⊆ V` are open and every point of `V ∖ W` has a local ring of dimension at
least two, then restriction `ℰ(V) → ℰ(W)` is bijective.

At a point `x ∈ V ∖ W` the local ring `𝒪_{X,x}` is Cohen--Macaulay of dimension `≥ 2`, so its
depth is `≥ 2` (Stacks, Tag 0342). The stalk `ℰ_x` is a finite free `𝒪_{X,x}`-module, and a
regular sequence of `𝒪_{X,x}` in the maximal ideal stays regular on the flat module `ℰ_x`, so
`ℰ_x` has depth `≥ 2` as well. Extension of sections across a closed subset along which the
stalks have depth `≥ 2` (Stacks, Tag 0E9I) gives the bijection.

## Main results

* `bijective_presheaf_map_of_isCohenMacaulay`: `ℰ(V) → ℰ(W)` is bijective when every point of
  `V ∖ W` has a local ring of dimension `≥ 2`.

## Implementation notes

A closed subset `Z ⊆ V` is encoded through its open complement `W = V ∖ Z`: the hypothesis is
an inclusion `W ≤ V` of opens with `2 ≤ dim 𝒪_{X,z}` for every `z ∈ V`, `z ∉ W`, and the
conclusion is about the restriction map `ℰ(V) → ℰ(W)`. A closed `Z ⊆ V` and the open `V ∖ Z`
determine each other. "Locally free of finite rank" is
`AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree`, and the Cohen--Macaulay condition is
`AlgebraicGeometry.IsCohenMacaulay`.

## References

* [Stacks Project, Tag 0342](https://stacks.math.columbia.edu/tag/0342)
* [Stacks Project, Tag 0E9I](https://stacks.math.columbia.edu/tag/0E9I)
-/

open CategoryTheory AlgebraicGeometry RingTheory.Sequence

universe u

namespace MMP

/-- **Hartogs extension on Cohen--Macaulay schemes.** Let `X` be a locally Noetherian
Cohen--Macaulay scheme, `ℰ` a finite locally free `𝒪_X`-module and `W ≤ V` opens such that every
point of `V` outside `W` has a local ring of dimension `≥ 2`. Then restriction `ℰ(V) → ℰ(W)` is
bijective. -/
@[mmp "lem_wpos_stacks_hartogs_cm"]
public theorem bijective_presheaf_map_of_isCohenMacaulay {X : Scheme.{u}}
    [IsLocallyNoetherian X] (hX : IsCohenMacaulay X) (E : X.Modules)
    [SheafOfModules.IsFiniteLocallyFree E] {V W : X.Opens} (h : W ≤ V)
    (hcodim : ∀ z ∈ V, z ∉ W → 2 ≤ ringKrullDim (X.presheaf.stalk z)) :
    Function.Bijective (E.presheaf.map (homOfLE h).op) := by
  have depth_self_le_depth_of_flat : ∀ (R M : Type u) [CommRing R] [IsLocalRing R]
      [AddCommGroup M] [Module R M] [Module.Flat R M] [Module.Finite R M],
      Module.depth R (IsLocalRing.maximalIdeal R) R ≤
        Module.depth R (IsLocalRing.maximalIdeal R) M := by
    intro R M _ _ _ _ _ _
    have hR : ¬ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R R) = ⊤ := by
      rw [smul_eq_mul, Ideal.mul_top]
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    by_cases hM : (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R M) = ⊤
    · simp [Module.depth, hM]
    have : Nontrivial M := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact hM (Subsingleton.elim _ _)
    simp only [Module.depth, hR, hM, if_false]
    refine iSup₂_le fun rs hrs => le_iSup₂_of_le rs ⟨hrs.1, ?_⟩ le_rfl
    have hw : IsWeaklyRegular M rs :=
      (LinearEquiv.isWeaklyRegular_congr (TensorProduct.rid R M) rs).mp
        hrs.2.toIsWeaklyRegular.isWeaklyRegular_lTensor
    exact (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hrs.1).mpr hw
  have := Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_of_isFiniteLocallyFree X E
  refine MMP.Flips.restriction_bijective_of_depth_ge_two_of_le E h fun z hz hzW => ?_
  obtain ⟨hfree, hfin⟩ := Stacks.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree E z
  haveI : Module.Flat (X.presheaf.stalk z)
      (TopCat.Presheaf.stalk (C := Ab.{u}) E.val.presheaf z) := Module.Flat.of_free
  have h1 := MMP.Mori.ringKrullDim_stalk_le_depth_of_isCohenMacaulay hX z
  have h2 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ (Module.depth (X.presheaf.stalk z)
      (IsLocalRing.maximalIdeal (X.presheaf.stalk z)) (X.presheaf.stalk z) : WithBot ℕ∞) :=
    le_trans (hcodim z hz hzW) h1
  exact le_trans (WithBot.coe_le_coe.mp h2)
    (depth_self_le_depth_of_flat (X.presheaf.stalk z)
      (TopCat.Presheaf.stalk (C := Ab.{u}) E.val.presheaf z))

end MMP
