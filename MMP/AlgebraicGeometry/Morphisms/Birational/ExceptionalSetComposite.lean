module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap

/-!
# The exceptional set of a composite with a local isomorphism

Let `β : B' ⟶ B` and `m : W ⟶ B'` be morphisms of schemes and `U' ⊆ B'` an open subset
with `Ex(β) ⊆ B' ∖ U'`. If `m` restricts to an isomorphism `m⁻¹(U') ⟶ U'`, then
`Ex(β ∘ m) ⊆ W ∖ m⁻¹(U')`.

## Main results

* `Mori.exceptionalSet_comp_subset_compl_preimage`: the exceptional set of `m ≫ β` misses
  `m⁻¹(U')`.

## Implementation notes

The open subset of `W` on which `m` is an isomorphism onto `U'` is `m ⁻¹ᵁ U'`, and the hypothesis
that `m` restricts to an isomorphism `m⁻¹(U') ⟶ U'` is the instance `IsIso (m ∣_ U')`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

/-- If `Ex(β) ⊆ B' ∖ U'` and `m : W ⟶ B'` restricts to an isomorphism `m⁻¹(U') ⟶ U'`, then
`Ex(m ≫ β) ⊆ W ∖ m⁻¹(U')`. -/
@[mmp "lem_tzn2_exceptional_composite"]
public theorem exceptionalSet_comp_subset_compl_preimage {W B' B : Scheme.{u}} (β : B' ⟶ B)
    (m : W ⟶ B') (U' : B'.Opens) (hβ : (exceptionalSet β : Set B') ⊆ (U' : Set B')ᶜ)
    [IsIso (m ∣_ U')] :
    (exceptionalSet (m ≫ β) : Set W) ⊆ ((m ⁻¹ᵁ U' : W.Opens) : Set W)ᶜ := by
  set L := biregularLocus β with hLdef
  haveI : IsIso (β ∣_ L) := isBiregular_biregularLocus β
  have hU' : U' ≤ β ⁻¹ᵁ L := by
    intro y hy
    by_contra h
    exact hβ h hy
  let g : (β ⁻¹ᵁ L).toScheme ⟶ B := (β ∣_ L) ≫ L.ι
  have hg : (β ⁻¹ᵁ L).ι ≫ β = g := by simp [g]
  let U'' : (β ⁻¹ᵁ L).toScheme.Opens := (β ⁻¹ᵁ L).ι ⁻¹ᵁ U'
  let V : B.Opens := g ''ᵁ U''
  have hVL : V ≤ L := by
    intro z hz
    obtain ⟨y, -, rfl⟩ := hz
    exact ((β ∣_ L) y).2
  have hVU : β ⁻¹ᵁ V ≤ U' := by
    intro y hy
    have hyL : y ∈ β ⁻¹ᵁ L := hVL hy
    have h : g ⁻¹ᵁ V = U'' := Scheme.Hom.preimage_image_eq g U''
    have : (⟨y, hyL⟩ : (β ⁻¹ᵁ L).toScheme) ∈ g ⁻¹ᵁ V := by
      change g ⟨y, hyL⟩ ∈ V
      rw [← hg]
      exact hy
    rw [h] at this
    exact this
  have hmem : ∀ y ∈ U', β y ∈ V := by
    intro y hy
    refine ⟨⟨y, hU' hy⟩, hy, ?_⟩
    rw [← hg]
    rfl
  have h1 : IsBiregular β V := isBiregular_iff_le_biregularLocus.mpr hVL
  have h2 : IsBiregular m (β ⁻¹ᵁ V) := by
    refine isBiregular_iff_le_biregularLocus.mpr (hVU.trans ?_)
    exact le_biregularLocus (f := m) (inferInstanceAs (IsIso (m ∣_ U')))
  have h3 : IsBiregular (m ≫ β) V := by
    haveI : IsIso (β ∣_ V) := h1
    haveI : IsIso (m ∣_ β ⁻¹ᵁ V) := h2
    change IsIso ((m ≫ β) ∣_ V)
    rw [morphismRestrict_comp]
    have h2' : IsIso (m ∣_ β ⁻¹ᵁ V) := h2
    have h1' : IsIso (β ∣_ V) := h1
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h2' h1'
  intro x hx hx'
  have := hmem (m x) hx'
  exact hx (isBiregular_iff_le_biregularLocus.mp h3 (by simpa using this))

end MMP.Mori
