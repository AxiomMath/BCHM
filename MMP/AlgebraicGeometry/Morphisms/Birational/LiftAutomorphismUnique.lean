module
public import Mathlib
public import MMP.Attr

/-!
# Uniqueness of lifts of an automorphism along a birational morphism

Let `X` be an integral scheme separated over a scheme `S`, let `Y` be an irreducible scheme, let
`ρ : X ⟶ Y` be a morphism of schemes which restricts to an isomorphism `ρ ⁻¹ᵁ U ⟶ U` over a
nonempty open subset `U ⊆ Y`, and let `α : Y ⟶ Y` be an automorphism. Then there is at most one
`S`-morphism `h : X ⟶ X` with `h ≫ ρ = ρ ≫ α`. Indeed, any two such morphisms agree on the dense
open `ρ⁻¹(U ∩ α⁻¹(U))`, where `ρ` is a monomorphism onto its image, and two morphisms from a
reduced scheme to a separated scheme that agree on a dense open subscheme are equal.

## Main results

* `lift_unique_of_isIso_morphismRestrict`: two lifts `h₁ h₂ : X ⟶ X` of `α` along `ρ` coincide.

## Implementation notes

Abramovich and Karu [AK00] state the uniqueness of such lifts for varieties `X`, `Y` over `ℂ`, an
automorphism `α` of the `ℂ`-scheme `Y` and `ℂ`-morphisms `h₁`, `h₂`. Here the base `Spec ℂ` is
replaced by an arbitrary scheme `S`, and of the variety hypotheses only those used are kept: `X` is
integral and separated over `S`, and `Y` is irreducible. The morphisms `ρ` and `α` need not be
`S`-morphisms, and `α` is only required to be dominant, which every automorphism is.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Scheme

/-- **Uniqueness of lifts along a birational morphism.** Let `X` be an integral scheme separated
over `S`, `Y` an irreducible scheme, and `ρ : X ⟶ Y` a morphism restricting to an isomorphism
`ρ ⁻¹ᵁ U ⟶ U` over a nonempty open `U ⊆ Y`. If `α : Y ⟶ Y` is dominant (e.g. an automorphism), then
any two `S`-morphisms `h₁ h₂ : X ⟶ X` with `h₁ ≫ ρ = ρ ≫ α` and `h₂ ≫ ρ = ρ ≫ α` are equal. -/
@[mmp "lem_tsr_res2_lift_unique"]
public theorem lift_unique_of_isIso_morphismRestrict {X Y S : Scheme.{u}} [X.Over S]
    [IsIntegral X] [IsSeparated (X ↘ S)] [IrreducibleSpace Y]
    (ρ : X ⟶ Y) (U : Y.Opens) (hU : (U : Set Y).Nonempty) [IsIso (ρ ∣_ U)]
    (α : Y ⟶ Y) [IsDominant α] (h₁ h₂ : X ⟶ X) [h₁.IsOver S] [h₂.IsOver S]
    (e₁ : h₁ ≫ ρ = ρ ≫ α) (e₂ : h₂ ≫ ρ = ρ ≫ α) : h₁ = h₂ := by
  set W : X.Opens := ρ ⁻¹ᵁ (U ⊓ α ⁻¹ᵁ U) with hW
  have hne : (W : Set X).Nonempty := by
    obtain ⟨_, hy, ⟨y, rfl⟩⟩ :=
      (IsDominant.denseRange (f := α)).inter_open_nonempty (U : Set Y) U.isOpen hU
    have h1 : ((U : Set Y) ∩ α ⁻¹' U).Nonempty := by
      have := (PreirreducibleSpace.isPreirreducible_univ (X := Y))
      obtain ⟨z, -, hz1, hz2⟩ := this (U : Set Y) (α ⁻¹' U) U.isOpen
        (α.continuous.isOpen_preimage _ U.isOpen) ⟨_, trivial, hU.some_mem⟩ ⟨y, trivial, hy⟩
      exact ⟨z, hz1, hz2⟩
    obtain ⟨z, hz1, hz2⟩ := h1
    obtain ⟨v, hv⟩ := (Scheme.Hom.surjective (ρ ∣_ U)) ⟨z, hz1⟩
    refine ⟨v.1, ?_⟩
    have : ρ v.1 = z := by
      have := congrArg Subtype.val hv
      simpa using this
    show ρ v.1 ∈ (U ⊓ α ⁻¹ᵁ U : Y.Opens)
    rw [this]
    exact ⟨hz1, hz2⟩
  haveI : Nonempty W := ⟨⟨_, hne.some_mem⟩⟩
  haveI : IsDominant W.ι := by
    refine ⟨?_⟩
    have : Set.range W.ι = (W : Set X) := by simp
    unfold DenseRange
    rw [this]
    exact W.isOpen.dense hne
  have key : ∀ (h : X ⟶ X), h ≫ ρ = ρ ≫ α →
      ∃ g : (W : Scheme.{u}) ⟶ ((ρ ⁻¹ᵁ U : X.Opens) : Scheme.{u}),
        g ≫ (ρ ⁻¹ᵁ U).ι = W.ι ≫ h := by
    intro h e
    refine ⟨IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι (W.ι ≫ h) ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hw : W.ι w ∈ ρ ⁻¹ᵁ (U ⊓ α ⁻¹ᵁ U) := w.2
    have h2 : ρ (W.ι w) ∈ α ⁻¹ᵁ U := hw.2
    show ρ (h (W.ι w)) ∈ U
    have : ρ (h (W.ι w)) = α (ρ (W.ι w)) := by
      have := congrArg (fun f : X ⟶ Y => f (W.ι w)) e
      simpa using this
    rw [this]; exact h2
  obtain ⟨g₁, hg₁⟩ := key h₁ e₁
  obtain ⟨g₂, hg₂⟩ := key h₂ e₂
  have hg : ∀ (h : X ⟶ X) (g : (W : Scheme.{u}) ⟶ ((ρ ⁻¹ᵁ U : X.Opens) : Scheme.{u})),
      h ≫ ρ = ρ ≫ α → g ≫ (ρ ⁻¹ᵁ U).ι = W.ι ≫ h →
        g ≫ (ρ ∣_ U) ≫ U.ι = W.ι ≫ ρ ≫ α := by
    intro h g e hgh
    rw [morphismRestrict_ι, ← Category.assoc, hgh, Category.assoc, e]
  have : g₁ = g₂ := by
    rw [← cancel_mono (ρ ∣_ U), ← cancel_mono U.ι]
    simp only [Category.assoc]
    rw [hg h₁ g₁ e₁ hg₁, hg h₂ g₂ e₂ hg₂]
  subst this
  refine ext_of_isDominant_of_isSeparated' (S := S) W.ι ?_
  rw [← hg₁, ← hg₂]

end MMP.Scheme
