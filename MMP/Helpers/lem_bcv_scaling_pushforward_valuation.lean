module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Birational.Transform
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Valuation
public import MMP.AlgebraicGeometry.Singularities.DivisorOver

/-!
Helpers of card `lem_bcv_scaling_pushforward_valuation`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_scaling_pushforward_valuation` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_scaling_pushforward_valuation

universe u

open CategoryTheory AlgebraicGeometry




/-- Two partial maps to a separated scheme representing the same rational map agree at every
point of the intersection of their domains. -/
theorem apply_eq_of_equiv {X Z : Scheme.{u}} [Z.IsSeparated] {g g' : X.PartialMap Z}
    (h : g.equiv g') {x : X} (hx : x ∈ g.domain) (hx' : x ∈ g'.domain) :
    g.hom ⟨x, hx⟩ = g'.hom ⟨x, hx'⟩ := by
  obtain ⟨W, hW, hWl, hWr, hWe⟩ := h
  let D : X.Opens := g.domain ⊓ g'.domain
  have hWD : W ≤ D := le_inf hWl hWr
  let a : D.toScheme ⟶ Z := X.homOfLE (inf_le_left : D ≤ g.domain) ≫ g.hom
  let b : D.toScheme ⟶ Z := X.homOfLE (inf_le_right : D ≤ g'.domain) ≫ g'.hom
  have hk : X.homOfLE hWD ≫ a = X.homOfLE hWD ≫ b := by
    simp only [a, b, ← Category.assoc, Scheme.homOfLE_homOfLE]
    rw [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.restrict_hom] at hWe
    exact hWe
  let l := Limits.equalizer.lift (f := a) (g := b) (X.homOfLE hWD) hk
  have hl : l ≫ Limits.equalizer.ι a b = X.homOfLE hWD := Limits.equalizer.lift_ι _ _
  have hclosed : IsClosed (Set.range (Limits.equalizer.ι a b)) :=
    (Scheme.Hom.isClosedEmbedding (Limits.equalizer.ι a b)).isClosed_range
  have hall : ∀ p : D.toScheme, p ∈ Set.range (Limits.equalizer.ι a b) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp⟩ := hcon
    have hopen : IsOpen (D.ι '' (Set.range (Limits.equalizer.ι a b))ᶜ) :=
      D.ι.isOpenEmbedding.isOpenMap _ hclosed.isOpen_compl
    obtain ⟨y, ⟨q, hq, hqy⟩, hyW⟩ := hW.inter_open_nonempty _ hopen ⟨D.ι p, p, hp, rfl⟩
    have : q ∈ Set.range (Limits.equalizer.ι a b) := by
      let w : W.toScheme := ⟨y, hyW⟩
      have hqe : q = X.homOfLE hWD w := by
        apply D.ι.isOpenEmbedding.injective
        rw [hqy]
        exact (Scheme.homOfLE_apply hWD w).symm
      rw [hqe, ← hl]
      exact ⟨l w, rfl⟩
    exact hq this
  obtain ⟨e, he⟩ := hall ⟨x, hx, hx'⟩
  have := congrArg (fun φ => φ e) (Limits.equalizer.condition a b)
  simp only [Scheme.Hom.comp_apply] at this
  rw [he] at this
  have e1 : X.homOfLE (inf_le_left : D ≤ g.domain) ⟨x, hx, hx'⟩ = ⟨x, hx⟩ :=
    Subtype.ext (Scheme.homOfLE_apply _ _)
  have e2 : X.homOfLE (inf_le_right : D ≤ g'.domain) ⟨x, hx, hx'⟩ = ⟨x, hx'⟩ :=
    Subtype.ext (Scheme.homOfLE_apply _ _)
  change g.hom (X.homOfLE (inf_le_left : D ≤ g.domain) ⟨x, hx, hx'⟩) =
    g'.hom (X.homOfLE (inf_le_right : D ≤ g'.domain) ⟨x, hx, hx'⟩) at this
  rwa [e1, e2] at this




end Helpers_lem_bcv_scaling_pushforward_valuation
