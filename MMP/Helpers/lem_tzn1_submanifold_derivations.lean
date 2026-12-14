module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_submanifold_derivations`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_submanifold_derivations` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_submanifold_derivations

universe u

open CategoryTheory AlgebraicGeometry Opposite




section Helpers

/-- The restriction map of the structure sheaf. -/
abbrev resMap {X : Scheme.{u}} {W W' : X.Opens} (h : W' ≤ W) :
    Γ(X, W) →+* Γ(X, W') :=
  (X.presheaf.map (homOfLE h).op).hom

theorem resMap_comp {X : Scheme.{u}} {W W' W'' : X.Opens} (h : W' ≤ W) (h' : W'' ≤ W')
    (s : Γ(X, W)) : resMap h' (resMap h s) = resMap (h'.trans h) s := by
  simp only [resMap]
  rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]
  rfl

/-- Sections of the structure sheaf that agree locally are equal. -/
theorem ext_of_local {X : Scheme.{u}} {W : X.Opens} {s t : Γ(X, W)}
    (h : ∀ x ∈ W, ∃ (W' : X.Opens) (hW' : W' ≤ W), x ∈ W' ∧ resMap hW' s = resMap hW' t) :
    s = t := by
  choose! W' hW' hx hst using h
  refine TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun x : W => W' x) W
    (fun x => homOfLE (hW' x x.2)) ?_ s t (fun x => hst x x.2)
  intro x hxW
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hxW⟩, hx x hxW⟩

theorem resMap_appLE {U M : Scheme.{u}} (φ : U ⟶ M) {V : M.Opens} {W W' : U.Opens}
    (h : W ≤ φ ⁻¹ᵁ V) (h' : W' ≤ W) (a : Γ(M, V)) :
    resMap h' (φ.appLE V W h a) = φ.appLE V W' (h'.trans h) a := by
  simp only [resMap]
  rw [← CommRingCat.comp_apply]
  rw [Scheme.Hom.appLE_map]

theorem appLE_resMap {U M : Scheme.{u}} (φ : U ⟶ M) {V V' : M.Opens} {W : U.Opens}
    (h : W ≤ φ ⁻¹ᵁ V') (h' : V' ≤ V) (a : Γ(M, V)) :
    φ.appLE V' W h (resMap h' a) = φ.appLE V W (h.trans (φ.preimage_mono h')) a := by
  simp only [resMap]
  rw [← CommRingCat.comp_apply]
  rw [Scheme.Hom.map_appLE]

section Closed

variable {X Y : Scheme.{u}} (g : Y ⟶ X)

theorem res_app {V V' : X.Opens} (h : V' ≤ V) (a : Γ(X, V)) :
    resMap (g.preimage_mono h) (g.app V a) = g.app V' (resMap h a) := by
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, resMap_appLE, appLE_resMap]

theorem exists_affine_pair [IsClosedImmersion g] {U : Y.Opens} {P : X.Opens} {y : Y}
    (hy : y ∈ U) (hyP : g y ∈ P) :
    ∃ V : X.Opens, IsAffineOpen V ∧ y ∈ g ⁻¹ᵁ V ∧ g ⁻¹ᵁ V ≤ U ∧ V ≤ P := by
  obtain ⟨O, hO, hOU⟩ := g.isEmbedding.isInducing.isOpen_iff.mp U.isOpen
  have hyO : g y ∈ (⟨O, hO⟩ : X.Opens) := by
    show g y ∈ O
    rw [← Set.mem_preimage, hOU]; exact hy
  obtain ⟨V, hV, hxV, hVO⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show g y ∈ (⟨O, hO⟩ ⊓ P : X.Opens) from ⟨hyO, hyP⟩)
  refine ⟨V, hV, hxV, ?_, hVO.trans inf_le_right⟩
  intro z hz
  have h2 : z ∈ g ⁻¹' O := (hVO hz : g z ∈ (⟨O, hO⟩ ⊓ P : X.Opens)).1
  rw [hOU] at h2
  exact h2

/-- A derivation of `𝒪_X` that preserves the kernel of the closed immersion `g`, as a family of
additive maps on the rings of sections. -/
structure DerData (g : Y ⟶ X) where
  δ : ∀ V : X.Opens, Γ(X, V) →+ Γ(X, V)
  mul : ∀ (V : X.Opens) (a b : Γ(X, V)), δ V (a * b) = a * δ V b + b * δ V a
  res : ∀ {V V' : X.Opens} (h : V' ≤ V) (a : Γ(X, V)), resMap h (δ V a) = δ V' (resMap h a)
  ker : ∀ V : X.Opens, IsAffineOpen V → ∀ a : Γ(X, V), g.app V a = 0 → g.app V (δ V a) = 0

variable {g}

theorem DerData.congr (D : DerData g) {V : X.Opens} (hV : IsAffineOpen V)
    {a b : Γ(X, V)} (h : g.app V a = g.app V b) : g.app V (D.δ V a) = g.app V (D.δ V b) := by
  have := D.ker V hV (a - b) (by rw [map_sub, h, sub_self])
  rwa [map_sub, map_sub, sub_eq_zero] at this


/-- `t` is the image of `s` under the induced derivation, locally. -/
def LocRel (D : DerData g) (U : Y.Opens) (s t : Γ(Y, U)) : Prop :=
  ∀ y ∈ U, ∃ (V : X.Opens) (_ : IsAffineOpen V) (h : g ⁻¹ᵁ V ≤ U), y ∈ g ⁻¹ᵁ V ∧
    ∃ a : Γ(X, V), resMap h s = g.app V a ∧ resMap h t = g.app V (D.δ V a)















end Closed




end Helpers

end Helpers_lem_tzn1_submanifold_derivations
