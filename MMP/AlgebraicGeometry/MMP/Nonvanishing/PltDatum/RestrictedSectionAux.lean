module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback

/-!
Helpers of card `lem_bnv_plt_section_restricted_section`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bnv_plt_section_restricted_section` is a card.
-/

@[expose] public section

namespace Helpers_lem_bnv_plt_section_restricted_section

open CategoryTheory AlgebraicGeometry
attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral
open MMP.Mori MMP.Flips


attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral




/-- Nontriviality of global sections is invariant under isomorphism of modules. -/
theorem nontrivial_sections_of_iso {X : Scheme.{0}} {F G : X.Modules} (e : F ≅ G)
    (h : Nontrivial Γ(F, ⊤)) : Nontrivial Γ(G, ⊤) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨e.hom.app ⊤ a, e.hom.app ⊤ b, fun h => hab ?_⟩
  have h1 := congrArg (e.inv.app ⊤) h
  have h2 : ∀ x : Γ(F, ⊤), e.inv.app ⊤ (e.hom.app ⊤ x) = x := fun x => by
    exact congrArg (fun φ : F ⟶ F => φ.app ⊤ x) e.hom_inv_id
  rwa [h2, h2] at h1







end Helpers_lem_bnv_plt_section_restricted_section
