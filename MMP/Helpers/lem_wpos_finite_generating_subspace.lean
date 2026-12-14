module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSeries

/-!
Helpers of card `lem_wpos_finite_generating_subspace`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_wpos_finite_generating_subspace` is a card.
-/

@[expose] public section

namespace Helpers_lem_wpos_finite_generating_subspace

universe u

open CategoryTheory AlgebraicGeometry
open scoped Stacks.ModuleStalk





/-- A morphism of `𝒪_X`-modules which lifts sections locally is an epimorphism. -/
theorem epi_of_local_lifts {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (H : ∀ (W : X.Opens) (s : Γ(N, W)) (x : X), x ∈ W → ∃ (W' : X.Opens) (hW' : W' ≤ W),
      x ∈ W' ∧ ∃ z : Γ(M, W'), (Scheme.Modules.Hom.app φ W') z =
        N.val.map (homOfLE hW').op s) : Epi φ := by
  have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((SheafOfModules.toSheaf X.ringCatSheaf).map φ).hom := by
    refine (TopCat.Presheaf.isLocallySurjective_iff _).2 fun W s x hx => ?_
    obtain ⟨W', hW', hxW', z, hz⟩ := H W s x hx
    exact ⟨W', hW', ⟨z, hz⟩, hxW'⟩
  exact (SheafOfModules.toSheaf X.ringCatSheaf).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)


/-- The value over `W` of a section of `M`, as an element of `Γ(M, W)`. -/
abbrev secOver {X : Scheme.{u}} {M : X.Modules} (e : M.sections) (W : X.Opens) :
    Γ(M, W) :=
  e.1 (Opposite.op W)

/-- A morphism `φ : M ⟶ B` is an epimorphism as soon as, near every point, every section of `B`
is a combination of the images of finitely many given sections of `M`. -/
theorem epi_of_local_combination {X : Scheme.{u}} {M B : X.Modules} (φ : M ⟶ B)
    {I : Type u} [Fintype I] (e : I → M.sections)
    (H : ∀ (W : X.Opens) (s : Γ(B, W)) (x : X), x ∈ W → ∃ (W' : X.Opens) (hW' : W' ≤ W),
      x ∈ W' ∧ ∃ c : I → Γ(X, W'),
        B.val.map (homOfLE hW').op s =
          ∑ i, c i • Scheme.Modules.Hom.app φ W' (secOver (e i) W')) :
    Epi φ := by
  refine epi_of_local_lifts _ fun W s x hx => ?_
  obtain ⟨W', hW', hxW', c, hc⟩ := H W s x hx
  refine ⟨W', hW', hxW', ∑ i, c i • secOver (e i) W', ?_⟩
  rw [hc, map_sum]
  exact Finset.sum_congr rfl fun i _ => Scheme.Modules.Hom.app_smul φ _ _

/-- The morphism from a free module given by sections is an epimorphism as soon as, near every
point, every section is a linear combination of the given sections. -/
theorem epi_freeHomEquiv_symm_of_local_combination {X : Scheme.{u}} {B : X.Modules}
    {I : Type u} [Fintype I] (t : I → B.sections)
    (H : ∀ (W : X.Opens) (s : Γ(B, W)) (x : X), x ∈ W → ∃ (W' : X.Opens) (hW' : W' ≤ W),
      x ∈ W' ∧ ∃ c : I → Γ(X, W'),
        B.val.map (homOfLE hW').op s = ∑ i, c i • secOver (t i) W') :
    Epi (B.freeHomEquiv.symm t) := by
  refine epi_of_local_combination (B.freeHomEquiv.symm t) (fun i => SheafOfModules.freeSection i)
    fun W s x hx => ?_
  obtain ⟨W', hW', hxW', c, hc⟩ := H W s x hx
  refine ⟨W', hW', hxW', c, ?_⟩
  rw [hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact (congrArg (fun s : B.sections => secOver s W')
    (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection t i)).symm


end Helpers_lem_wpos_finite_generating_subspace
