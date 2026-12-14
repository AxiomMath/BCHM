/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.InvertibleOnClosedCover.Basic

/-!
# Invertible modules on a one-point scheme

An invertible module `𝒩` on a scheme `Y` is locally trivial: every point has an open
neighbourhood `U` with `𝒩|_U ≅ 𝒪_U`. When `Y` has exactly one point, that neighbourhood is all
of `Y`, so the inclusion `U ⟶ Y` is an isomorphism and `𝒩 ≅ 𝒪_Y`. This applies in particular
to the spectrum of a field.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_iso_unit_of_subsingleton`: every invertible module
  on a scheme with exactly one point is isomorphic to the structure sheaf.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

/-- On a scheme with exactly one point, every invertible module is isomorphic to the structure
sheaf: the open neighbourhood of the point on which it is trivial is the whole scheme. -/
theorem nonempty_iso_unit_of_subsingleton {Y : Scheme.{u}} [Subsingleton Y]
    (N : Y.Modules) (x : Y)
    (hN : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 N) :
    Nonempty (N ≅ SheafOfModules.unit Y.ringCatSheaf) := by
  obtain ⟨U, hxU, ⟨e⟩⟩ := (isInvertible_iff_exists_restrict_iso_unit Y N).1 hN x
  have : Surjective U.ι := ⟨fun _ => ⟨⟨x, hxU⟩, Subsingleton.elim _ _⟩⟩
  have : IsIso U.ι := (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, this⟩
  let φ : (U : Scheme.{u}) ≅ Y := asIso U.ι
  exact ⟨((pullbackId Y).app N).symm ≪≫
    (pullbackCongr (show 𝟙 Y = φ.inv ≫ φ.hom by simp)).app N ≪≫
    ((pullbackComp φ.inv φ.hom).app N).symm ≪≫
    (pullback φ.inv).mapIso (((restrictFunctorIsoPullback U.ι).app N).symm ≪≫ e) ≪≫
    pullbackUnitIso φ.inv⟩

end AlgebraicGeometry.Scheme.Modules
