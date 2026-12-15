module

public import Mathlib
public import MMP.Attr

/-!
Radicals of ideal sheaves under pullback and isomorphisms, used for toroidal centres under
reassociation of a product (`TorusReduction.lean`).
-/

@[expose] public section

namespace MMP.ToroidalCentreReassociation

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry




open Scheme.IdealSheafData in
theorem rad_comap_rad {X Z : Scheme.{u}} (I : Z.IdealSheafData) (g : X ⟶ Z) :
    (I.radical.comap g).radical = (I.comap g).radical := by
  rw [← vanishingIdeal_support, ← vanishingIdeal_support (I := I.comap g), support_comap,
    support_comap, support_radical]

open Scheme.IdealSheafData in
theorem rad_rad {X : Scheme.{u}} (I : X.IdealSheafData) :
    I.radical.radical = I.radical := by
  have := vanishingIdeal_support (I := I.radical)
  rw [support_radical, vanishingIdeal_support] at this
  exact this.symm

open Scheme.IdealSheafData in
theorem comap_rad_of_isIso {X Z : Scheme.{u}} (I : Z.IdealSheafData) (a : X ⟶ Z)
    [IsIso a] : I.radical.comap a = (I.comap a).radical := by
  apply eq_of_forall_le_iff
  intro J'
  have h1 : J' ≤ I.radical.comap a ↔ J'.comap (inv a) ≤ I.radical := by
    constructor
    · intro h
      have := comap_mono (inv a) h
      simpa [← comap_comp] using this
    · intro h
      have := comap_mono a h
      simpa [← comap_comp] using this
  rw [h1, ← vanishingIdeal_support, ← vanishingIdeal_support (I := I.comap a),
    ← le_support_iff_le_vanishingIdeal, ← le_support_iff_le_vanishingIdeal, support_comap,
    support_comap]
  simp only [SetLike.le_def, TopologicalSpace.Closeds.coe_preimage]
  have e1 : ∀ x, (inv a).base (a.base x) = x := fun x => by
    rw [← Scheme.Hom.comp_apply]; simp
  have e2 : ∀ x, a.base ((inv a).base x) = x := fun x => by
    rw [← Scheme.Hom.comp_apply]; simp
  constructor
  · intro h x hx
    have := h (show a.base x ∈ I.support from hx)
    change (inv a).base (a.base x) ∈ J'.support at this
    rwa [e1] at this
  · intro h z hz
    show (inv a).base z ∈ J'.support
    apply h
    show a.base ((inv a).base z) ∈ I.support
    rwa [e2]



end MMP.ToroidalCentreReassociation
