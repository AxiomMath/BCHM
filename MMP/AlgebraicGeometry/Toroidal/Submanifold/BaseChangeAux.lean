module

public import Mathlib
public import MMP.Attr

/-!
Étale morphisms are locally quasi-finite and have open neighbourhoods isolating a fibre point, used
for base change of a `B`-submanifold (`BaseChange.lean`).
-/

@[expose] public section

namespace MMP.SubmanifoldBaseChange

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




/-- Étale morphisms are locally quasi-finite. -/
theorem etale_locallyQuasiFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U V e
  have h := HasRingHomProperty.appLE @Etale f ‹_› U V e
  show RingHom.QuasiFinite _
  letI := (CommRingCat.Hom.hom (Scheme.Hom.appLE f (↑U) (↑V) e)).toAlgebra
  have : Algebra.Etale _ _ := (RingHom.etale_algebraMap).1 h
  show Algebra.QuasiFinite _ _
  infer_instance

/-- A point of the source of an étale morphism has an open neighbourhood meeting its fibre only in
the point. -/
theorem exists_open_fibre_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] (x : X) :
    ∃ O : X.Opens, x ∈ O ∧ ∀ x' ∈ O, f.base x' = f.base x → x' = x := by
  haveI := etale_locallyQuasiFinite f
  have hd := f.isDiscrete_preimage_singleton (f.base x)
  haveI := hd.to_subtype
  have h1 : IsOpen ({⟨x, rfl⟩} : Set (f.base ⁻¹' {f.base x})) := isOpen_discrete _
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 h1
  refine ⟨⟨O, hO⟩, ?_, ?_⟩
  · have : (⟨x, rfl⟩ : f.base ⁻¹' {f.base x}) ∈ Subtype.val ⁻¹' O := by rw [hOe]; rfl
    exact this
  · intro x' hx' hfx
    have : (⟨x', hfx⟩ : f.base ⁻¹' {f.base x}) ∈ Subtype.val ⁻¹' O := hx'
    rw [hOe] at this
    exact congrArg Subtype.val this


end MMP.SubmanifoldBaseChange
