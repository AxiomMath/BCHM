module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.Blowup.SmoothCanonical

/-!
Helpers of card `lem_tsr_toric_form_injective`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_toric_form_injective` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_toric_form_injective

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] {sX : X ⟶ Spec (.of k)} {n : ℕ}




section Algebra

variable {k A K : Type*} [CommRing k] [CommRing A] [CommRing K] [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K]


end Algebra

section Algebra'

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- Along a bijective algebra map `R → S`, `Ω_{R/k} → Ω_{S/k}` is bijective. -/
theorem bijective_kaehler_map_of_bijective (h : Function.Bijective (algebraMap R S)) :
    Function.Bijective (KaehlerDifferential.map k k R S) := by
  haveI : IsLocalization (⊥ : Submonoid R) S :=
    (IsLocalization.isLocalization_iff_of_algEquiv (⊥ : Submonoid R)
      (AlgEquiv.ofBijective (Algebra.ofId R S) h)).mp
      (IsLocalization.self fun x hx => by rw [Submonoid.mem_bot.mp hx]; exact isUnit_one)
  haveI := KaehlerDifferential.isLocalizedModule_map k R S (⊥ : Submonoid R)
  constructor
  · intro m m' hm
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists (⊥ : Submonoid R)
      (KaehlerDifferential.map k k R S)).1 hm
    have hc1 : (c : R) = 1 := Submonoid.mem_bot.mp c.2
    rwa [Submonoid.smul_def, Submonoid.smul_def, hc1, one_smul, one_smul] at hc
  · intro y
    obtain ⟨⟨m, c⟩, hc⟩ :=
      IsLocalizedModule.surj (⊥ : Submonoid R) (KaehlerDifferential.map k k R S) y
    refine ⟨m, ?_⟩
    have hc1 : (c : R) = 1 := Submonoid.mem_bot.mp c.2
    rw [Submonoid.smul_def, hc1, one_smul] at hc
    exact hc.symm

/-- If `R → S` is a bijective algebra map and `Ω_{S/k}` is free, so is `Ω_{R/k}`. -/
theorem free_kaehler_of_bijective (h : Function.Bijective (algebraMap R S))
    [Module.Free S Ω[S⁄k]] : Module.Free R Ω[R⁄k] := by
  let e : R ≃+* S := RingEquiv.ofBijective (algebraMap R S) h
  let b := Module.Free.chooseBasis S Ω[S⁄k]
  let b' : Module.Basis _ R Ω[S⁄k] := b.mapCoeffs e.symm (fun c x => by
    rw [← algebraMap_smul S (e.symm c) x]
    congr 1
    exact e.apply_symm_apply c)
  haveI : Module.Free R Ω[S⁄k] := Module.Free.of_basis b'
  exact Module.Free.of_equiv (LinearEquiv.ofBijective (KaehlerDifferential.map k k R S)
    (bijective_kaehler_map_of_bijective h)).symm

end Algebra'

section Stalk

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}


variable [IsIntegral X]


end Stalk

end Helpers_lem_tsr_toric_form_injective
