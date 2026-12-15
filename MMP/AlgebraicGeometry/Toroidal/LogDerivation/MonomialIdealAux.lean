module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_log_derivations_monomial`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_log_derivations_monomial` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_log_derivations_monomial

universe u

open CategoryTheory AlgebraicGeometry Opposite




/-- An additive map satisfying the Leibniz rule and killing the image of `R` is an `R`-derivation. -/
theorem exists_derivation_of_add {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : A →+ A) (hmul : ∀ a b, D (a * b) = a * D b + b * D a)
    (hR : ∀ r : R, D (algebraMap R A r) = 0) :
    ∃ d : Derivation R A A, ∀ a, d a = D a :=
  ⟨Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun r a => by
        rw [Algebra.smul_def, hmul, hR, mul_zero, add_zero, RingHom.id_apply, Algebra.smul_def] }
    (fun a b => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact hmul a b), fun _ => rfl⟩

/-- The value of a derivation of the structure presheaf on the sections over an open, as an additive
map satisfying the Leibniz rule and killing the pulled back sections of the base. -/
theorem exists_addHom {X S : Scheme.{u}} {h : X ⟶ S}
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation h.c) (V : X.Opens) :
    ∃ g : Γ(X, V) →+ Γ(X, V), (∀ x, g x = δ.d (X := op V) x) ∧
      (∀ x y, g (x * y) = x * g y + y * g x) ∧
      ∀ r : Γ(S, ⊤), g (h.appLE ⊤ V le_top r) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : Γ(X, V) →+ Γ(X, V), ∀ x, g x = δ.d (X := op V) x :=
    ⟨δ.d, fun _ => rfl⟩
  refine ⟨g, hg, fun x y => ?_, fun r => ?_⟩
  · rw [hg, hg, hg]
    exact δ.d_mul (X := op V) x y
  · rw [hg]
    have h1 : h.appLE ⊤ V le_top r = X.presheaf.map (homOfLE (le_top : V ≤ h ⁻¹ᵁ ⊤)).op
        (h.app ⊤ r) := rfl
    have h2 := δ.d_map (homOfLE (le_top : V ≤ h ⁻¹ᵁ ⊤)).op (h.app ⊤ r)
    have h3 : δ.d (X := op (h ⁻¹ᵁ ⊤)) (h.app ⊤ r) = 0 := δ.d_app (X := op ⊤) r
    rw [h1]
    refine h2.trans ?_
    erw [h3]
    exact map_zero _

end Helpers_lem_tzn1_log_derivations_monomial
