module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Birational.LiftAutomorphismUnique

/-!
# Lifting a group action along a birational morphism

Let `ρ : X ⟶ Y` be a morphism of schemes which restricts to an isomorphism `ρ ⁻¹ᵁ U ⟶ U` over a
nonempty open subset `U ⊆ Y`, and let a group `G` act on `Y` by automorphisms `γ_Y`. If every
`γ_Y` lifts along `ρ` to a morphism `γ_X : X ⟶ X` over the base, with `γ_X ≫ ρ = ρ ≫ γ_Y`, then
the lifts are unique, hence compatible with the group law, and `γ ↦ γ_X` is a group
homomorphism from `G` to the automorphism group of `X`.

## Main results

* `Scheme.exists_monoidHom_aut_of_isIso_morphismRestrict`: the lifts `γ_X` are the values of a
  group homomorphism `G →* Aut X`.

## Implementation notes

Abramovich and Karu state the result for varieties `X`, `Y` over `ℂ`, an action of `G` by
automorphisms of the `ℂ`-scheme `Y`, and `ℂ`-morphisms `γ_X`. Here the base `Spec ℂ` is replaced by
an arbitrary scheme `S`, and of the variety hypotheses only those used are kept: `X` is integral
and separated over `S`, and `Y` is irreducible. The action on `Y` is a homomorphism `G →* Aut Y`,
and need not be by `S`-morphisms. In `Aut X` the product `a * b` has underlying morphism
`b.asIso.hom ≫ a.asIso.hom`, the composite `a ∘ b`. Each automorphism in the conclusion is one of
the `S`-scheme `X`, since its underlying morphism is the `S`-morphism `γ_X` (and the inverse of an
`S`-isomorphism is an `S`-morphism).

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

universe u v

open CategoryTheory AlgebraicGeometry

namespace MMP.Scheme

/-- **Lifting a group action along a birational morphism.** Let `X` be an integral scheme
separated over `S`, `Y` an irreducible scheme, and `ρ : X ⟶ Y` a morphism restricting to an
isomorphism `ρ ⁻¹ᵁ U ⟶ U` over a nonempty open `U ⊆ Y`. Let a group `G` act on `Y` through
`act : G →* Aut Y`, and let `lift g : X ⟶ X` be `S`-morphisms with
`lift g ≫ ρ = ρ ≫ (act g).asIso.hom`. Then there is a group homomorphism `Φ : G →* Aut X` with
`(Φ g).asIso.hom = lift g` for every `g`. -/
@[mmp "lem_tsr_res2_lift_action"]
public theorem exists_monoidHom_aut_of_isIso_morphismRestrict {X Y S : Scheme.{u}} [X.Over S]
    [IsIntegral X] [IsSeparated (X ↘ S)] [IrreducibleSpace Y]
    (ρ : X ⟶ Y) (U : Y.Opens) (hU : (U : Set Y).Nonempty) [IsIso (ρ ∣_ U)]
    {G : Type v} [Group G] (act : G →* Aut Y) (lift : G → (X ⟶ X))
    [∀ g, (lift g).IsOver S] (hlift : ∀ g, lift g ≫ ρ = ρ ≫ (act g).asIso.hom) :
    ∃ Φ : G →* Aut X, ∀ g, (Φ g).asIso.hom = lift g := by
  have hmul : ∀ g h, lift h ≫ lift g = lift (g * h) := by
    intro g h
    refine lift_unique_of_isIso_morphismRestrict (S := S) ρ U hU (act (g * h)).asIso.hom
      (lift h ≫ lift g) (lift (g * h)) ?_ (hlift _)
    rw [Category.assoc, hlift g, ← Category.assoc, hlift h, Category.assoc, map_mul]
    rfl
  have hone : lift 1 = 𝟙 X := by
    refine lift_unique_of_isIso_morphismRestrict (S := S) ρ U hU (act 1).asIso.hom
      (lift 1) (𝟙 X) (hlift 1) ?_
    simp
  refine ⟨{ toFun := fun g => ⟨lift g, lift g⁻¹, ?_, ?_⟩
            map_one' := ?_
            map_mul' := ?_ }, fun g => rfl⟩
  · rw [hmul, inv_mul_cancel, hone]
  · rw [hmul, mul_inv_cancel, hone]
  · apply Aut.ext
    apply Iso.ext
    exact hone
  · intro a b
    apply Aut.ext
    apply Iso.ext
    exact (hmul a b).symm

end MMP.Scheme
