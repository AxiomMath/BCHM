module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_or_exact_cone`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_exact_cone` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_exact_cone




lemma lift_of_apply {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (f : M →+ G) (x : M) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of x) = f x := by
  have h := DFunLike.congr_fun
    ((Algebra.GrothendieckAddGroup.lift (M := M) (G := G)).symm_apply_apply f) x
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at h
  exact h

/-- The group completion of `ℕ^ι` contains `ℤ^ι` as a retract. -/
lemma exists_retraction (ι : Type*) :
    ∃ (ψ : (ι →₀ ℤ) →+ Algebra.GrothendieckAddGroup (ι →₀ ℕ))
      (ρ : Algebra.GrothendieckAddGroup (ι →₀ ℕ) →+ (ι →₀ ℤ)),
      (∀ a, ρ (ψ a) = a) ∧
      (∀ i (z : ℤ), ψ (Finsupp.single i z) =
        z • Algebra.GrothendieckAddGroup.of (Finsupp.single i 1)) ∧
      (∀ b i, 0 ≤ ρ (Algebra.GrothendieckAddGroup.of b) i) := by
  have hψ : ∀ (i : ι) (z : ℤ), (Finsupp.liftAddHom fun i =>
      zmultiplesHom (Algebra.GrothendieckAddGroup (ι →₀ ℕ))
        (Algebra.GrothendieckAddGroup.of (Finsupp.single i 1))) (Finsupp.single i z) =
      z • Algebra.GrothendieckAddGroup.of (Finsupp.single i 1) := by
    intro i z
    rw [Finsupp.liftAddHom_apply_single]
    rfl
  refine ⟨Finsupp.liftAddHom fun i => zmultiplesHom _
      (Algebra.GrothendieckAddGroup.of (Finsupp.single i 1)),
    Algebra.GrothendieckAddGroup.lift
      (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)), ?_, hψ, ?_⟩
  · intro a
    induction a using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | single i z =>
      rw [hψ, map_zsmul, lift_of_apply]
      simp
  · intro b i
    rw [lift_of_apply]
    simp

end Helpers_lem_tzn1_or_exact_cone
