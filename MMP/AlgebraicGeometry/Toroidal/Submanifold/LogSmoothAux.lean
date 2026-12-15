module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_submanifold_log_smooth`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_submanifold_log_smooth` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_submanifold_log_smooth

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




/-- If the stalk-level pullback of a section `s` along `φ` has the germ of `b` at `x`, then `φ^* s`
and `b` agree on an open neighbourhood of `x`. -/
lemma exists_open_appLE_eq {X W : Scheme.{u}} (φ : X ⟶ W) (U : W.Opens) (x : X)
    (w : W) (hx : φ.base x = w) (hw : w ∈ U) (s : Γ(W, U)) (b : Γ(X, ⊤))
    (h : (φ.stalkMap x).hom ((W.presheaf.stalkCongr (.of_eq hx)).inv.hom
        (W.presheaf.germ U w hw s)) = X.presheaf.germ ⊤ x trivial b) :
    ∃ (N : X.Opens) (_ : x ∈ N) (hN : N ≤ φ ⁻¹ᵁ U),
      φ.appLE U N hN s = X.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op b := by
  subst hx
  have h1 : (W.presheaf.stalkCongr (.of_eq rfl)).inv.hom (W.presheaf.germ U (φ.base x) hw s) =
      W.presheaf.germ U (φ.base x) hw s := by
    simp [TopCat.Presheaf.stalkCongr]
  rw [h1] at h
  have h2 : (φ.stalkMap x).hom (W.presheaf.germ U (φ.base x) hw s) =
      X.presheaf.germ (φ ⁻¹ᵁ U) x hw (φ.app U s) := by
    have := congrArg (fun t => t.hom s) (Scheme.Hom.germ_stalkMap φ U x hw)
    simpa using this
  rw [h2] at h
  obtain ⟨N, hxN, iU, iV, hN⟩ := TopCat.Presheaf.germ_eq X.presheaf x hw
    (show x ∈ (⊤ : X.Opens) from trivial) _ _ h
  refine ⟨N, hxN, leOfHom iU, ?_⟩
  have e1 : iV = homOfLE (le_top : N ≤ ⊤) := Subsingleton.elim _ _
  have e2 : iU = homOfLE (leOfHom iU) := Subsingleton.elim _ _
  rw [Scheme.Hom.appLE]
  simp only [CommRingCat.comp_apply]
  rw [e1, e2] at hN
  exact hN


lemma appLE_top_top_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (b : Γ(Y, ⊤))
    (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) : (f.appLE ⊤ ⊤ e).hom b = f.appTop.hom b := by
  have h1 : X.presheaf.map (homOfLE e).op = 𝟙 _ := by
    have : (homOfLE e).op = 𝟙 (Opposite.op (⊤ : X.Opens)) := rfl
    rw [this]; exact X.presheaf.map_id _
  rw [Scheme.Hom.appLE, h1]
  rfl


end Helpers_lem_tzn1_submanifold_log_smooth
