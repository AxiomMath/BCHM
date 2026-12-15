module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.MainComponent

/-!
# Independence of the main component from the choice of centre

Let `f : X ⟶ B` be a dominant morphism from an irreducible scheme, `π : B' ⟶ B` a morphism
and `Z ⊆ Z' ⊊ B` closed subsets such that `π` is an isomorphism over `B ∖ Z`. Then the main
components of `X ×_B B'` with respect to `Z` and to `Z'` coincide. Indeed, the preimage of
`B ∖ Z` in `X ×_B B'` is isomorphic to `f⁻¹(B ∖ Z)`, an irreducible open of `X`, and the
preimage of `B ∖ Z'` is a nonempty open subset of it (nonempty since `f` is dominant and
`B ∖ Z'` is a nonempty open), hence dense in it; so the two closures agree.

## Main results

* `mainComponent_eq_of_le`: `mainComponent f π Z = mainComponent f π Z'`.

## Implementation notes

Abramovich and Karu assume `X`, `B` and `B'` are varieties. Only the irreducibility of `X` is
used, so the statement assumes `IrreducibleSpace X` and no variety structure. That `π` is an
isomorphism over `B ∖ Z` is expressed as `IsIso (π ∣_ Z.compl)`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP

private lemma preimage_compl_subset_closure {X B B' : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ B) [IsDominant f] (π : B' ⟶ B) {Z Z' : TopologicalSpace.Closeds B}
    (hZ' : Z' ≠ ⊤) [IsIso (π ∣_ Z.compl)] :
    SetLike.coe ((pullback.fst f π ≫ f) ⁻¹ᵁ Z.compl) ⊆
      closure (SetLike.coe ((pullback.fst f π ≫ f) ⁻¹ᵁ Z'.compl)) := by
  set V : (pullback f π).Opens := (pullback.fst f π ≫ f) ⁻¹ᵁ Z.compl with hV
  have hH : IsPullback (pullback.fst f π) (pullback.snd f π) f π := IsPullback.of_hasPullback f π
  have hc : ∀ x, f (pullback.fst f π x) = π (pullback.snd f π x) := fun x => by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  have hUY : V = (pullback.fst f π) ⁻¹ᵁ (f ⁻¹ᵁ Z.compl) ⊓
      (pullback.snd f π) ⁻¹ᵁ (π ⁻¹ᵁ Z.compl) := by
    ext x
    simp [hV, hc x]
  have hP := Scheme.Hom.isPullback_resLE hH (US := Z.compl) (UT := π ⁻¹ᵁ Z.compl)
    (UX := f ⁻¹ᵁ Z.compl) le_rfl le_rfl hUY
  have hiso : IsIso (π.resLE Z.compl (π ⁻¹ᵁ Z.compl) le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    infer_instance
  have hfst := hP.isIso_fst_of_isIso
  have hcomp := Scheme.Hom.resLE_comp_ι (pullback.fst f π) (U := f ⁻¹ᵁ Z.compl) (V := V)
    (by rw [hUY]; exact inf_le_left)
  have hopen : IsOpenMap (V.ι ≫ pullback.fst f π) := by
    rw [← hcomp]
    exact (Scheme.Hom.isOpenEmbedding _).isOpenMap
  have hne : (SetLike.coe (f ⁻¹ᵁ Z'.compl)).Nonempty := by
    have hd : DenseRange f := (inferInstance : IsDominant f).denseRange
    have : (Z'.compl : Set B).Nonempty := by
      by_contra h
      apply hZ'
      rw [eq_top_iff]
      intro x _
      by_contra hx
      exact h ⟨x, hx⟩
    obtain ⟨x, hx⟩ := hd.exists_mem_open Z'.compl.isOpen this
    exact ⟨x, hx⟩
  have hdense : Dense (SetLike.coe (f ⁻¹ᵁ Z'.compl)) := (f ⁻¹ᵁ Z'.compl).isOpen.dense hne
  intro v hv
  rw [mem_closure_iff]
  intro o ho hvo
  have hW : IsOpen (V.ι ⁻¹' o) := ho.preimage V.ι.continuous
  have himg := hopen _ hW
  obtain ⟨x, hx, hxo⟩ := hdense.exists_mem_open himg ⟨_, ⟨⟨v, hv⟩, hvo, rfl⟩⟩
  obtain ⟨w, hw, rfl⟩ := hxo
  exact ⟨w.1, hw, hx⟩

/-- **The main component does not depend on the centre.** If `f : X ⟶ B` is dominant with `X`
irreducible, `π : B' ⟶ B` is an isomorphism over `B ∖ Z`, and `Z ≤ Z'` with `Z' ≠ B`, then the
main components of `X ×_B B'` with respect to `Z` and `Z'` are equal. -/
@[mmp "lem_tsr_ak_main_component_independent"]
public theorem mainComponent_eq_of_le {X B B' : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ B) [IsDominant f] (π : B' ⟶ B) {Z Z' : TopologicalSpace.Closeds B}
    (hZZ' : Z ≤ Z') (hZ' : Z' ≠ ⊤) [IsIso (π ∣_ Z.compl)] :
    mainComponent f π Z = mainComponent f π Z' := by
  have hsub : SetLike.coe ((pullback.fst f π ≫ f) ⁻¹ᵁ Z'.compl) ⊆
      SetLike.coe ((pullback.fst f π ≫ f) ⁻¹ᵁ Z.compl) := by
    intro x hx
    exact fun h => hx (hZZ' h)
  have h1 := preimage_compl_subset_closure f π (Z := Z) hZ'
  have h2 : closure (SetLike.coe ((pullback.fst f π ≫ f) ⁻¹ᵁ Z.compl)) =
      closure (SetLike.coe ((pullback.fst f π ≫ f) ⁻¹ᵁ Z'.compl)) :=
    le_antisymm (closure_minimal h1 isClosed_closure) (closure_mono hsub)
  unfold mainComponent
  congr 1
  exact TopologicalSpace.Closeds.ext (by simpa using h2)

end MMP

end
