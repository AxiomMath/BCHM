module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Defs
public import MMP.AlgebraicGeometry.Resolution.BlowupSequence.FlatPullback

/-!
# Resolution functors commute with smooth base change

Let `𝓑𝓡` be a resolution functor over a field `k` and `h : Y → X` a smooth morphism of relative
dimension `d` between disjoint unions of varieties over `k`. Write `Π_X : X' → X` and
`Π_Y : Y' → Y` for the composites of the blow-up sequences `𝓑𝓡(X)` and `𝓑𝓡(Y)`. Then `Y'` is
the fibre product `X' ×_X Y`: there is an isomorphism `α : Y' ≅ X' ×_X Y` with
`pr_Y ∘ α = Π_Y`.

The isomorphism holds because `𝓑𝓡(Y) = (h^*𝓑𝓡(X))^red`; deleting a blow-up with empty centre
does not change the schemes up to isomorphism over the base, and blowing up commutes with the flat
base change `h`, so the pull-back sequence `h^*𝓑𝓡(X)` ends with `X' ×_X Y`.

## Main results

* `ResolutionFunctor.exists_iso_pullback_toBase`: `Y' ≅ X' ×_X Y` over `Y`.

## Implementation notes

Kollár's *Lectures on resolution of singularities*, Thm. 3.36, works over `ℂ`; here the base is
an arbitrary field `k`. A `k`-scheme structure on `Y` is the composite `h ≫ s_X`, as in
`ResolutionFunctor`, and "smooth with `Ω_{Y/X}` locally free of rank `d`" is
`AlgebraicGeometry.SmoothOfRelativeDimension d h`.

## References

* [J. Kollár, *Lectures on resolution of singularities*, Thm. 3.36]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Resolution

/-- Pasting a cartesian square under a fibre product. -/
private theorem exists_iso_pullback_comp_of_isPullback {A B C W P : Scheme.{u}} (t : A ⟶ B)
    (π : B ⟶ C) (c : P ⟶ B) (e : P ⟶ W) (f : W ⟶ C) (hsq : IsPullback c e π f) :
    ∃ β : Limits.pullback t c ≅ Limits.pullback (t ≫ π) f,
      β.hom ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ ≫ e := by
  have h2 : IsPullback (Limits.pullback.fst t c) (Limits.pullback.snd t c ≫ e) (t ≫ π) f :=
    ((IsPullback.of_hasPullback t c).flip.paste_horiz hsq.flip).flip
  exact ⟨h2.isoPullback, h2.isoPullback_hom_snd⟩

/-- If the inverse image of `Z` along `k` is empty, `Y ⟶ B_ZX` is a base change of `k`. -/
private theorem isPullback_blowUpLift_of_comap_eq_top {Y W : Scheme.{u}} (Z : Y.IdealSheafData)
    (k : W ⟶ Y) (hZ : Z.comap k = ⊤) :
    IsPullback (blowUpLift Z k (ClosedBlowupSequence.isCartierOver_of_comap_eq_top k Z hZ))
      (𝟙 W) (blowUpToBase Z) k := by
  have hc := ClosedBlowupSequence.isCartierOver_of_comap_eq_top k Z hZ
  refine IsPullback.of_isLimit' ⟨by simpa using blowUpLift_comp Z k hc⟩ ?_
  refine Limits.PullbackCone.IsLimit.mk _ (fun s => s.snd) (fun s => ?_) (fun s => by simp)
    (fun s m h1 h2 => by simpa using h2)
  have hc' := ClosedBlowupSequence.isCartierOver_of_comap_eq_top (s.snd ≫ k) Z (by
    rw [Scheme.IdealSheafData.comap_comp, hZ, Scheme.IdealSheafData.comap_top])
  exact ((blowUpLift_unique Z _ hc' s.fst (by simpa using s.condition)).trans
    (blowUpLift_unique Z _ hc' (s.snd ≫ blowUpLift Z k hc) (by simp [blowUpLift_comp])).symm).symm

/-- Deleting the empty blow-ups from the pull-back along a flat morphism `k : W ⟶ Y` of a
blow-up sequence `C` starting with `Y` gives a sequence whose last scheme is `C_r ×_Y W` over
`W`. -/
private theorem exists_iso_pullback_pullbackReduced {Y : Scheme.{u}} (C : ClosedBlowupSequence Y) :
    ∀ {W : Scheme.{u}} (k : W ⟶ Y) [Flat k],
      ∃ α : (C.pullbackReduced k).target ≅ Limits.pullback C.toBase k,
        α.hom ≫ Limits.pullback.snd _ _ = (C.pullbackReduced k).toBase := by
  induction C with
  | nil Y =>
    intro W k _
    haveI : IsIso (Limits.pullback.snd (𝟙 Y) k) := Limits.pullback_snd_iso_of_left_iso _ _
    refine ⟨(asIso (Limits.pullback.snd (𝟙 Y) k)).symm, ?_⟩
    exact (asIso (Limits.pullback.snd (𝟙 Y) k)).inv_hom_id
  | @cons Y Z C ih =>
    intro W k _
    by_cases hZ : Z.comap k = ⊤
    · have hsq := isPullback_blowUpLift_of_comap_eq_top Z k hZ
      haveI : Flat (blowUpLift Z k (ClosedBlowupSequence.isCartierOver_of_comap_eq_top k Z hZ)) :=
        MorphismProperty.of_isPullback (P := @Flat) hsq.flip ‹_›
      obtain ⟨α, hα⟩ := ih
        (blowUpLift Z k (ClosedBlowupSequence.isCartierOver_of_comap_eq_top k Z hZ))
      obtain ⟨β, hβ⟩ := exists_iso_pullback_comp_of_isPullback C.toBase (blowUpToBase Z) _ (𝟙 W)
        k hsq
      rw [ClosedBlowupSequence.pullbackReduced, dif_pos hZ]
      change ∃ γ : (C.pullbackReduced
          (blowUpLift Z k (ClosedBlowupSequence.isCartierOver_of_comap_eq_top k Z hZ))).target ≅
          Limits.pullback (C.toBase ≫ blowUpToBase Z) k,
        γ.hom ≫ Limits.pullback.snd _ _ = (C.pullbackReduced
          (blowUpLift Z k (ClosedBlowupSequence.isCartierOver_of_comap_eq_top k Z hZ))).toBase
      exact ⟨α ≪≫ β, by simp [hα, hβ]⟩
    · have hsq := (Kollar.isPullback_canonicalLift_of_flat k Z).flip
      haveI := Kollar.flat_canonicalLift k Z
      obtain ⟨α, hα⟩ := ih (canonicalLift k Z)
      obtain ⟨β, hβ⟩ := exists_iso_pullback_comp_of_isPullback C.toBase (blowUpToBase Z) _
        (blowUpToBase (Z.comap k)) k hsq
      rw [ClosedBlowupSequence.pullbackReduced, dif_neg hZ]
      change ∃ γ : (C.pullbackReduced (canonicalLift k Z)).target ≅
          Limits.pullback (C.toBase ≫ blowUpToBase Z) k,
        γ.hom ≫ Limits.pullback.snd _ _ =
          (C.pullbackReduced (canonicalLift k Z)).toBase ≫ blowUpToBase (Z.comap k)
      exact ⟨α ≪≫ β, by
        rw [Iso.trans_hom, Category.assoc, hβ, ← Category.assoc, hα]⟩

/-- **Resolution functors commute with smooth base change.** Let `𝓑𝓡` be a resolution functor
over `k` and `h : Y → X` a smooth morphism of relative dimension `d` between disjoint unions of
varieties over `k`. Then the last scheme `Y'` of `𝓑𝓡(Y)` is isomorphic to `X' ×_X Y`, with `X'`
the last scheme of `𝓑𝓡(X)`, by an isomorphism `α` with `pr_Y ∘ α = Π_Y`. -/
@[mmp "lem_tsr_res2_br_base_change"]
public theorem ResolutionFunctor.exists_iso_pullback_toBase {k : Type u} [Field k]
    (BR : ResolutionFunctor k) {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    (hX : IsDisjointUnionOfVarieties sX) (h : Y ⟶ X) (d : ℕ) [SmoothOfRelativeDimension d h]
    (hY : IsDisjointUnionOfVarieties (h ≫ sX)) :
    ∃ α : (BR.toFun (h ≫ sX) hY).target ≅ Limits.pullback (BR.toFun sX hX).toBase h,
      α.hom ≫ Limits.pullback.snd _ _ = (BR.toFun (h ≫ sX) hY).toBase := by
  haveI : Smooth h := SmoothOfRelativeDimension.smooth d h
  rw [BR.toFun_eq_reduction_pullback sX hX h d hY]
  obtain ⟨α, hα⟩ : ∃ α : ((BR.toFun sX hX).pullback h).reduction.target ≅
      Limits.pullback ((BR.toFun sX hX).pullback h).toBase (𝟙 Y),
      α.hom ≫ Limits.pullback.snd _ _ = ((BR.toFun sX hX).pullback h).reduction.toBase :=
    exists_iso_pullback_pullbackReduced ((BR.toFun sX hX).pullback h) (𝟙 Y)
  have hP := (Kollar.isPullback_pullback_toBase_of_flat (BR.toFun sX hX) h).flip
  haveI : IsIso (Limits.pullback.fst ((BR.toFun sX hX).pullback h).toBase (𝟙 Y)) :=
    Limits.pullback_fst_iso_of_right_iso _ _
  refine ⟨α ≪≫ asIso (Limits.pullback.fst _ _) ≪≫ hP.isoPullback, ?_⟩
  simp only [Iso.trans_hom, asIso_hom, Category.assoc, hP.isoPullback_hom_snd]
  rw [Limits.pullback.condition, Category.comp_id, hα]

end MMP.Resolution
