module
public import Mathlib
public import MMP.Attr

/-!
# Fibre products of smooth morphisms are smooth

Let `T ⟶ S` be a smooth morphism of schemes and let `g i : Z i ⟶ T`, for `i : Fin s`, be smooth
morphisms. Then the fibre product `Z = Z 0 ×_T ⋯ ×_T Z (s - 1)` is smooth over `S`.

## Main results

* `smooth_widePullback_base_comp`: the structure morphism `Z ⟶ S` is smooth.

## Implementation notes

* The fibre product `Z 0 ×_T ⋯ ×_T Z (s - 1)` is the wide pullback
  `CategoryTheory.Limits.widePullback T Z g`, and `Z ⟶ T` is its structure morphism
  `CategoryTheory.Limits.WidePullback.base g`.
* `T ⟶ S` is an arbitrary smooth morphism of schemes, and the only hypothesis on `Z i` is
  smoothness of `g i`. The case `s = 0` is allowed, where `Z = T`.

## References

* [The Stacks Project, Tags 01VB, 01VA]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- **Fibre products of smooth morphisms are smooth.** If `sT : T ⟶ S` is smooth and each
`g i : Z i ⟶ T` (`i : Fin s`) is smooth, then the fibre product `Z 0 ×_T ⋯ ×_T Z (s - 1)` is
smooth over `S`. -/
@[mmp "lem_msp_stacks_fibre_product_smooth"]
public theorem smooth_widePullback_base_comp {S T : Scheme.{u}} (sT : T ⟶ S) [Smooth sT]
    {s : ℕ} {Z : Fin s → Scheme.{u}} (g : ∀ i, Z i ⟶ T) [∀ i, Smooth (g i)] :
    Smooth (WidePullback.base g ≫ sT) := by
  suffices h : ∀ (s : ℕ) (Z : Fin s → Scheme.{u}) (g : ∀ i, Z i ⟶ T),
      (∀ i, Smooth (g i)) → Smooth (WidePullback.base g) by
    haveI := h s Z g inferInstance
    infer_instance
  intro s
  induction s with
  | zero =>
    intro Z g _
    haveI : IsIso (WidePullback.base g) :=
      ⟨⟨WidePullback.lift (𝟙 T) (fun i => i.elim0) (fun i => i.elim0), by
        refine WidePullback.hom_ext _ _ _ (fun i => i.elim0) ?_
        simp, by simp⟩⟩
    infer_instance
  | succ n ih =>
    intro Z g hg
    let tail : widePullback T Z g ⟶
        widePullback T (fun i : Fin n => Z i.succ) (fun i => g i.succ) :=
      WidePullback.lift (WidePullback.base g) (fun i => WidePullback.π g i.succ)
        (fun i => WidePullback.π_arrow g i.succ)
    have tail_π (i : Fin n) :
        tail ≫ WidePullback.π (fun i : Fin n => g i.succ) i = WidePullback.π g i.succ :=
      WidePullback.lift_π _ _ _ _ i
    have tail_base :
        tail ≫ WidePullback.base (fun i : Fin n => g i.succ) = WidePullback.base g :=
      WidePullback.lift_base _ _ _ _
    have hP : IsPullback (WidePullback.π g 0) tail (g 0)
        (WidePullback.base (fun i : Fin n => g i.succ)) := by
      refine IsPullback.of_isLimit
        (c := PullbackCone.mk (WidePullback.π g 0) tail (by simp [tail_base])) ?_
      refine PullbackCone.IsLimit.mk _ (fun c => WidePullback.lift (c.fst ≫ g 0)
        (Fin.cases (motive := fun j => c.pt ⟶ Z j) c.fst
          (fun i => c.snd ≫ WidePullback.π _ i)) ?_) ?_ ?_ ?_
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp [c.condition]
      · intro c; simp
      · intro c
        refine WidePullback.hom_ext _ _ _ (fun i => ?_) ?_
        · simp [tail_π]
        · rw [Category.assoc, tail_base, WidePullback.lift_base, c.condition]
      · intro c m h1 h2
        refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
        · refine Fin.cases ?_ (fun i => ?_) j
          · simpa using h1
          · simp [← h2, tail_π]
        · simp [← h1]
    haveI := ih _ _ (fun i => hg i.succ)
    haveI : Smooth tail := MorphismProperty.of_isPullback (P := @Smooth) hP (hg 0)
    rw [← tail_base]
    infer_instance

end MMP
