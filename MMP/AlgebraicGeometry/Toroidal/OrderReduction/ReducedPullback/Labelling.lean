module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs

/-!
# Reduced pullbacks of labelled sequences are labelled

Let $S$ be a cobordant sequence on $W$ over $B$ (`CobordantSequence`) with a labelling $l$
(`CobordantSequence.IsLabelling`), let $g : Y \to W$ be a morphism, and let $(S', l')$ be a reduced
pullback of $(S, l)$ along $g$ (`CobordantSequence.IsReducedPullback`). Then $l'$ is a labelling
of $S'$.

The steps of $S'$ are the pullbacks of those steps of $S$ whose centre does not pull back to the
unit ideal, and each carries the label of the step of $S$ it comes from. So the labels $l'$ of $S'$
form a subsequence of the strictly decreasing family $l$, hence are strictly decreasing.

## Main results

* `CobordantSequence.IsReducedPullback.isLabelling`: a reduced pullback of a labelled cobordant
  sequence is a labelled cobordant sequence.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- Inversion of a labelling of an extended sequence: the truncation is labelled by the truncated
family, the last centre is not the unit ideal, and the last label is smaller than all others. -/
private theorem isLabelling_inv {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    (hl : S.IsLabelling l) :
    CobordantSequence.rec (motive := fun n _ _ _ _ _ _ ↦ (Fin n → Label) → Prop)
      (fun _ _ ↦ True)
      (fun {_ _ _ _ _ _} S₀ K _ _ _ _ {_} _ _ _ _ _ _ _ _ _ l ↦
        S₀.IsLabelling (Fin.init l) ∧ K ≠ ⊤ ∧ ∀ i, l (Fin.last _) < Fin.init l i) S l := by
  induction hl with
  | nil hW => trivial
  | snoc h hK μ hμ ih =>
    refine ⟨?_, hK, ?_⟩
    · rw [Fin.init_snoc]
      exact h
    · simpa [Fin.init_snoc] using hμ

/-- **Reduced pullbacks of labelled sequences are labelled.** If `(S', l')` is a reduced pullback
of `(S, l)` along `g : Y ⟶ W` and `l` is a labelling of `S`, then `l'` is a labelling of `S'`. -/
@[mmp "lem_tzn1_al_maximal_order_value_pullback_labelling"]
public theorem CobordantSequence.IsReducedPullback.isLabelling {k : Type u} [Field k]
    {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'}
    {fY : Y ⟶ B'} {DY : Y.IdealSheafData} {g : Y ⟶ W}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB'))}
    {t : Fin m → Γ(Z, ⊤)} {S' : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X} (H : IsReducedPullback g S l S' l' h)
    (hl : S.IsLabelling l) :
    S'.IsLabelling l' := by
  suffices key : S.IsLabelling l → S'.IsLabelling l' ∧ ∀ j, ∃ i, l' j = l i from (key hl).1
  clear hl
  induction H with
  | nil hW hY => exact fun _ ↦ ⟨.nil hY, fun j ↦ j.elim0⟩
  | keep H hne μ h' hcomp happ ih =>
    intro hl
    have hinv := isLabelling_inv hl
    simp only [Fin.init_snoc, Fin.snoc_last] at hinv
    obtain ⟨hl₀, -, hμ⟩ := hinv
    obtain ⟨ih₁, ih₂⟩ := ih hl₀
    refine ⟨.snoc ih₁ hne μ fun j ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨i, hi⟩ := ih₂ j
      rw [hi]
      exact hμ i
    · induction j using Fin.lastCases with
      | last => exact ⟨Fin.last _, by simp⟩
      | cast j =>
        obtain ⟨i, hi⟩ := ih₂ j
        exact ⟨i.castSucc, by simp [hi]⟩
  | delete H heq μ h' hcomp happ ih =>
    intro hl
    have hinv := isLabelling_inv hl
    simp only [Fin.init_snoc, Fin.snoc_last] at hinv
    obtain ⟨hl₀, -, -⟩ := hinv
    obtain ⟨ih₁, ih₂⟩ := ih hl₀
    refine ⟨ih₁, fun j ↦ ?_⟩
    obtain ⟨i, hi⟩ := ih₂ j
    exact ⟨i.castSucc, by simp [hi]⟩

end MMP

end
