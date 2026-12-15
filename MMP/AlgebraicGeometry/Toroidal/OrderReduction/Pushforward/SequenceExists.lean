module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Sequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequenceStep
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequenceLabelled

/-!
# Pushforwards of cobordant sequences exist

Let `(W, D_W, f)` be a log smooth `B`-scheme over a field of characteristic zero and `H ⊆ W` a
`B`-submanifold of codimension `1` (`IsSubmanifoldOverBase`), with boundary `D_H = (D_W ∩ H)_red`
and structure morphism `f|_H`. Every cobordant sequence `τ` on `(H, D_H, f|_H)`, with last stage
`H_n`, has a pushforward `i_*τ`: a cobordant sequence `S` on `W`, with last stage `W_n`, together
with a closed subscheme `H'_n ⊆ W_n` and an isomorphism `H'_n ≅ H_n`, such that `S` is a
pushforward of `τ` (`CobordantSequence.IsPushforward`). Moreover, every labelling `λ` of `τ` is a
labelling of `S`, so the pushforward of a labelled cobordant sequence is a labelled cobordant
sequence.

## Main results

* `CobordantSequence.exists_isPushforward`: every cobordant sequence on a `B`-submanifold of
  codimension `1` has a pushforward, and its labellings are labellings of the pushforward.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **Pushforwards of cobordant sequences exist.** Let `H` be a `B`-submanifold of codimension `1`
of the log smooth `B`-scheme `(W, D_W, f)` over a field of characteristic zero, and `τ` a
cobordant sequence on `(H, (D_W ∩ H)_red, f|_H)` with last stage `X = H_n`. Then there are a
cobordant sequence `S` on `W` with last stage `Y = W_n`, a closed subscheme `H' ⊆ Y` and an
isomorphism `e : H' ≅ X` such that `S`, with `H'` and `e`, is a pushforward `i_*τ`; and every
labelling of `τ` is a labelling of `S`. -/
@[mmp "lem_tzn1_al_maximal_order_value_pushforward_exists"]
public theorem CobordantSequence.exists_isPushforward {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {H : W.IdealSheafData}
    (hH : IsSubmanifoldOverBase sB DB f DW H 1) {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData}
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {sX : Fin n → Γ(X, ⊤)}
    (τ : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n X fX DX
      actX sX) :
    ∃ (Y : Scheme.{u}) (fY : Y ⟶ B) (DY : Y.IdealSheafData)
      (actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fY ≫ sB)))
      (sY : Fin n → Γ(Y, ⊤)) (S : CobordantSequence sB DB f DW n Y fY DY actY sY)
      (H' : Y.IdealSheafData) (e : H'.subscheme ≅ X),
      CobordantSequence.IsPushforward H τ S H' e ∧
        ∀ l : Fin n → Label, τ.IsLabelling l → S.IsLabelling l := by
  suffices ∃ (Y : Scheme.{u}) (fY : Y ⟶ B) (DY : Y.IdealSheafData)
      (actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fY ≫ sB)))
      (sY : Fin n → Γ(Y, ⊤)) (S : CobordantSequence sB DB f DW n Y fY DY actY sY)
      (H' : Y.IdealSheafData) (e : H'.subscheme ≅ X),
      CobordantSequence.IsPushforward H τ S H' e by
    obtain ⟨Y, fY, DY, actY, sY, S, H', e, h⟩ := this
    exact ⟨Y, fY, DY, actY, sY, S, H', e, h, fun _ hl ↦ h.isLabelling hl⟩
  induction τ with
  | nil hH' =>
    exact ⟨W, f, DW, _, _, .nil hW, H, Iso.refl _, .nil hH' hW⟩
  | snoc τ KH d hKH comapKH comapJH σH sH actX' hcbH smulσH smulsH hX' hactX' ih =>
    obtain ⟨Y, fY, DY, actY, sY, S, H', e, h⟩ := ih
    obtain ⟨K', -, -, hK, comapK, comapJ, Y', σW, sW, actY', hcbW, smulσW, smulsW, hY', hactY',
      e', g, -, -, -, h'⟩ :=
      h.exists_isPushforward_snoc hH KH d hKH comapKH comapJH σH sH actX' hcbH smulσH smulsH hX'
        hactX'
    exact ⟨_, _, _, _, _, _, _, e', h'⟩

end MMP

end
