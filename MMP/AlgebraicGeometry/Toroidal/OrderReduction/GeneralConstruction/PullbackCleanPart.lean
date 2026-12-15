module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Saturation.CleanPart
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.MonomialSaturation
public import MMP.AlgebraicGeometry.Resolution.DivisorTupleRestrictionLift

/-!
# Clean parts along reduced pullbacks

Let `σ` be a labelled cobordant sequence of length `n` on a log smooth `B`-scheme `(W, D_W, f)`
(`CobordantSequence`, `CobordantSequence.IsLabelling`) with last stage `(W_n, T_n)`, let
`g : Y ⟶ W` be a test morphism (`IsTestMorphism`), and let `Y^{(n)}` and `h_n : Y^{(n)} ⟶ W_n` be
the last stage and last morphism of a reduced pullback `g^*σ` of `σ` along `g`
(`CobordantSequence.IsReducedPullback`). If `L` is a `T_n`-stable balanced ideal on `W_n`
(`IsBalanced`) whose pullback `h_n^*L` is balanced, then the clean part commutes with the pullback:
`(h_n^*L)^cln = h_n^*(L^cln)` (`cleanPart`).

The monomial saturations agree, `ℳ(h_n^*L) = h_n^*ℳ(L)`, since `h_n^*L` is logarithmically clean
(`CobordantSequence.IsReducedPullback.monomialSaturation_comap`). As `ℳ(L)` is invertible with
`L = ℳ(L) · L^cln`, and extension of ideals along `h_n` commutes with products and preserves
invertibility, `h_n^*L = ℳ(h_n^*L) · h_n^*(L^cln)` with `ℳ(h_n^*L)` invertible, and cancelling
gives the claim.

## Main results

* `CobordantSequence.IsReducedPullback.cleanPart_comap`: `(h_n^*L)^cln = h_n^*(L^cln)` for a
  `T_n`-stable balanced `L` with `h_n^*L` balanced.

## Implementation notes

* The pullback `h^*L = L 𝒪_{Y^{(n)}}` is `AlgebraicGeometry.Scheme.IdealSheafData.comap L h`.
* `T_n`-stability of `L` is the equation `L.comap act = L.comap pr` on `T_n × W_n`, with `act` the
  action `ModObj.smul` of the last stage and `pr` the projection
  `CartesianMonoidalCategory.snd`.
* The stage `Y^{(n)}` carries the boundary and structure morphism of the last stage of the
  reduced pullback `g^*σ`; its clean part is taken with respect to them.
* Abramovich–Temkin–Włodarczyk work over `ℂ`; here the base field is an algebraically closed
  field of characteristic zero, as in
  `CobordantSequence.IsReducedPullback.monomialSaturation_comap`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- An ideal sheaf is contained in its monomial saturation. -/
private theorem le_monomialSaturation_cpc {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : W ⟶ B} {DW : W.IdealSheafData} (I : W.IdealSheafData) :
    I ≤ monomialSaturation sB f DW I :=
  le_sInf fun _ hJ V g hg => hJ V [] (fun _ h => by cases h) g hg

/-- **Clean parts along reduced pullbacks.** Let `(S, l)` be a labelled cobordant sequence of
length `n` on the log smooth `B`-scheme `(W, D_W, f)`, with last stage `X = W_n` and torus action
`act`, let `g : Y ⟶ W` be a test morphism, and let `(S', l')` be a reduced pullback of `(S, l)`
along `g`, with last stage `Z = Y^{(n)}` and last morphism `h = h_n : Z ⟶ X`. If `L` is a
`T_n`-stable balanced ideal on `X` such that `h^*L` is balanced, then `(h^*L)^cln = h^*(L^cln)`. -/
@[mmp "lem_tzn1_al_general_blocks_pullback_clean_part"]
public theorem CobordantSequence.IsReducedPullback.cleanPart_comap {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)}
    {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData} {g : Y ⟶ W}
    (hW : IsLogSmoothOver sB DB f DW) (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (hl : S.IsLabelling l)
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB'))}
    {t : Fin m → Γ(Z, ⊤)} {S' : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X} (hpb : IsReducedPullback g S l S' l' h)
    {L : X.IdealSheafData}
    (hL : L.comap act.smul.left = L.comap (snd _ (Over.mk (fX ≫ sB))).left)
    (hbal : IsBalanced sB DB fX DX L) (hbal' : IsBalanced sB' DB' fZ DZ (L.comap h)) :
    cleanPart sB' fZ DZ (L.comap h) = (cleanPart sB fX DX L).comap h := by
  have hM := hpb.monomialSaturation_comap hW hg hl hL hbal hbal'.1
  have hmul := Resolution.Internal.TupleRestrictionLift.mul_idealColon_eq
    (monomialSaturation sB fX DX L) L hbal.2.2 (le_monomialSaturation_cpc L)
  have key : (monomialSaturation sB fX DX L).comap h * (cleanPart sB fX DX L).comap h =
      L.comap h := by
    rw [← Stacks.IdealSheaf.comap_mul]
    exact congrArg (fun J => J.comap h) hmul
  have hNc : Stacks.Divisors.IsEffectiveCartierDivisor
      ((monomialSaturation sB fX DX L).comap h) := by
    rw [← hM]
    exact hbal'.2.2
  show Resolution.idealColon (L.comap h) (monomialSaturation sB' fZ DZ (L.comap h)) = _
  rw [hM, ← key]
  exact Resolution.Internal.TupleRestrictionLift.idealColon_mul_cancel _ _ hNc

end MMP

end
