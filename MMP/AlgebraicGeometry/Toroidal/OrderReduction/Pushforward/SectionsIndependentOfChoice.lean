module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Sequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Stages
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.CentreSectionsAgree

/-!
# Ideals of sections of pushforwards of a centre along a submanifold

Let `k` be a field of characteristic zero, `B` a `k`-scheme with a divisor `D_B`, and `(W, D_W, f)`
a log smooth scheme over `(B, D_B)`. For an ideal sheaf `K` on a scheme, `d ∈ ℕ` and `i ∈ ℤ`, write
`J_i(K, d)` for the ideal of sections of weight `i` of `(K, d)` (`weightedSectionIdeal`).

Let `H ⊆ W` be a `B`-submanifold of codimension `1`, let `τ` be a cobordant sequence on `H`, and
let `S` be a pushforward of `τ` to `W` (`CobordantSequence.IsPushforward`), ending at a scheme `Y`
with a codimension-one submanifold `H' ⊆ Y` isomorphic to the last scheme of `τ`. Then for every
ideal sheaf `K_H` on `H'` and every `d ∈ ℕ`, any two pushforwards `(K₁, d)` and `(K₂, d)` of
`(K_H, d)` along `H'` (`IsCentrePushforward`) satisfy `J_i(K₁, d) = J_i(K₂, d)` for every `i ∈ ℤ`.

## Main results

* `CobordantSequence.IsPushforward.weightedSectionIdeal_eq`: if `S` is a pushforward of `τ`
  ending at a scheme `Y` with codimension-one submanifold `H'`, `K_H` is an ideal sheaf on `H'` and
  `d ∈ ℕ`, then any two pushforwards `(K₁, d)`, `(K₂, d)` of `(K_H, d)` along `H'` satisfy
  `J_i(K₁, d) = J_i(K₂, d)` for every `i ∈ ℤ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*](https://arxiv.org/abs/2003.03659), §4
-/

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- Every scheme of a cobordant sequence is log smooth. -/
private theorem isLogSmoothOver_of_cobordantSequence {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogSmoothOver sB DB fX DX := by
  cases S with
  | nil hW => exact hW
  | snoc _ _ _ _ _ _ _ _ _ _ _ _ hX' _ => exact hX'

/-- **Centre pushforwards have the same ideals of sections.** Let `H` be a `B`-submanifold of
codimension `1` of `(W, D_W, f)` over a field of characteristic zero, and let `S` be a pushforward
to `W` of a cobordant sequence `τ` on `H`, ending at a scheme `Y` with submanifold `H'`. Let `K_H`
be an ideal sheaf on `H'` and `d ∈ ℕ`. Then any two pushforwards `(K₁, d)`, `(K₂, d)` of `(K_H, d)`
along `H'` have the same ideals of sections `J_i(K₁, d) = J_i(K₂, d)` for every `i ∈ ℤ`; in
particular `J_d(K₁, d) = J_d(K₂, d)`. -/
@[mmp "lem_tzn1_al_pushforward_choice"]
public theorem CobordantSequence.IsPushforward.weightedSectionIdeal_eq {k : Type u} [Field k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW H : W.IdealSheafData} (hH : IsSubmanifoldOverBase sB DB f DW H 1)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {sX : Fin n → Γ(X, ⊤)}
    {τ : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n X fX DX
      actX sX}
    {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fY ≫ sB))}
    {sY : Fin n → Γ(Y, ⊤)} {S : CobordantSequence sB DB f DW n Y fY DY actY sY}
    {H' : Y.IdealSheafData} {e : H'.subscheme ≅ X} (h : IsPushforward H τ S H' e)
    {KH : H'.subscheme.IdealSheafData} {d : ℕ} {K₁ K₂ : Y.IdealSheafData}
    (h₁ : IsCentrePushforward sB DB fY DY H' KH K₁ d)
    (h₂ : IsCentrePushforward sB DB fY DY H' KH K₂ d) (i : ℤ) :
    weightedSectionIdeal K₁ d i = weightedSectionIdeal K₂ d i := by
  exact IsCentrePushforward.weightedSectionIdeal_eq (isLogSmoothOver_of_cobordantSequence S)
    (h.stage_spec hH).1 h₁ h₂ i

end MMP

end
