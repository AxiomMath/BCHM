module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.AdmissibleTestPullback
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.SupportTestPullback
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.OrderReduction

/-!
# Order reductions pull back along test morphisms

Let `σ : W_n → ⋯ → W_0 = W` be an order reduction (`MarkedIdeal.IsOrderReduction`) of a marked
ideal `(ℐ, a)` on the log smooth `B`-scheme `(W, D_W, f)`, and let `g : W̃ ⟶ W` be a test morphism
(`IsTestMorphism`), `W̃` lying over the base `(B̃, D_{B̃})`. The pulled-back sequence `g^*σ` on
`W̃` (the fibre products `W_i ×_W W̃` if `g` is smooth, the base changes of the `W_i` if `g` is the
projection of a base change) is an order reduction of `(g^*ℐ, a)`.

Indeed `g^*σ` is `(g^*ℐ, a)`-admissible with last running ideal `g_n^*ℐ_n`
(`CobordantSequence.IsAdmissible.exists_pullback_of_isTestMorphism`), where `g_n` is the projection
of the last stages; `g_n` is again a test morphism, so
`supp(g_n^*ℐ_n, a) = g_n⁻¹(supp(ℐ_n, a)) = ∅` (`IsTestMorphism.logSupport_comap`).

## Main results

* `MarkedIdeal.IsOrderReduction.exists_pullback_of_isTestMorphism`: for a test morphism `g`, the
  pulled-back sequence `g^*σ` of an order reduction `σ` of `(ℐ, a)` is an order reduction of
  `(g^*ℐ, a)`.

## Implementation notes

* The pulled-back sequence is described as in
  `CobordantSequence.IsAdmissible.exists_pullback_of_isTestMorphism`, through its last stage: a
  scheme `W̃_n` with a test morphism `g_n : W̃_n ⟶ W_n` of the same kind as `g`, equivariant for
  the actions of `T_n`, and a cobordant sequence on `W̃` ending at `W̃_n` with exceptional
  coordinates `g_n^* s_i`.
* The pulled-back marked ideal `(g^*ℐ, a)` is `⟨𝔞.I.comap g, 𝔞.m⟩`.
* The base field is algebraically closed of characteristic `0`, as for the pullback of admissible
  sequences and of supports.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The running ideal of an admissible sequence is its transform. -/
private theorem eq_transform_of_isAdmissible_aux {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {I : W.IdealSheafData} {a : ℕ}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {σ : CobordantSequence sB DB f DW n X fX DX act s}
    {ℐ' : X.IdealSheafData} (h : σ.IsAdmissible I a ℐ') : ℐ' = σ.transform I a := by
  induction h with
  | nil hW => rfl
  | @snoc n X fX DX act s₀ S K d hK cK cW X' σ' s' act' hcb sc ss hX' hact' ℐn hS hadm ih =>
    rw [ih]
    rfl

/-- The last scheme of a cobordant sequence is log smooth. -/
private theorem seq_isLogSmoothOver_aux {k : Type u} [Field k] {B W : Scheme.{u}}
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

/-- **Order reductions pull back along test morphisms.** Let `S` be a cobordant sequence of
length `n` on `(W, D_W, f)` over an algebraically closed field of characteristic `0`, ending at
`W_n = X` with the action `act` of `T_n` and exceptional coordinates `s`, which is an order
reduction of the marked ideal `𝔞 = (ℐ, a)` on `W`. Let `g : W' ⟶ W` be a test morphism, `W'` lying
over `(B', D_{B'})` with structure morphism `f'` and boundary `D_{W'}`. Then there are a scheme
`X'` over `B'` and a test morphism `g_X : X' ⟶ X` of the same kind, equivariant for an action
`act'` of `T_n` on `X'`, and a cobordant sequence on `(W', D_{W'}, f')` ending at `X'` with action
`act'` and exceptional coordinates `g_X^* s`, which is an order reduction of `(g^*ℐ, a)`. -/
@[mmp "lem_tzn1_mk_functorial_order_reduction"]
public theorem MarkedIdeal.IsOrderReduction.exists_pullback_of_isTestMorphism {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {𝔞 : MarkedIdeal W} (h : 𝔞.IsOrderReduction S)
    {B' W' : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {f' : W' ⟶ B'}
    {DW' : W'.IdealSheafData} {g : W' ⟶ W}
    (hg : IsTestMorphism sB DB f DW sB' DB' f' DW' g) :
    ∃ (X' : Scheme.{u}) (gX : X' ⟶ X) (fX' : X' ⟶ B') (DX' : X'.IdealSheafData)
      (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fX' ≫ sB'))),
      IsTestMorphism sB DB fX DX sB' DB' fX' DX' gX ∧
      (∃ γ : Over.mk (fX' ≫ sB') ⟶ Over.mk (fX ≫ sB),
        γ.left = gX ∧ act'.smul ≫ γ = (_ ◁ γ) ≫ act.smul) ∧
      ∃ S' : CobordantSequence sB' DB' f' DW' n X' fX' DX' act' (fun j ↦ gX.appTop (s j)),
        MarkedIdeal.IsOrderReduction ⟨𝔞.I.comap g, 𝔞.m⟩ S' := by
  obtain ⟨⟨ℐ', hadm⟩, hsupp⟩ := h
  obtain ⟨X', gX, fX', DX', act', hgX, hγ, S', hS'⟩ := hadm.exists_pullback_of_isTestMorphism hg
  refine ⟨X', gX, fX', DX', act', hgX, hγ, S', ⟨_, hS'⟩, ?_⟩
  have e1 : ℐ' = S.transform 𝔞.I 𝔞.m := eq_transform_of_isAdmissible_aux hadm
  have e2 : ℐ'.comap gX = S'.transform (𝔞.I.comap g) 𝔞.m :=
    eq_transform_of_isAdmissible_aux hS'
  have hX := seq_isLogSmoothOver_aux S
  have hsupp' : MarkedIdeal.logSupport fX DX ⟨ℐ', 𝔞.m⟩ = ∅ := by
    rw [e1]; exact hsupp
  have key := IsTestMorphism.logSupport_comap hgX hX ⟨ℐ', 𝔞.m⟩
  rw [hsupp', Set.preimage_empty] at key
  have : (MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ S') = ⟨ℐ'.comap gX, 𝔞.m⟩ := by
    show (⟨S'.transform (𝔞.I.comap g) 𝔞.m, 𝔞.m⟩ : MarkedIdeal X') = _
    rw [← e2]
  rw [this]
  exact key

end MMP

end
