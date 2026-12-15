module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Transform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.AdmissibleSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SmoothPullback

/-!
# Transforms along cobordant sequences pull back along smooth morphisms

The transform of an ideal along a cobordant sequence is compatible with pullback along a smooth
morphism.

Let `W_n → ⋯ → W_0 = W` be a cobordant sequence on the log smooth `B`-scheme `(W, D_W, f)` which
is `a`-admissible for an ideal sheaf `ℐ ⊆ 𝒪_W`, and let `g : W♮ ⟶ W` be smooth. The fibre products
`W_i♮ = W_i ×_W W♮` form a cobordant sequence on `(W♮, g⁻¹(D_W)_red, g ≫ f)`, which is
`a`-admissible for `ℐ 𝒪_{W♮}`. The transform `CobordantSequence.transform` of `(ℐ 𝒪_{W♮}, a)` along
the sequence `W_n♮ → ⋯ → W_0♮ = W♮` is the inverse image `ℐ_n 𝒪_{W_n♮}` of the transform `ℐ_n` of
`(ℐ, a)` along `W_n → ⋯ → W_0`.

## Main results

* `CobordantSequence.IsAdmissible.exists_pullback_of_smooth_transform_eq`: the pullback of an
  `a`-admissible cobordant sequence along a smooth morphism is `a`-admissible for `ℐ 𝒪_{W♮}`, and
  the transform of `(ℐ 𝒪_{W♮}, a)` along it is `ℐ_n 𝒪_{W_n♮}`.

## Implementation notes

* The pulled-back sequence is described through its last stage: a fibre product `Y = W_n ×_W W♮`
  (a pullback square `CategoryTheory.IsPullback`), the action of the torus `𝔾_m^n` on the first
  factor, and a cobordant sequence on `W♮` ending at `Y` whose boundary, structure morphism and
  exceptional coordinates are the pullbacks of those of `W_n` along the projection `Y ⟶ W_n`.
* Admissibility is the predicate `CobordantSequence.IsAdmissible`, which also records the running
  ideal `ℐ'` on `W_n`. Accordingly `exists_pullback_of_smooth_transform_eq` asserts both that the
  pulled-back sequence is admissible with running ideal `ℐ' 𝒪_Y` and that the two transforms agree.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The running ideal of an admissible sequence is its transform. -/
private theorem eq_transform_of_isAdmissible {k : Type u} [Field k] {B W : Scheme.{u}}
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

/-- **Transforms pull back along smooth morphisms.** Let `S` be a cobordant sequence of length `n`
on `(W, D_W, f)`, ending at `W_n = X` with the action `act` of `T_n` and exceptional
coordinates `s`, which is `a`-admissible for `ℐ` with running ideal `ℐ'`, and let `π : X ⟶ W` be
the composite of its blow-ups. If `g : W♮ ⟶ W` is smooth, there is a fibre product
`Y = X ×_W W♮` (projections `g_n : Y ⟶ X`, `π♮ : Y ⟶ W♮`), with `T_n` acting on the first factor,
and a cobordant sequence `S₁` on `(W♮, g⁻¹(D_W)_red, g ≫ f)` ending at `Y`, with boundary
`g_n⁻¹(D_X)_red`, structure morphism `g_n ≫ f_X` and exceptional coordinates `g_n^* s`, which is
`a`-admissible for `ℐ 𝒪_{W♮}` and along which the transform of `(ℐ 𝒪_{W♮}, a)` is
`ℐ_n 𝒪_Y`, the inverse image of the transform `ℐ_n` of `(ℐ, a)` along `S`. -/
@[mmp "lem_tzn1_cb_sequence_transform_pullback"]
public theorem CobordantSequence.IsAdmissible.exists_pullback_of_smooth_transform_eq
    {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {ℐ : W.IdealSheafData} {a : ℕ} {ℐ' : X.IdealSheafData} (h : S.IsAdmissible ℐ a ℐ')
    {W₁ : Scheme.{u}} (g : W₁ ⟶ W) [Smooth g] :
    let π : X ⟶ W := CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S
    ∃ (Y : Scheme.{u}) (gY : Y ⟶ X) (π₁ : Y ⟶ W₁)
      (act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk ((gY ≫ fX) ≫ sB))),
      IsPullback gY π₁ π g ∧
      act₁.smul.left ≫ gY = (_ ◁ Over.homMk gY ≫ act.smul).left ∧
      act₁.smul.left ≫ π₁ = (snd _ (Over.mk ((gY ≫ fX) ≫ sB))).left ≫ π₁ ∧
      ∃ S₁ : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical n Y (gY ≫ fX)
          (DX.comap gY).radical act₁ (fun j ↦ gY.appTop (s j)),
        S₁.IsAdmissible (ℐ.comap g) a (ℐ'.comap gY) ∧
        S₁.transform (ℐ.comap g) a = (S.transform ℐ a).comap gY := by
  intro π
  obtain ⟨Y, gY, π₁, act₁, hpb, h1, h2, S₁, hS₁⟩ := h.exists_pullback_of_smooth g
  refine ⟨Y, gY, π₁, act₁, hpb, h1, h2, S₁, hS₁, ?_⟩
  rw [← eq_transform_of_isAdmissible h, ← eq_transform_of_isAdmissible hS₁]

end MMP

end
