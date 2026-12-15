module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LiftedCoaction
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction

/-!
# Cobordant sequences

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`). A *cobordant sequence* of length
`n` on `W` consists of log smooth `B`-schemes `W_0 = W, W_1, …, W_n`, actions of the tori
`T_i = 𝔾ₘ^i` on `W_i` (`IsLogAction`, with `T_0 = 1`) and centres `J^{(i)} = K_i^{1/d_i}` on `W_i`
(`IsToroidalCentre`, `0 ≤ i < n`) such that `K_i` and all the ideals of sections `J^{(i)}_e`
(`weightedSectionIdeal`) are `T_i`-stable, and `σ_{i+1} : W_{i+1} → W_i` is the cobordant blow-up
of `W_i` along `J^{(i)}` (`IsCobordantBlowup`), with the lifted action of `T_{i+1} = T_i × 𝔾ₘ`.
The *exceptional coordinates* `s_1, …, s_n ∈ 𝒪(W_n)` are the pullbacks to `W_n` of the exceptional
coordinates of the `σ_i`.

## Main definitions

* `CobordantSequence sB D_B f D_W n X f_X D_X act s`: the cobordant sequences of length `n` on
  `(W, D_W, f)` whose last log smooth `B`-scheme is `(X, D_X, f_X)`, with `act` the action of `T_n`
  on it and `s` the family of its exceptional coordinates.

## Implementation notes

* A cobordant sequence is built from `W` by successive blow-ups, so it is an inductive family:
  `nil` is the sequence of length `0` on `W`, and `snoc S …` extends a sequence `S` of length `n`
  ending at `W_n` by a cobordant blow-up `σ : W_{n+1} ⟶ W_n`. The last scheme, its structure
  morphism, its boundary, the action of `T_n` and the exceptional coordinates are indices of the
  family, so that a sequence can be extended and is analysed by induction on its length.
* The structure morphism and the boundary of the blow-up are those of `IsCobordantBlowup`:
  `f_{n+1} = f_n ∘ σ` and `D_{W_{n+1}} = (σ⁻¹(D_{W_n}) ∪ V(s))_red`, the latter written
  `(D.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical`. That `W_{n+1}` is log
  smooth and the lifted action is an action on the log `B`-scheme `W_{n+1}` are recorded as fields
  of `snoc`.
* The tori are monoid objects of `Over (Spec k)`: `T_0` is the unit `𝟙_`, acting by
  `CategoryTheory.ModObj.instTensorUnit`, and `T_{i+1} = T_i ⊗ 𝔾ₘ` with
  `𝔾ₘ = Spec k[λ, λ⁻¹]`, so that `T_{i+1} = T_i × 𝔾ₘ` holds by definition.
* The lifted action of `T_i × 𝔾ₘ` on the blow-up (`liftedCoaction`) is the action whose coaction
  is `act*` on the sections of `𝒪_{W_i}` and sends `s` to `λ⁻¹ s`. It is recorded by these two
  properties: `σ` is equivariant for the projection `T_i × 𝔾ₘ → T_i`, and `a^*(s) = λ⁻¹ · pr^*(s)`.
  These determine the action, since `A(J) ⊆ 𝒪_{W_i}[s, s⁻¹]` and `s` is a non-zero-divisor. The
  action of `𝔾ₘ` with which `σ` is the cobordant blow-up is the restriction of the action of
  `T_i × 𝔾ₘ` along `𝔾ₘ → T_i × 𝔾ₘ`, `λ ↦ (1, λ)`.
* The exceptional coordinates of a sequence of length `n` ending at `W_n` form a family
  `Fin n → Γ(W_n, ⊤)`; extending by `σ` with exceptional coordinate `s` pulls the family back
  along `σ` and appends `s`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- A *cobordant sequence* of length `n` on the log smooth `B`-scheme `(W, D_W, f)`, ending at
`(X, D_X, f_X)`: log smooth `B`-schemes `W_0 = W, …, W_n = X` with actions of the tori
`T_i = 𝔾ₘ^i` (`T_0 = 1`, `T_{i+1} = T_i ⊗ 𝔾ₘ`), the last one being `act`, centres
`J^{(i)} = K_i^{1/d_i}` on `W_i` with `K_i` and all `J^{(i)}_e` `T_i`-stable, such that
`σ_{i+1} : W_{i+1} ⟶ W_i` is the cobordant blow-up of `W_i` along `J^{(i)}`, with the lifted action
of `T_i × 𝔾ₘ`. The index `s` is the family of exceptional coordinates `s_1, …, s_n ∈ Γ(W_n, ⊤)`,
the pullbacks to `W_n` of the exceptional coordinates of the `σ_i`. -/
@[mmp "def_tzn1_cb_sequence"]
public inductive CobordantSequence {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData) :
    (n : ℕ) → (X : Scheme.{u}) → (fX : X ⟶ B) → X.IdealSheafData →
    ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB)) →
    (Fin n → Γ(X, ⊤)) → Type (u + 1)
  /-- The sequence of length `0` on the log smooth `B`-scheme `(W, D_W, f)`, with the trivial
  action of `T_0 = 1`. -/
  | nil (hW : IsLogSmoothOver sB DB f DW) :
      CobordantSequence sB DB f DW 0 W f DW (ModObj.instTensorUnit _) Fin.elim0
  /-- The extension of a cobordant sequence `S` ending at `W_n = X` by the cobordant blow-up
  `σ : X' ⟶ X` along the `T_n`-stable centre `K^{1/d}`, with exceptional coordinate `s` and the
  lifted action `act'` of `T_{n+1} = T_n × 𝔾ₘ`. -/
  | snoc {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
      {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fX ≫ sB))}
      {s₀ : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s₀)
      (K : X.IdealSheafData) (d : ℕ) (hK : IsToroidalCentre sB DB fX DX K d)
      (comap_K : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left)
      (comap_weightedSectionIdeal : ∀ e : ℤ,
        (weightedSectionIdeal K d e).comap act.smul.left =
          (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fX ≫ sB))).left)
      {X' : Scheme.{u}} (σ : X' ⟶ X) (s : Γ(X', ⊤))
      (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X
        (Over.mk ((σ ≫ fX) ≫ sB)))
      (isCobordantBlowup : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ ≫ fX ≫ sB)),
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σ ≫ fX ≫ sB)) =
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act'.smul ∧
        IsCobordantBlowup (fX ≫ sB) K d σ s)
      (smul_comp_σ : act'.smul.left ≫ σ =
        ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
          act.smul).left)
      (smul_s : act'.smul.left.appTop s =
        (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk ((σ ≫ fX) ≫ sB))).left.appTop s)
      (hX' : IsLogSmoothOver sB DB (σ ≫ fX)
        (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical)
      (hact' : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X sB
          (σ ≫ fX)
        (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical) :
      CobordantSequence sB DB f DW (n + 1) X' (σ ≫ fX)
        (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical act'
        (Fin.snoc (α := fun _ ↦ Γ(X', ⊤)) (fun j ↦ σ.appTop (s₀ j)) s)

end MMP

end
