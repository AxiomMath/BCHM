module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.AdmissibleCentre
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ControlledTransform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs

/-!
# Admissible cobordant sequences

Let `(W, D_W, f)` be a log smooth scheme over an SNC base `(B, D_B)` (`IsLogSmoothOver`), `ℐ ⊆ 𝒪_W`
an ideal sheaf and `a ≥ 0`. Consider a cobordant sequence `W_n → ⋯ → W_0 = W` (`CobordantSequence`)
whose `i`-th step is the cobordant blow-up `σ_{i+1} : W_{i+1} → W_i` (`IsCobordantBlowup`) along a
centre `J^{(i)} = K_i^{1/d_i}` (`IsToroidalCentre`), with exceptional coordinate `s_{i+1}`. The
sequence is *`a`-admissible for `ℐ`* if, setting `ℐ_0 = ℐ` and recursively
`ℐ_{i+1} = σ_{i+1}^c(ℐ_i, a)`, the controlled transform of `ℐ_i` (`cobordantControlledTransform`),
each centre `J^{(i)}` is `a`-admissible for `ℐ_i` (`IsAdmissibleFor`), `0 ≤ i < n`.

## Main definitions

* `CobordantSequence.IsAdmissible S ℐ a ℐ'`: the cobordant sequence `S`, ending at `W_n`, is
  `a`-admissible for `ℐ`, and `ℐ' = ℐ_n ⊆ 𝒪_{W_n}` is the last of the running ideals.

## Implementation notes

* A cobordant sequence is an inductive family built from `CobordantSequence.nil` and
  `CobordantSequence.snoc`, so admissibility is an inductive predicate with one constructor for
  each of them. Its last index is the running ideal `ℐ_n` on the last scheme `W_n`: the length-`0`
  sequence is admissible with `ℐ_0 = ℐ`, and if `S` is admissible with running ideal `ℐ_n` and the
  centre `K^{1/d}` of a cobordant blow-up `σ` of `W_n`, with exceptional coordinate `s`, is
  `a`-admissible for `ℐ_n`, then `S` extended by `σ` is admissible with running ideal
  `σ^c(ℐ_n, a)`. The sequence `S` is `a`-admissible for `ℐ` exactly when `S.IsAdmissible ℐ a ℐ'`
  holds for some `ℐ'`, and then `ℐ'` is uniquely determined by `S`, `ℐ` and `a`: it is the
  running ideal `ℐ_n` obtained from `ℐ_0 = ℐ` by the controlled transforms of the blow-ups of `S`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative], §5.3
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The cobordant sequence `S` on `W`, ending at `W_n = X`, is *`a`-admissible for the ideal
sheaf `ℐ`* with running ideal `ℐ' = ℐ_n` on `X`: setting `ℐ_0 = ℐ` and
`ℐ_{i+1} = σ_{i+1}^c(ℐ_i, a)`, each centre `J^{(i)}` of `S` is `a`-admissible for `ℐ_i`
(`0 ≤ i < n`), and `ℐ'` is the last running ideal `ℐ_n`. -/
@[mmp "def_tzn1_cb_admissible_sequence"]
public inductive CobordantSequence.IsAdmissible {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (ℐ : W.IdealSheafData) (a : ℕ) :
    {n : ℕ} → {X : Scheme.{u}} → {fX : X ⟶ B} → {DX : X.IdealSheafData} →
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))} →
    {s : Fin n → Γ(X, ⊤)} →
    CobordantSequence sB DB f DW n X fX DX act s → X.IdealSheafData → Prop
  /-- The sequence of length `0` is `a`-admissible for `ℐ`, with running ideal `ℐ_0 = ℐ`. -/
  | nil (hW : IsLogSmoothOver sB DB f DW) : IsAdmissible ℐ a (.nil hW) ℐ
  /-- If `S` is `a`-admissible for `ℐ` with running ideal `ℐ_n`, and the centre `K^{1/d}` of the
  next cobordant blow-up `σ`, with exceptional coordinate `s`, is `a`-admissible for `ℐ_n`, then
  the extended sequence is `a`-admissible for `ℐ` with running ideal `σ^c(ℐ_n, a)`. -/
  | snoc {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
      {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fX ≫ sB))}
      {s₀ : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s₀}
      {K : X.IdealSheafData} {d : ℕ} {hK : IsToroidalCentre sB DB fX DX K d}
      {comap_K : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left}
      {comap_weightedSectionIdeal : ∀ e : ℤ,
        (weightedSectionIdeal K d e).comap act.smul.left =
          (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fX ≫ sB))).left}
      {X' : Scheme.{u}} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
      {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X
        (Over.mk ((σ ≫ fX) ≫ sB))}
      {isCobordantBlowup : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ ≫ fX ≫ sB)),
        ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σ ≫ fX ≫ sB)) =
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act'.smul ∧
        IsCobordantBlowup (fX ≫ sB) K d σ s}
      {smul_comp_σ : act'.smul.left ≫ σ =
        ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
          act.smul).left}
      {smul_s : act'.smul.left.appTop s =
        (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk ((σ ≫ fX) ≫ sB))).left.appTop s}
      {hX' : IsLogSmoothOver sB DB (σ ≫ fX)
        (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
      {hact' : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X sB
          (σ ≫ fX)
        (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
      {ℐn : X.IdealSheafData} (h : IsAdmissible ℐ a S ℐn)
      (hadm : IsAdmissibleFor K d ℐn a) :
      IsAdmissible ℐ a
        (.snoc S K d hK comap_K comap_weightedSectionIdeal σ s act' isCobordantBlowup
          smul_comp_σ smul_s hX' hact')
        (cobordantControlledTransform σ s ℐn a)

end MMP

end
