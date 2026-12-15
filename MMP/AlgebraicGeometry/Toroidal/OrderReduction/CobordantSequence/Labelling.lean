module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Label
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs

/-!
# Labelled cobordant sequences

Let `(W, D_W, f)` be a log smooth `B`-scheme. A *labelled cobordant sequence* on `W` is a cobordant
sequence `W_n → ⋯ → W_0 = W` (`CobordantSequence`) with centres `J^{(i)} = K_i^{1/d_i}` on `W_i`
such that no `K_i` is the unit ideal of `𝒪_{W_i}`, together with labels `λ_0 > λ_1 > ⋯ > λ_{n-1}`
in `Λ` (`Label`), `λ_i` being the label of the `i`-th step. For `n = 0` it is the *empty sequence*.
Two labelled cobordant sequences on `W` are *equal* if they have the same length and labels and,
recursively, the same ideals of sections `J^{(i)}_e` on the same stage `W_i`, so that the stages
`W_{i+1}`, cobordant blow-ups of `W_i` along `J^{(i)}`, coincide.

## Main definitions

* `CobordantSequence.IsLabelling S λ`: the family `λ : Fin n → Label` labels the cobordant sequence
  `S` of length `n`, that is, no centre `K_i` of `S` is the unit ideal and
  `λ_0 > λ_1 > ⋯ > λ_{n-1}`. A labelled cobordant sequence is a pair `(S, λ)` with
  `S.IsLabelling λ`.

## Implementation notes

* A cobordant sequence is an inductive family built by `CobordantSequence.snoc`, so being a
  labelling is an inductive predicate following the same constructors: the empty family labels
  the sequence of length `0`, and if `λ` labels `S` and the centre `K^{1/d}` of the next
  cobordant blow-up has `K ≠ ⊤`, then `Fin.snoc λ μ` labels the extended sequence for every label
  `μ` smaller than all the `λ_i`. In particular the labels of a labelling are strictly
  decreasing.
* Equality of two labelled cobordant sequences in the sense of [ATW20] compares only the length,
  the labels and the ideals of sections `J^{(i)}_e = weightedSectionIdeal K_i d_i e`, which
  determine the stages up to canonical isomorphism. It is a relation between pairs `(S, λ)` and
  is not part of the predicate `IsLabelling`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW20]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The family `λ : Fin n → Label` is a *labelling* of the cobordant sequence `S` of length `n` on
`W`: no centre `K_i` of `S` (`J^{(i)} = K_i^{1/d_i}`) is the unit ideal of `𝒪_{W_i}`, and the
labels are strictly decreasing, `λ_0 > λ_1 > ⋯ > λ_{n-1}`, `λ_i` being the label of the `i`-th
step. A *labelled cobordant sequence* on `W` is a pair `(S, λ)` with `S.IsLabelling λ`; for
`n = 0` it is the empty sequence. -/
@[mmp "def_tzn1_al_labelled_sequence"]
public inductive CobordantSequence.IsLabelling {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} :
    {n : ℕ} → {X : Scheme.{u}} → {fX : X ⟶ B} → {DX : X.IdealSheafData} →
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))} →
    {s : Fin n → Γ(X, ⊤)} →
    CobordantSequence sB DB f DW n X fX DX act s → (Fin n → Label) → Prop
  /-- The empty family labels the sequence of length `0`: the empty sequence. -/
  | nil (hW : IsLogSmoothOver sB DB f DW) : IsLabelling (.nil hW) Fin.elim0
  /-- If `l` labels `S`, the centre `K^{1/d}` of the next cobordant blow-up `σ` has `K ≠ ⊤`, and
  the label `μ` is smaller than every `l i`, then `Fin.snoc l μ` labels the extended sequence. -/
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
      {l : Fin n → Label} (h : IsLabelling S l) (hK_ne_top : K ≠ ⊤)
      (μ : Label) (hμ : ∀ i, μ < l i) :
      IsLabelling
        (.snoc S K d hK comap_K comap_weightedSectionIdeal σ s act' isCobordantBlowup
          smul_comp_σ smul_s hX' hact')
        (Fin.snoc (α := fun _ ↦ Label) l μ)

end MMP

end
