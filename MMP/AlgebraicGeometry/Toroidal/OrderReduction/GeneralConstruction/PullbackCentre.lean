module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.ReducedPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.TrivialTorusFactor
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.StageIso
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.StableIdeal
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Centre
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.EqualityEquivalence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.EqualThrough
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ChartGeneratorsAux
public import MMP.AlgebraicGeometry.Singularities.CyclicCover.Basic
public import MMP.AlgebraicGeometry.StalkValuationRing
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.RingTheory.RegularLocalRing.QuotientRegularIff

/-!
# Centres along reduced pullbacks by test morphisms

Let `(S, l)` be a labelled cobordant sequence of length `n` on the log smooth `B`-scheme
`(W, D_W, f)`, with last stage `X = W_n` carrying the action of the torus `T_n`, let `g : Y ⟶ W` be
a test morphism (`IsTestMorphism`) to the log smooth `B'`-scheme `(Y, D_Y, f_Y)`, and let
`(S', l')` be a reduced pullback `g^*(S, l)` (`CobordantSequence.IsReducedPullback`), with last
stage `Z = Y^{(n)}` and last morphism `h = h_n : Z ⟶ X`. If `(K, d)` is a centre on `X`
(`IsToroidalCentre`) and `K` is `T_n`-stable, then the extension `(K 𝒪_Z, d)` along `h` is a centre
on `Z`.

The proof distinguishes the two kinds of test morphisms. For `g` smooth, `K 𝒪_P` is a centre on the
fibre product `P = Y ×_W X`; the isomorphism `α : Z × 𝔾ₘ^e ≅ P` of
`CobordantSequence.IsReducedPullback.exists_iso_pullback_of_smooth` identifies it with
`pr₁^*(K 𝒪_Z)`, and the centre descends along `pr₁` (`IsToroidalCentre.of_comap_snd_torus`). For a
base change along a base modification, the reduced pullback is identified with the base change of
the sequence (`CobordantSequence.IsLabelling.exists_isReducedPullback_of_isNormalizedBaseChange`,
`CobordantSequence.IsReducedPullback.exists_equalThrough`), on whose last stage `K 𝒪` is a centre
by `IsToroidalCentre.comap_of_isNormalizedBaseChange`.

## Main results

* `CobordantSequence.IsReducedPullback.isToroidalCentre_comap_of_isTestMorphism`: for a reduced
  pullback along a test morphism with last morphism `h`, and a `T_n`-stable centre `(K, d)` on the
  last stage, `(K.comap h, d)` is a centre on the last stage of the pullback.

## Implementation notes

* The extension `K 𝒪_Z` of an ideal along `h` is `AlgebraicGeometry.Scheme.IdealSheafData.comap`,
  and `T_n`-stability of `K` is the equation `K.comap act = K.comap pr` on `T_n × X`.
* Log smoothness of `(W, D_W, f)` and of `(Y, D_Y, f_Y)` is not assumed separately: it is recorded
  by `CobordantSequence.nil` at the bottom of `S` and by `CobordantSequence.IsReducedPullback.nil`
  at the bottom of `S'`.
* The base field is algebraically closed of characteristic zero.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The last stage of a cobordant sequence is a log smooth `B`-scheme. -/
private theorem isLogSmoothOver_of_cobordantSequence {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogSmoothOver sB DB fX DX := by
  cases S with
  | nil hW => exact hW
  | snoc _ _ _ _ _ _ _ _ _ _ _ _ hX' _ => exact hX'

/-- The structure morphism of the last stage of a cobordant sequence is the composite of the
blow-downs with the structure morphism of `W`. -/
private theorem eq_comp_of_cobordantSequence {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    fX = CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S ≫ f := by
  induction S with
  | nil hW => simp
  | snoc S₀ K d hK cK cW σ s act' hcb hσ hs hX' hact ih =>
    simp only [CobordantSequence.rec]
    rw [Category.assoc, ← ih]

/-- **Centres along reduced pullbacks by test morphisms.** Let `(S, l)` be a labelled cobordant
sequence of length `n` on `(W, D_W, f)` ending at `X` with the action `act` of `T_n`, `g : Y ⟶ W` a
test morphism to `(Y, D_Y, f_Y)` over `(B', D_{B'})`, and `IsReducedPullback g S l S' l' h` a
reduced pullback, ending at `Z` with last morphism `h : Z ⟶ X`. If `(K, d)` is a centre on `X`
with `K` stable under `T_n`, then `(K 𝒪_Z, d)` is a centre on `(Z, D_Z, f_Z)`. -/
@[mmp "lem_tzn1_al_general_blocks_pullback_centre"]
public theorem CobordantSequence.IsReducedPullback.isToroidalCentre_comap_of_isTestMorphism
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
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
    {l' : Fin m → Label} {h : Z ⟶ X} (H : IsReducedPullback g S l S' l' h)
    {K : X.IdealSheafData} {d : ℕ} (hK : IsToroidalCentre sB DB fX DX K d)
    (hKst : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left) :
    IsToroidalCentre sB' DB' fZ DZ (K.comap h) d := by
  cases hg with
  | of_smooth g =>
    have hP := IsPullback.of_hasPullback (CobordantSequence.rec
      (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g
    obtain ⟨-, e, -, -, -, α, -, -, -, -, hαp, -, -, hD, hKc⟩ :=
      exists_iso_pullback_of_smooth H _ _ hP
    have hKc' := hKc K hKst
    let Zo : Over (Spec (.of k)) := Over.mk (fZ ≫ sB)
    let Te := (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X
    let φ := (β_ Te Zo).hom.left ≫ α.hom
    have hc1 := hK.comap_of_smooth (Limits.pullback.fst (CobordantSequence.rec
      (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g)
    have hc2 := hc1.comap_of_smooth φ
    have hsw : (β_ Te Zo).hom.left ≫ (fst Zo Te).left = (snd Te Zo).left := by
      rw [← Over.comp_left, braiding_hom_fst]
    have hstr : φ ≫ Limits.pullback.fst _ g ≫ fX = (snd Te Zo).left ≫ fZ := by
      refine (congrArg (fun x ↦ φ ≫ Limits.pullback.fst _ g ≫ x)
        (eq_comp_of_cobordantSequence S)).trans ?_
      refine Eq.trans ?_ (congrArg (fun x ↦ (snd Te Zo).left ≫ x)
        (eq_comp_of_cobordantSequence S')).symm
      dsimp only
      rw [Limits.pullback.condition_assoc]
      simp only [φ, Category.assoc]
      rw [reassoc_of% hαp, reassoc_of% hsw]
    have hbd : ((DX.comap (Limits.pullback.fst _ g)).radical.comap φ).radical =
        (DZ.comap (snd Te Zo).left).radical := by
      simp only [φ, Scheme.IdealSheafData.comap_comp]
      rw [hD, ← Scheme.IdealSheafData.comap_comp, hsw]
    have hid : (K.comap (Limits.pullback.fst _ g)).comap φ =
        (K.comap h).comap (snd Te Zo).left := by
      simp only [φ, Scheme.IdealSheafData.comap_comp]
      rw [hKc', ← Scheme.IdealSheafData.comap_comp, hsw]
    rw [hstr, hbd, hid] at hc2
    exact IsToroidalCentre.of_comap_snd_torus
      (isLogSmoothOver_of_cobordantSequence S') e hc2
  | of_isNormalizedBaseChange hβ hbc =>
    obtain ⟨X'', gX, fX'', DX'', act'', S'', hrp, hbcX, -⟩ :=
      hl.exists_isReducedPullback_of_isNormalizedBaseChange hβ hbc
    obtain ⟨ψ, hψ, hψh⟩ := IsReducedPullback.exists_equalThrough
      ((CobordantSequence.equalThrough_refl_symm_trans).1 S l) hrp H
    rw [Category.comp_id] at hψh
    obtain ⟨hnm, -, -, -⟩ := CobordantSequence.comp_eq_of_equalThrough S'' l S' l' ψ hψ
    subst hnm
    obtain ⟨-, hψf, hψD, hψiso, -⟩ :=
      CobordantSequence.exists_isModHom_of_equalThrough S'' l S' l' ψ hψ
    have hX'' := isLogSmoothOver_of_cobordantSequence S''
    have hc := (hK.comap_of_isNormalizedBaseChange (isLogSmoothOver_of_cobordantSequence S)
      hβ hbcX).comap_of_smooth ψ
    rwa [Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq
      hX''.isReduced ψ, hψD, hψf, ← Scheme.IdealSheafData.comap_comp, hψh] at hc

end MMP

end
