module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
public import MMP.AlgebraicGeometry.IdealSheafFlatSurjective
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.EulerDerivationAux
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux

/-!
# Ideals of sections along the last stage of a smooth reduced pullback

Let `σ` be a cobordant sequence with labels on a log smooth `B`-scheme `(W, D_W, f)`, with last
stage `(W_n, T_n)`, let `g : Y → W` be smooth, with `Y` the log smooth `B`-scheme
`(Y, g⁻¹(D_W)_red, g ≫ f)`, and let `h_n : Y^{(n)} → W_n` be the last morphism of the construction
of a reduced pullback `g^*σ` (`CobordantSequence.IsReducedPullback`). Let `L ⊆ 𝒪_{W_n}` be an
ideal and `d ≥ 1` such that `L` and all ideals of sections `J_e(L, d)` (`weightedSectionIdeal`) are
`T_n`-stable. Then the ideals of sections commute with the extension along `h_n`:
`J_e(L 𝒪_{Y^{(n)}}, d) = J_e(L, d) 𝒪_{Y^{(n)}}` for all `e ∈ ℤ`. In particular, if
`L = J_d(L, d)`, then `L 𝒪_{Y^{(n)}} = J_d(L 𝒪_{Y^{(n)}}, d)`.

The morphism `h_n` need not be smooth; the proof passes to the fibre product `P_n = Y ×_W W_n`,
whose projection `q_n` to `W_n` is smooth, through the isomorphism `α : Y^{(n)} × 𝔾ₘ^e ≅ P_n` of
`CobordantSequence.IsReducedPullback.exists_iso_pullback_of_smooth`, and descends along the
faithfully flat projection `Y^{(n)} × 𝔾ₘ^e → Y^{(n)}`.

## Main results

* `CobordantSequence.IsReducedPullback.weightedSectionIdeal_comap`: for a `T_n`-stable ideal `L`
  on `W_n` with `T_n`-stable ideals of sections, `J_e(L.comap h, d) = (J_e(L, d)).comap h`, and
  `L.comap h = J_d(L.comap h, d)` when `L = J_d(L, d)`.

## Implementation notes

* The extension `L 𝒪_{Y^{(n)}}` along `h_n` is `L.comap h`
  (`AlgebraicGeometry.Scheme.IdealSheafData.comap`). Stability of an ideal `M` under `T_n` is the
  equation `M.comap act = M.comap pr` on `T_n × W_n`, as in the field `comap_K` of
  `CobordantSequence.snoc`.
* Włodarczyk's statement asks `L` to be coherent and `σ` to be labelled; neither is used by the
  argument, and both hypotheses are dropped.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section StageSectionsAux

open Limits

/-- The torus `𝔾ₘᵉ` is smooth over `Spec k`. -/
private theorem smooth_torus_hom {k : Type u} [Field k] (e : ℕ) :
    Smooth (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X.hom := by
  induction e with
  | zero =>
    change Smooth (𝟙 (Spec (.of k)))
    infer_instance
  | succ e ih =>
    haveI := ih
    haveI : Smooth ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom :=
      Helpers_lem_tzn1_al_centre_descends_euler.smooth_spec_laurent k
    haveI : Smooth (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X
        ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left :=
      Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux _ _
    have h : ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X ⊗
        (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom =
        (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X
          ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left ≫
          ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := (Over.w (snd _ _)).symm
    change Smooth ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X ⊗
        (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom
    rw [h]
    infer_instance

/-- The structure morphism of a monoid object over `Spec k` is surjective: it has the unit as a
section. -/
private lemma surjective_mon_hom {k : Type u} [Field k] (T : Mon (Over (Spec (.of k)))) :
    Surjective T.X.hom := by
  refine ⟨fun s => ⟨(MonObj.one (X := T.X)).left s, ?_⟩⟩
  have h : (MonObj.one (X := T.X)).left ≫ T.X.hom = 𝟙 _ := Over.w _
  exact congrArg (fun F : Spec (.of k) ⟶ Spec (.of k) => F s) h

/-- The first projection `A × T ⟶ A` onto an object over `Spec k`, for a monoid object `T` with
smooth structure morphism, is smooth and surjective. -/
private lemma smooth_surjective_fst {k : Type u} [Field k] (A : Over (Spec (.of k)))
    (T : Mon (Over (Spec (.of k)))) [Smooth T.X.hom] :
    Smooth (fst A T.X).left ∧ Surjective (fst A T.X).left := by
  have hP : IsPullback (fst A T.X).left (snd A T.X).left A.hom T.X.hom :=
    IsPullback.of_hasPullback A.hom T.X.hom
  exact ⟨MorphismProperty.of_isPullback (P := @Smooth) hP.flip inferInstance,
    MorphismProperty.of_isPullback (P := @Surjective) hP.flip (surjective_mon_hom T)⟩

end StageSectionsAux

/-- **Ideals of sections along a smooth reduced pullback.** Let `S` be a cobordant sequence of
length `n` on `(W, D_W, f)` ending at `X = W_n` with action `act` of `T_n`, `g : Y ⟶ W` smooth, and
`IsReducedPullback g S l S' l' h` a reduced pullback, with `h : Z = Y^{(n)} ⟶ X` its last morphism.
If the ideal `L` of `X` and all its ideals of sections `J_e(L, d)`, `d ≥ 1`, are `T_n`-stable, then
`J_e(L 𝒪_Z, d) = J_e(L, d) 𝒪_Z` for every `e ∈ ℤ`, and `L 𝒪_Z = J_d(L 𝒪_Z, d)` if
`L = J_d(L, d)`. -/
@[mmp "lem_tzn1_al_contact_independence_stage_sections"]
public theorem CobordantSequence.IsReducedPullback.weightedSectionIdeal_comap
    {k : Type u} [Field k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {g : Y ⟶ W} [Smooth g]
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X}
    (H : IsReducedPullback g S l S' l' h)
    (L : X.IdealSheafData) {d : ℕ} (hd : 0 < d)
    (hL : L.comap act.smul.left = L.comap (snd _ (Over.mk (fX ≫ sB))).left)
    (hJ : ∀ e : ℤ, (weightedSectionIdeal L d e).comap act.smul.left =
      (weightedSectionIdeal L d e).comap (snd _ (Over.mk (fX ≫ sB))).left) :
    (∀ e : ℤ, weightedSectionIdeal (L.comap h) d e = (weightedSectionIdeal L d e).comap h) ∧
      (L = weightedSectionIdeal L d d → L.comap h = weightedSectionIdeal (L.comap h) d d) := by
  obtain ⟨P, q, p, hP⟩ : ∃ (P : Scheme.{u}) (q : P ⟶ X) (p : P ⟶ Y), IsPullback q p
      (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  obtain ⟨-, e, -, -, -, α, -, -, -, -, -, -, -, -, hstable⟩ :=
    H.exists_iso_pullback_of_smooth q p hP
  haveI : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) hP.flip inferInstance
  haveI := smooth_torus_hom (k := k) e
  obtain ⟨hsm, hsurj⟩ := smooth_surjective_fst (Over.mk (fZ ≫ sB))
    (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e)
  set pr := (fst (Over.mk (fZ ≫ sB)) (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left with hpr
  haveI := hsm
  haveI := hsurj
  have key : ∀ e' : ℤ,
      weightedSectionIdeal (L.comap h) d e' = (weightedSectionIdeal L d e').comap h := by
    intro e'
    refine IdealSheafData.eq_of_comap_eq_of_flat_of_surjective pr ?_
    rw [← weightedSectionIdeal_comap_of_smooth pr _ hd, ← hstable L hL,
      ← hstable _ (hJ e'), ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, weightedSectionIdeal_comap_of_smooth _ _ hd]
  refine ⟨key, fun hLd => ?_⟩
  rw [key d, ← hLd]

end MMP

end
