module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Sequence
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Centre

/-!
# Pushforwards of labelled sequences are labelled sequences

A cobordant sequence (`CobordantSequence`) on a closed subscheme of a scheme over a base scheme
pushes forward along the closed immersion to a cobordant sequence on the ambient scheme
(`CobordantSequence.IsPushforward`). Every labelling (`CobordantSequence.IsLabelling`) of the
cobordant sequence on the closed subscheme is also a labelling of each of its pushforwards, so the
pushforward of a labelled cobordant sequence is a labelled cobordant sequence.

## Main results

* `CobordantSequence.IsPushforward.isLabelling`: a labelling of a cobordant sequence on a closed
  subscheme is a labelling of every pushforward of that sequence to the ambient scheme.

## Implementation notes

* The centres of a cobordant sequence and the cobordant blow-ups along them are part of its data,
  so the assertion that a cobordant sequence together with a labelling is a labelled cobordant
  sequence is stated with `CobordantSequence.IsLabelling`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

private lemma eq_top_of_radical_eq_top {X : Scheme.{u}} {L : X.IdealSheafData}
    (h : L.radical = ⊤) : L = ⊤ := by
  refine top_le_iff.1 ?_
  rw [Scheme.IdealSheafData.le_def]
  intro U
  have h1 := Scheme.IdealSheafData.radical_ideal L U
  rw [h] at h1
  have h2 : (L.ideal U).radical = ⊤ := by
    rw [← h1]; exact (by simp [Scheme.IdealSheafData.ideal_top])
  rw [Ideal.radical_eq_top] at h2
  rw [h2]
  simp [Scheme.IdealSheafData.ideal_top]

private lemma false_of_restrict {X Y Z : Scheme.{u}} (ι : Y ⟶ Z) (e : Y ≅ X)
    (KH : X.IdealSheafData) (K'' : Z.IdealSheafData) {d : ℕ} (hd : 0 < d)
    (hK : K'' = ⊤)
    (h : (weightedSectionIdeal K'' d 1).comap ι = (weightedSectionIdeal KH d 1).comap e.hom)
    (hne : KH ≠ ⊤) : False := by
  subst hK
  have h1 : weightedSectionIdeal (⊤ : Z.IdealSheafData) d 1 = ⊤ :=
    top_le_iff.1 (le_top.trans (by
      simpa using CenterBaseChangeAux.le_weightedSectionIdeal (⊤ : Z.IdealSheafData) (d := d)
        (e := 1) hd))
  rw [h1, Scheme.IdealSheafData.comap_top] at h
  have h2 : weightedSectionIdeal KH d 1 = ⊤ := by
    have := congrArg (fun J => J.comap e.inv) h
    simpa [← Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_top,
      Scheme.IdealSheafData.comap_id] using this.symm
  apply hne
  refine eq_top_of_radical_eq_top (top_le_iff.1 ?_)
  rw [← h2]
  exact CenterBaseChangeAux.weightedSectionIdeal_one_le_radical KH hd

/-- No centre of the cobordant sequence `S` is the unit ideal. -/
private def AllNeTop {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}}
    {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) : Prop :=
  CobordantSequence.rec (motive := fun _ _ _ _ _ _ _ ↦ Prop) (fun _ ↦ True)
    (fun _ K _ _ _ _ _ _ _ _ _ _ _ _ _ ih ↦ ih ∧ K ≠ ⊤) S

private lemma allNeTop_of_isLabelling {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (hl : S.IsLabelling l) : AllNeTop S := by
  induction hl with
  | nil hW => trivial
  | snoc h hK_ne_top μ hμ ih => exact ⟨ih, hK_ne_top⟩

private lemma anti_of_isLabelling {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label} (hl : S.IsLabelling l) : ∀ i j : Fin n, i < j → l j < l i := by
  induction hl with
  | nil hW => intro i; exact i.elim0
  | snoc h hK_ne_top μ hμ ih =>
    rename_i n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l'
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hij)
      simpa using hμ i'
    | cast j' =>
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt (hij.trans (Fin.castSucc_lt_last j')))
      simpa using ih i' j' (by simpa using hij)

private lemma isLabelling_of_allNeTop {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (hS : AllNeTop S) (l : Fin n → Label) (hl : ∀ i j : Fin n, i < j → l j < l i) :
    S.IsLabelling l := by
  induction S with
  | nil hW =>
    have : l = Fin.elim0 := funext fun i ↦ i.elim0
    subst this
    exact .nil hW
  | snoc S K d hK comap_K comap_w σ s act' hcb smulσ smuls hX' hact' ih =>
    rw [← Fin.snoc_init_self l]
    exact .snoc (ih hS.1 (Fin.init l) fun i j hij ↦ hl _ _ (by simpa using hij)) hS.2 _
      fun i ↦ hl _ _ (Fin.castSucc_lt_last i)

/-- If the cobordant sequence `S` on `W` is the pushforward of the cobordant sequence `τ` on
`H.subscheme` along the closed immersion `H.subschemeι` and `l` labels `τ`, then `l` labels `S`.
Thus the pushforward of the cobordant sequence `τ` labelled by `l` is a labelled cobordant sequence
on `W`. -/
@[mmp "lem_tzn1_al_pushforward_sequence"]
public theorem CobordantSequence.IsPushforward.isLabelling {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {H : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData}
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
    {H' : Y.IdealSheafData} {e : H'.subscheme ≅ X}
    (h : CobordantSequence.IsPushforward H τ S H' e) {l : Fin n → Label}
    (hl : τ.IsLabelling l) : S.IsLabelling l := by
  have hτ := allNeTop_of_isLabelling hl
  have hlanti := anti_of_isLabelling hl
  refine isLabelling_of_allNeTop S ?_ l hlanti
  clear hl hlanti l
  revert hτ
  induction h with
  | nil hH hW => intro _; trivial
  | snoc h K' hK' restrict e' g hg he' hs ih =>
    intro hτ
    exact ⟨ih hτ.1, fun htop =>
      false_of_restrict _ _ _ _ hK'.isToroidalCentre.pos htop (restrict 1) hτ.2⟩

end MMP

end
