module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs

/-!
# Reduced pullbacks of labelled cobordant sequences compose

Let `(S, l)` be a labelled cobordant sequence over a log smooth `B`-scheme `W`, and let
`g : Y ⟶ W` and `g' : Y' ⟶ Y` be morphisms from log smooth schemes over bases `B'` and `B''`. If
`(S', l')` is the reduced pullback of `(S, l)` along `g`, with last morphism `h` from the last
scheme of `S'` to the last scheme of `S`, and `(S'', l'')` is the reduced pullback of `(S', l')`
along `g'`, with last morphism `h'`, then `(S'', l'')` is the reduced pullback of `(S, l)` along
`g' ≫ g`, with last morphism `h' ≫ h`.

## Main results

* `CobordantSequence.IsReducedPullback.comp`: the reduced pullback along `g'` of the reduced
  pullback along `g` is the reduced pullback along `g' ≫ g`.

## Implementation notes

* The reduced pullback is formalized as the relation `CobordantSequence.IsReducedPullback`, and
  `CobordantSequence.IsReducedPullback.comp` asserts that it holds for `g' ≫ g`, `S''`, `l''` and
  the last morphism `h' ≫ h`.
* Neither the labelling condition `S.IsLabelling l` nor the SNC hypotheses on the bases are used,
  so they are omitted.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

private noncomputable abbrev torus (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

private abbrev Packed {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData) :=
  Σ (n : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
    (act : ModObj (torus k n).X (Over.mk (fX ≫ sB))) (s : Fin n → Γ(X, ⊤)),
    CobordantSequence sB DB f DW n X fX DX act s

private abbrev SnocData {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData) :=
  Σ (n : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
    (act : ModObj (torus k n).X (Over.mk (fX ≫ sB))) (s₀ : Fin n → Γ(X, ⊤))
    (_ : CobordantSequence sB DB f DW n X fX DX act s₀) (K : X.IdealSheafData) (d : ℕ)
    (X' : Scheme.{u}) (σ : X' ⟶ X) (s : Γ(X', ⊤)),
    ModObj (torus k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))

/-- The data of the last step of a cobordant sequence, `none` for the empty sequence. It serves to
invert `snoc` when the indices of the sequence are not variables. -/
private noncomputable def snocData {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (P : Packed sB DB f DW) : Option (SnocData sB DB f DW) :=
  match P with
  | ⟨_, _, _, _, _, _, .nil _⟩ => none
  | ⟨_, _, _, _, _, _, .snoc S K d _ _ _ σ s act' _ _ _ _ _⟩ =>
      some ⟨_, _, _, _, _, _, S, K, d, _, σ, s, act'⟩

/-- The constructor `keep` of the reduced pullback, with the extended centre `K.comap h` replaced
by any ideal `K'` equal to it. -/
private theorem keep' {k : Type u} [Field k] {B W B' Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    (g : Y ⟶ W)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))}
    {s₀ : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s₀}
    {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (torus k m).X (Over.mk (fZ ≫ sB'))}
    {t₀ : Fin m → Γ(Z, ⊤)} {S' : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t₀}
    {l' : Fin m → Label} {h : Z ⟶ X}
    {K : X.IdealSheafData} {d : ℕ} {hK : IsToroidalCentre sB DB fX DX K d}
    {comap_K : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left}
    {comap_weightedSectionIdeal : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap act.smul.left =
        (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fX ≫ sB))).left}
    {X' : Scheme.{u}} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    {act' : ModObj (torus k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))}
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
    {hact' : IsLogAction (torus k (n + 1)).X sB (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical}
    (K' : Z.IdealSheafData) (eK : K' = K.comap h)
    {hK' : IsToroidalCentre sB' DB' fZ DZ K' d}
    {comap_K' : K'.comap actZ.smul.left = K'.comap (snd _ (Over.mk (fZ ≫ sB'))).left}
    {comap_weightedSectionIdeal' : ∀ e : ℤ,
      (weightedSectionIdeal K' d e).comap actZ.smul.left =
        (weightedSectionIdeal K' d e).comap (snd _ (Over.mk (fZ ≫ sB'))).left}
    {Z' : Scheme.{u}} {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    {actZ' : ModObj (torus k (m + 1)).X (Over.mk ((σ' ≫ fZ) ≫ sB'))}
    {isCobordantBlowup' : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ' ≫ fZ ≫ sB')),
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ' ≫ fZ ≫ sB')) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ actZ'.smul ∧
      IsCobordantBlowup (fZ ≫ sB') K' d σ' s'}
    {smul_comp_σ' : actZ'.smul.left ≫ σ' =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ') ≫
        actZ.smul).left}
    {smul_s' : actZ'.smul.left.appTop s' =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ' ≫ fZ) ≫ sB'))).left.appTop s'}
    {hZ' : IsLogSmoothOver sB' DB' (σ' ≫ fZ)
      (DZ.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical}
    {hactZ' : IsLogAction (torus k (m + 1)).X sB' (σ' ≫ fZ)
      (DZ.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical}
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) (comap_ne_top : K' ≠ ⊤) (μ : Label)
    (h' : Z' ⟶ X') (comp_σ : h' ≫ σ = σ' ≫ h) (appTop_s : h'.appTop s = s') :
    CobordantSequence.IsReducedPullback g
      (.snoc S K d hK comap_K comap_weightedSectionIdeal σ s act' isCobordantBlowup
        smul_comp_σ smul_s hX' hact')
      (Fin.snoc (α := fun _ ↦ Label) l μ)
      (.snoc S' K' d hK' comap_K' comap_weightedSectionIdeal' σ' s' actZ'
        isCobordantBlowup' smul_comp_σ' smul_s' hZ' hactZ')
      (Fin.snoc (α := fun _ ↦ Label) l' μ) h' := by
  subst eK
  exact .keep H comap_ne_top μ h' comp_σ appTop_s

private theorem comp_aux {k : Type u} [Field k]
    {B W B' Y B'' Y' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    {sB'' : B'' ⟶ Spec (.of k)} {DB'' : Mori.Divisor B''} {fY' : Y' ⟶ B''}
    {DY' : Y'.IdealSheafData}
    {g : Y ⟶ W} {g' : Y' ⟶ Y}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (torus k m).X (Over.mk (fZ ≫ sB'))}
    {t : Fin m → Γ(Z, ⊤)} {S' : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X}
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) :
    ∀ {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B'} {DZ₁ : Z₁.IdealSheafData}
      {actZ₁ : ModObj (torus k m₁).X (Over.mk (fZ₁ ≫ sB'))} {t₁ : Fin m₁ → Γ(Z₁, ⊤)}
      {S₁ : CobordantSequence sB' DB' fY DY m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁} {L : Fin m₁ → Label}
      {p : ℕ} {Z' : Scheme.{u}} {fZ' : Z' ⟶ B''} {DZ' : Z'.IdealSheafData}
      {actZ' : ModObj (torus k p).X (Over.mk (fZ' ≫ sB''))}
      {t' : Fin p → Γ(Z', ⊤)}
      {S'' : CobordantSequence sB'' DB'' fY' DY' p Z' fZ' DZ' actZ' t'}
      {l'' : Fin p → Label} {h'' : Z' ⟶ Z₁} (κ : Z₁ ⟶ X)
      (e : (⟨_, _, _, _, _, _, S₁⟩ : Packed sB' DB' fY DY) = ⟨_, _, _, _, _, _, S'⟩)
      (hL : HEq L l') (hκ : HEq κ h)
      (H' : CobordantSequence.IsReducedPullback g' S₁ L S'' l'' h''),
      CobordantSequence.IsReducedPullback (g' ≫ g) S l S'' l'' (h'' ≫ κ) := by
  induction H with
  | nil hW hY =>
    intro m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁ S₁ L p Z' fZ' DZ' actZ' t' S'' l'' h'' κ e hL hκ H'
    cases H' with
    | nil hW' hY' =>
      obtain rfl := eq_of_heq hκ
      exact .nil hW hY'
    | keep =>
      have := congrArg snocData e
      cases this
    | delete =>
      have := congrArg snocData e
      cases this
  | delete H hK μ h₁ hc hs ih =>
    intro m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁ S₁ L p Z' fZ' DZ' actZ' t' S'' l'' h'' κ e hL hκ H'
    cases e
    obtain rfl := eq_of_heq hL
    obtain rfl := eq_of_heq hκ
    refine .delete (ih _ rfl HEq.rfl HEq.rfl H') ?_ μ (h'' ≫ κ) ?_ ?_
    · rw [Scheme.IdealSheafData.comap_comp, hK, Scheme.IdealSheafData.comap_top]
    · rw [Category.assoc, hc]
    · rw [Scheme.Hom.comp_appTop]
      simp [hs]
  | keep H hK μ h₁ hc hs ih =>
    intro m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁ S₁ L p Z' fZ' DZ' actZ' t' S'' l'' h'' κ e hL hκ H'
    cases H' with
    | nil hW' hY' =>
      have := congrArg snocData e
      cases this
    | keep H0' hne' μ' h₂ hc' hs' =>
      have := congrArg snocData e
      simp only [snocData, Option.some.injEq] at this
      cases this
      obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 (eq_of_heq hL)
      obtain rfl := eq_of_heq hκ
      refine keep' _ _ ?_ (ih _ rfl HEq.rfl HEq.rfl H0') ?_ μ' _ ?_ ?_
      · exact (Scheme.IdealSheafData.comap_comp _ _ _).symm
      · exact hne'
      · rw [Category.assoc, hc, ← Category.assoc, hc', Category.assoc]
      · rw [Scheme.Hom.comp_appTop]
        simp [hs, hs']
    | delete H0' hK' μ' h₂ hc' hs' =>
      have := congrArg snocData e
      simp only [snocData, Option.some.injEq] at this
      cases this
      obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 (eq_of_heq hL)
      obtain rfl := eq_of_heq hκ
      refine .delete (ih _ rfl HEq.rfl HEq.rfl H0') ?_ _ _ ?_ ?_
      · rw [Scheme.IdealSheafData.comap_comp]
        exact hK'
      · rw [Category.assoc, hc, ← Category.assoc, hc']
      · rw [Scheme.Hom.comp_appTop]
        simp [hs, hs']

/-- Reduced pullbacks compose: if `(S', l')` is the reduced pullback of `(S, l)` along
`g : Y ⟶ W` with last morphism `h`, and `(S'', l'')` is the reduced pullback of `(S', l')` along
`g' : Y' ⟶ Y` with last morphism `h'`, then `(S'', l'')` is the reduced pullback of `(S, l)` along
`g' ≫ g`, with last morphism `h' ≫ h`. -/
@[mmp "lem_tzn1_al_reduced_pullback_compose"]
public theorem CobordantSequence.IsReducedPullback.comp {k : Type u} [Field k]
    {B W B' Y B'' Y' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    {sB'' : B'' ⟶ Spec (.of k)} {DB'' : Mori.Divisor B''} {fY' : Y' ⟶ B''}
    {DY' : Y'.IdealSheafData}
    {g : Y ⟶ W} {g' : Y' ⟶ Y}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB'))}
    {t : Fin m → Γ(Z, ⊤)} {S' : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X}
    {p : ℕ} {Z' : Scheme.{u}} {fZ' : Z' ⟶ B''} {DZ' : Z'.IdealSheafData}
    {actZ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) p).X
      (Over.mk (fZ' ≫ sB''))}
    {t' : Fin p → Γ(Z', ⊤)} {S'' : CobordantSequence sB'' DB'' fY' DY' p Z' fZ' DZ' actZ' t'}
    {l'' : Fin p → Label} {h' : Z' ⟶ Z}
    (H : IsReducedPullback g S l S' l' h) (H' : IsReducedPullback g' S' l' S'' l'' h') :
    IsReducedPullback (g' ≫ g) S l S'' l'' (h' ≫ h) :=
  comp_aux H h rfl HEq.rfl HEq.rfl H'

end MMP

end
