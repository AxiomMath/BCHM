module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.TrivialTorusFactor
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealStable
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleActionAux
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.EulerDerivationAux

/-!
# The extended centre at a kept index of a reduced pullback

Let `σ = (W_i, T_i, K_i^{1/d_i}, λ_i)_{i<n}` be a labelled cobordant sequence on a log smooth
`B`-scheme `(W, D_W, f)`, let `g : Y → W` be smooth, with `Y` the log smooth `B`-scheme
`(Y, g⁻¹(D_W)_red, g ≫ f)`, and suppose that the recursion of the reduced pullback `g^*σ`
(`CobordantSequence.IsReducedPullback`) has been carried out up to stage `i`, giving the stage
`Y^{(i)}` with its torus `T^Y_i` and the morphism `h_i : Y^{(i)} → W_i`. Put
`K'_i = K_i 𝒪_{Y^{(i)}}`, the extension along `h_i`. Then `(K'_i, d_i)` is a centre on `Y^{(i)}`
(`IsToroidalCentre`), and `K'_i` and all its ideals of sections `J_e(K'_i, d_i)`
(`weightedSectionIdeal`) are `T^Y_i`-stable. These are the first two conditions for the reduced
pullback to be defined at the index `i`.

## Main results

* `CobordantSequence.IsReducedPullback.isToroidalCentre_comap_of_smooth`: along a smooth
  morphism, the extension `K.comap h` of a `T_i`-stable centre `(K, d)` on the last stage `W_i` to
  the last stage `Y^{(i)}` of the reduced pullback is a centre, and it and all `J_e(K.comap h, d)`
  are stable under the torus of `Y^{(i)}`.

## Implementation notes

* The truncation `σ_{<i}` and its reduced pullback are given as `IsReducedPullback g S l S' l' h`,
  with `S` of length `n` (the index `i` above) ending at `X = W_i`, as in
  `CobordantSequence.IsReducedPullback.exists_iso_pullback_of_smooth`. The next step of `σ` enters
  only through its centre `(K, d)` on `X` and the `T_i`-stability of `K`, the field `comap_K` of
  `CobordantSequence.snoc`; these are the hypotheses.
* Włodarczyk assumes the index `i` is kept, `K.comap h ≠ ⊤`. The conclusion also holds when
  `K.comap h = ⊤`, since then `V(K.comap h)` is empty, so this hypothesis is omitted.
* `T`-stability of an ideal sheaf `I` on a scheme with torus action `act` is the equality
  `act⁻¹ I = pr⁻¹ I` of preimages along the action and the projection, as in
  `CobordantSequence.snoc`.
* Włodarczyk works over `ℂ`; here the base field is any field of characteristic zero, the
  hypothesis under which centres descend from trivial torus factors
  (`IsToroidalCentre.of_comap_snd_torus`).

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- Every scheme of a cobordant sequence is log smooth. -/
private theorem seq_isLogSmoothOver {k : Type u} [Field k] {B W : Scheme.{u}}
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

/-- The torus action of a cobordant sequence is an action over `B`. -/
private theorem seq_smul_comp {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    act.smul.left ≫ fX = (snd _ (Over.mk (fX ≫ sB))).left ≫ fX := by
  cases S with
  | nil hW => simp [ModObj.smul]
  | snoc _ _ _ _ _ _ _ _ _ _ _ _ _ hact' => exact hact'.smul_comp

/-- The torus `𝔾ₘᵉ` is smooth over `Spec k`. -/
private theorem smooth_tor_hom {k : Type u} [Field k] (e : ℕ) :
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

/-- Stability of the ideals of sections for the torus `𝔾ₘⁿ`, a group object whose monoid structure
is the given one. -/
private theorem stable_aux {S : Scheme.{u}} (G : Over S) [m : MonObj G]
    (hG : ∃ g : GrpObj G, g.toMonObj = m) [Smooth G.hom] (X : Over S) [ModObj G X]
    {K : X.left.IdealSheafData}
    (hK : K.comap (ModObj.smul (M := G) (X := X)).left = K.comap (snd G X).left)
    {d : ℕ} (hd : 0 < d) (e : ℤ) :
    (weightedSectionIdeal K d e).comap (ModObj.smul (M := G) (X := X)).left =
      (weightedSectionIdeal K d e).comap (snd G X).left := by
  obtain ⟨g, rfl⟩ := hG
  exact comap_smul_weightedSectionIdeal_eq_comap_snd G X hK hd e

/-- Transport of the centre `K.comap q` on the fibre product `P` along the isomorphism
`E ⊗ Zo ≅ Zo ⊗ E ≅ P`. -/
private theorem transport_core {k : Type u} [Field k] {B X Z P : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {fX : X ⟶ B} {DX : X.IdealSheafData} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {T E : Over (Spec (.of k))} [MonObj T] [ModObj T (Over.mk (fX ≫ sB))]
    (hsmX : (ModObj.smul (M := T) (X := Over.mk (fX ≫ sB))).left ≫ fX =
      (snd T (Over.mk (fX ≫ sB))).left ≫ fX)
    {K : X.IdealSheafData} {d : ℕ} (hK : IsToroidalCentre sB DB fX DX K d)
    (comap_K : K.comap (ModObj.smul (M := T) (X := Over.mk (fX ≫ sB))).left =
      K.comap (snd T (Over.mk (fX ≫ sB))).left)
    (h : Z ⟶ X) (hfZ : h ≫ fX = fZ) (q : P ⟶ X) [Smooth q] (δ : E ⟶ T)
    (α : (Over.mk (fZ ≫ sB) ⊗ E).left ≅ P)
    (hq : α.hom ≫ q = (lift (snd (Over.mk (fZ ≫ sB)) E ≫ δ)
      (fst (Over.mk (fZ ≫ sB)) E ≫ Over.homMk (U := Over.mk (fZ ≫ sB))
        (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ])) ≫
        ModObj.smul (M := T) (X := Over.mk (fX ≫ sB))).left)
    (hbd : (DX.comap q).radical.comap α.hom = DZ.comap (fst (Over.mk (fZ ≫ sB)) E).left)
    (hKK : (K.comap q).comap α.hom = (K.comap h).comap (fst (Over.mk (fZ ≫ sB)) E).left) :
    IsToroidalCentre sB DB ((snd E (Over.mk (fZ ≫ sB))).left ≫ fZ)
      (DZ.comap (snd E (Over.mk (fZ ≫ sB))).left).radical
      ((K.comap h).comap (snd E (Over.mk (fZ ≫ sB))).left) d := by
  let sw : E ⊗ Over.mk (fZ ≫ sB) ⟶ Over.mk (fZ ≫ sB) ⊗ E :=
    lift (snd E (Over.mk (fZ ≫ sB))) (fst E (Over.mk (fZ ≫ sB)))
  have hsw_fst : sw ≫ fst (Over.mk (fZ ≫ sB)) E = snd E (Over.mk (fZ ≫ sB)) := lift_fst _ _
  haveI hsw : IsIso sw :=
    ⟨lift (snd (Over.mk (fZ ≫ sB)) E) (fst (Over.mk (fZ ≫ sB)) E),
      by apply CartesianMonoidalCategory.hom_ext <;> simp [sw],
      by apply CartesianMonoidalCategory.hom_ext <;> simp [sw]⟩
  haveI : IsIso sw.left := inferInstance
  have hfst : sw.left ≫ (fst (Over.mk (fZ ≫ sB)) E).left = (snd E (Over.mk (fZ ≫ sB))).left := by
    rw [← Over.comp_left, hsw_fst]
  have e1 : (DX.comap q).radical.comap (sw.left ≫ α.hom) =
      DZ.comap (snd E (Over.mk (fZ ≫ sB))).left := by
    rw [Scheme.IdealSheafData.comap_comp, hbd, ← Scheme.IdealSheafData.comap_comp, hfst]
  have e2 : (K.comap q).comap (sw.left ≫ α.hom) =
      (K.comap h).comap (snd E (Over.mk (fZ ≫ sB))).left := by
    rw [Scheme.IdealSheafData.comap_comp, hKK, ← Scheme.IdealSheafData.comap_comp, hfst]
  have e3 : (sw.left ≫ α.hom) ≫ q ≫ fX = (snd E (Over.mk (fZ ≫ sB))).left ≫ fZ := by
    have h1 : α.hom ≫ q ≫ fX = (fst (Over.mk (fZ ≫ sB)) E).left ≫ fZ := by
      rw [← Category.assoc, hq, Over.comp_left, Category.assoc, hsmX, ← Category.assoc,
        ← Over.comp_left, lift_snd, Over.comp_left, Category.assoc]
      simp [hfZ]
    rw [Category.assoc, h1, ← Category.assoc, hfst]
  haveI : Smooth (sw.left ≫ α.hom) := inferInstance
  have hc := (hK.comap_of_smooth q).comap_of_smooth (sw.left ≫ α.hom)
  rw [e1, e2, e3] at hc
  exact hc

/-- Stability of `K.comap h` under the torus of `Zo`, from the equivariance of `h`. -/
private theorem stable_core {S : Scheme.{u}} {Tz T Zo Xo : Over S} [MonObj Tz] [MonObj T]
    [ModObj Tz Zo] [ModObj T Xo] (κ : Tz ⟶ T) (hO : Zo ⟶ Xo)
    (hsm : ModObj.smul (M := Tz) (X := Zo) ≫ hO = (κ ⊗ₘ hO) ≫ ModObj.smul (M := T) (X := Xo))
    {K : Xo.left.IdealSheafData}
    (comap_K : K.comap (ModObj.smul (M := T) (X := Xo)).left = K.comap (snd T Xo).left) :
    (K.comap hO.left).comap (ModObj.smul (M := Tz) (X := Zo)).left =
      (K.comap hO.left).comap (snd Tz Zo).left := by
  have h1 := congrArg (fun x => x.left) hsm
  simp only [Over.comp_left] at h1
  have h2 : (κ ⊗ₘ hO).left ≫ (snd T Xo).left = (snd Tz Zo).left ≫ hO.left := by
    rw [← Over.comp_left, tensorHom_snd, Over.comp_left]
  rw [← Scheme.IdealSheafData.comap_comp, h1, Scheme.IdealSheafData.comap_comp, comap_K,
    ← Scheme.IdealSheafData.comap_comp, h2, Scheme.IdealSheafData.comap_comp]

/-- **The centre at a kept index.** Let `S` be a cobordant sequence of length `n` on
`(W, D_W, f)` ending at `X = W_n` with labels `l`, `g : Y ⟶ W` smooth, and
`IsReducedPullback g S l S' l' h` its reduced pullback, a sequence `S'` on
`(Y, g⁻¹(D_W)_red, g ≫ f)` ending at `Z = Y^{(n)}` with `h : Z ⟶ X`. If `(K, d)` is a centre on
`X` and `K` is stable under the torus `T_n` acting on `X`, then `(K 𝒪_Z, d) = (K.comap h, d)` is
a centre on `Z`, and `K.comap h` and all `J_e(K.comap h, d)` are stable under the torus acting on
`Z`. -/
@[mmp "lem_tzn1_al_smooth_pullback_defined_centre"]
public theorem CobordantSequence.IsReducedPullback.isToroidalCentre_comap_of_smooth
    {k : Type u} [Field k] [CharZero k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {g : Y ⟶ W} [Smooth g]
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
    (H : IsReducedPullback g S l S' l' h) {K : X.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB fX DX K d)
    (comap_K : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left) :
    IsToroidalCentre sB DB fZ DZ (K.comap h) d ∧
      (K.comap h).comap actZ.smul.left =
        (K.comap h).comap (snd _ (Over.mk (fZ ≫ sB))).left ∧
      ∀ e : ℤ, (weightedSectionIdeal (K.comap h) d e).comap actZ.smul.left =
        (weightedSectionIdeal (K.comap h) d e).comap (snd _ (Over.mk (fZ ≫ sB))).left := by
  set σW : X ⟶ W := CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
    (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S with hσW
  haveI hsq : Smooth (Limits.pullback.fst σW g) := inferInstance
  have key := H.exists_iso_pullback_of_smooth (Limits.pullback.fst σW g)
    (Limits.pullback.snd σW g) (IsPullback.of_hasPullback _ _)
  obtain ⟨hfZ, e, hme, κ, δ, α, hκ, hδ, hiso, hsm, hp, hq, hι, hbd, hKK⟩ := key
  have hZ := seq_isLogSmoothOver S'
  have hsmX := seq_smul_comp S
  have hst := stable_core κ _ hsm comap_K
  haveI := smooth_tor_hom (k := k) m
  exact ⟨IsToroidalCentre.of_comap_snd_torus hZ e
    (transport_core hsmX hK comap_K h hfZ (Limits.pullback.fst σW g) δ α hq hbd
      (hKK K comap_K)), hst, fun ee =>
    stable_aux _ (Helpers_lem_tzn1_cb_simple_stabilizers.exists_grpObj_torus k m)
      (Over.mk (fZ ≫ sB)) hst hK.pos ee⟩

end MMP

end
