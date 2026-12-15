module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Equivariance
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealStable
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleActionAux
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.EulerDerivationAux

/-!
# Stable ideals along reduced pullbacks

Let `S` be a cobordant sequence with labels `l` of length `n` on a log smooth `B`-scheme `W`, with
last stage `X = W_n` carrying the action of the torus `T_n`, let `g : Y ⟶ W` be a morphism over `k`
from a log smooth `B'`-scheme, and let `S'`, ending at `Z = Y^{(m)}` with the action of its torus
`T^Y_m` and last morphism `h : Z ⟶ X`, be the reduced pullback `g^* S`
(`CobordantSequence.IsReducedPullback`): an index `i` is kept when the pullback `K'_i` to
`Y^{(i)}` of the `i`-th centre of `S` is not the unit ideal, and deleted otherwise. Then `h` is
equivariant along the inclusion `ι : T^Y_m → T_n` of the factors of the kept indices (the factors
of the deleted indices being `1`): `h (t · z) = ι(t) · h(z)`. Consequently, for every `T_n`-stable
ideal `K` on `X`, the extension `K 𝒪_Z` and all its ideals of sections `J_e(K 𝒪_Z, d)`, `d ≥ 1`,
are `T^Y_m`-stable.

The equivariance is proved by induction on `i`, for the morphisms `h_i : Y^{(i)} ⟶ W_i`: at a
kept index both sides of `h_i (t · z) = ι(t) · h_i(z)`, composed with the blow-down map
`W_i ⟶ W_{i-1}`, agree by the equivariance of `h_{i-1}`, and they pull the exceptional coordinate
of `W_i` back to the same non-zero-divisor; at a deleted index both sides lie over `W_{i-1}` and
pull the exceptional coordinate back to `1`.

## Main results

* `CobordantSequence.IsReducedPullback.exists_isMonHom_smul_comp_eq`: the last morphism of a
  reduced pullback is a morphism over `k`, equivariant along a monoid morphism of the tori, and
  extensions of stable ideals, together with their ideals of sections, are stable.

## Implementation notes

* Tori are the iterated products `𝔾ₘ^n` in `Over (Spec k)` used for cobordant sequences, and
  actions are `CategoryTheory.ModObj` structures, as in `CobordantSequence`. Stability of an
  ideal `K` is the equality `K.comap act = K.comap pr`, as for the centres of a cobordant sequence,
  and the extension `K 𝒪_Z` is `K.comap h`.
* The equivariance is a statement about morphisms over `k`, so `g` is assumed to be a morphism over
  `k`; that `h` is then one over `k` is part of the statement of
  `CobordantSequence.IsReducedPullback.exists_isMonHom_smul_comp_eq`.
* The inclusion `ι` of the kept factors is not a separate definition: that theorem asserts the
  existence of a monoid morphism `ι : T^Y_m ⟶ T_n` along which `h` is equivariant, and `ι` is built
  by induction on `i`, as `ι ▷ 𝔾ₘ` at a kept index and as `(ι, 1)` at a deleted one.
* Neither the labelling of `S` nor log smoothness beyond that carried by `S` and `S'` is used, and
  the ideals are arbitrary ideal sheaves: no coherence hypothesis is needed.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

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

/-- Stability of the ideals of sections for a smooth group object whose monoid structure is the
given one. -/
private theorem comap_weightedSectionIdeal_eq_of_grpObj {S : Scheme.{u}} (G : Over S)
    [m : MonObj G] (hG : ∃ g : GrpObj G, g.toMonObj = m) [Smooth G.hom] (X : Over S)
    [ModObj G X] {K : X.left.IdealSheafData}
    (hK : K.comap (ModObj.smul (M := G) (X := X)).left = K.comap (snd G X).left)
    {d : ℕ} (hd : 0 < d) (e : ℤ) :
    (weightedSectionIdeal K d e).comap (ModObj.smul (M := G) (X := X)).left =
      (weightedSectionIdeal K d e).comap (snd G X).left := by
  obtain ⟨g, rfl⟩ := hG
  exact comap_smul_weightedSectionIdeal_eq_comap_snd G X hK hd e

/-- The extension of a stable ideal along an equivariant morphism is stable. -/
private theorem comap_comap_smul_eq_of_equivariant {S : Scheme.{u}} {Tz T Zo Xo : Over S}
    [MonObj Tz] [MonObj T] [ModObj Tz Zo] [ModObj T Xo] (κ : Tz ⟶ T) (hO : Zo ⟶ Xo)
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

/-- The unit of `𝔾ₘ` pulls the coordinate `λ⁻¹` back to `1`. -/
private theorem one_left_appTop_T_neg_one (k : Type u) [Field k] :
    (MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) = 1 := by
  have h1 := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (Bialgebra.counitAlgHom k k[T;T⁻¹]).toRingHom)) (T (-1))
  simp only [CommRingCat.comp_apply] at h1
  have h2 : Bialgebra.counitAlgHom k k[T;T⁻¹] (T (-1)) = 1 := by
    rw [Bialgebra.counitAlgHom_apply]
    exact AddMonoidAlgebra.counit_single _ _
  refine Eq.trans h1.symm ?_
  show (Scheme.ΓSpecIso (.of k)).inv (Bialgebra.counitAlgHom k k[T;T⁻¹] (T (-1))) = 1
  rw [h2, map_one]

/-- **Equivariance at a deleted index.** Let `h : Z ⟶ X` be a morphism over `k`, equivariant along
`κ : G' ⟶ G`, let `σ : X' ⟶ X` be a cobordant blow-up with exceptional coordinate `s` and the
lifted action `actX'` of `G × 𝔾ₘ`, and let `h' : Z ⟶ X'` satisfy `σ ∘ h' = h` and `h'^* s = 1`.
Then `h'` is equivariant along `(κ, 1) : G' ⟶ G × 𝔾ₘ`. -/
private theorem smul_comp_eq_of_appTop_eq_one {k : Type u} [Field k]
    {X Z X' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {G G' : Over (Spec (.of k))} [MonObj G] [MonObj G'] (κ : G' ⟶ G)
    (actX : ModObj G (Over.mk pX)) (actZ : ModObj G' (Over.mk pZ))
    (h : Over.mk pZ ⟶ Over.mk pX) (hh : actZ.smul ≫ h = (κ ⊗ₘ h) ≫ actX.smul)
    {K : X.IdealSheafData} {d : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    (hσ : IsCobordantBlowup pX K d σ s)
    (actX' : ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)))
    (hσX' : actX'.smul.left ≫ σ =
      ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
        actX.smul).left)
    (hsX' : actX'.smul.left.appTop s =
      (fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ ≫ pX))).left.appTop s)
    (h' : Over.mk pZ ⟶ Over.mk (σ ≫ pX)) (hσh : h'.left ≫ σ = h.left)
    (hs : h'.left.appTop s = 1) :
    actZ.smul ≫ h' =
      (lift κ (toUnit G' ≫ MonObj.one) ⊗ₘ h') ≫ actX'.smul := by
  set ι' : G' ⟶ G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) :=
    lift κ (toUnit G' ≫ MonObj.one) with hι'
  have hhσ : h' ≫ (Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ (by simp)) = h := by
    ext
    simp [hσh]
  have hT : (ι' ⊗ₘ h') ≫ (fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
      Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ (by simp)) = κ ⊗ₘ h := by
    rw [tensorHom_comp_tensorHom, hhσ, hι', lift_fst]
  have e1 : actZ.smul.left ≫ h.left = ((κ ⊗ₘ h) ≫ actX.smul).left := by
    rw [← Over.comp_left, hh]
  have h1 : (actZ.smul.left ≫ h'.left).appTop s = 1 := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hs, map_one]
  have e3 : (ι' ⊗ₘ h') ≫ fst (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (σ ≫ pX)) ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) =
      fst G' (Over.mk pZ) ≫ toUnit G' ≫ MonObj.one := by
    rw [tensorHom_fst_assoc, hι', lift_snd]
  have e4 : (ι' ⊗ₘ h') ≫ snd (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (σ ≫ pX)) = snd G' (Over.mk pZ) ≫ h' :=
    tensorHom_snd _ _
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left]
  refine hσ.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, hσh, e1, Category.assoc, hσX', ← Over.comp_left, ← Category.assoc, hT]
  · have a3 : ∀ x, (ι' ⊗ₘ h').left.appTop
        ((fst (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)) ≫
          snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop x) =
        (fst G' (Over.mk pZ) ≫ toUnit G' ≫ MonObj.one).left.appTop x := by
      intro x
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, e3]
    have a4 : ∀ x, (ι' ⊗ₘ h').left.appTop
        ((snd (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))).left.appTop
          x) = (snd G' (Over.mk pZ)).left.appTop (h'.left.appTop x) := by
      intro x
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, e4,
        Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    have a5 : (fst G' (Over.mk pZ) ≫ toUnit G' ≫
        MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) = 1 := by
      calc _ = (fst G' (Over.mk pZ)).left.appTop ((toUnit G').left.appTop
            ((MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
              ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))))) := rfl
        _ = 1 := by rw [one_left_appTop_T_neg_one, map_one, map_one]
    rw [h1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hsX', map_mul, a4, hs, map_one,
      mul_one]
    exact ((a3 _).trans a5).symm
  · intro O
    rw [h1]
    have e : ∀ {Y : Scheme.{u}} (O : Y.Opens), ((1 : Γ(Y, ⊤)) |_ O) = 1 := fun _ =>
      map_one ((_ : Scheme).presheaf.map (homOfLE le_top).op).hom
    rw [e]
    exact one_mem _

/-- **Equivariance of the last morphism of a reduced pullback.** -/
private theorem exists_isMonHom_smul_comp_eq_aux
    {k : Type u} [Field k] {B W B' Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    {g : Y ⟶ W} (hg : g ≫ f ≫ sB = fY ≫ sB')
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
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) :
    ∃ hh : h ≫ fX ≫ sB = fZ ≫ sB',
      ∃ ι : (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X ⟶
        (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X,
        IsMonHom ι ∧
        actZ.smul ≫ (Over.homMk h hh : Over.mk (fZ ≫ sB') ⟶ Over.mk (fX ≫ sB)) =
          (ι ⊗ₘ (Over.homMk h hh : Over.mk (fZ ≫ sB') ⟶ Over.mk (fX ≫ sB))) ≫ act.smul := by
  induction H with
  | nil hW hY =>
    refine ⟨hg, 𝟙 _, inferInstance, ?_⟩
    show (λ_ _).hom ≫ _ = (𝟙 _ ⊗ₘ _) ≫ (λ_ _).hom
    rw [id_tensorHom, leftUnitor_naturality]
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K comap_wsi X' σ s act'
      isCB smul_comp_σ smul_s hX' hact' hK' comap_K' comap_wsi' Z' σ' s' actZ' isCB'
      smul_comp_σ' smul_s' hZ' hactZ' H hne μ h' comp_σ appTop_s ih =>
    obtain ⟨hh, ι, hι, heq⟩ := ih
    obtain ⟨inst, -, hσ⟩ := isCB
    obtain ⟨inst', -, hσ'⟩ := isCB'
    have hh' : h' ≫ (σ ≫ fX) ≫ sB = (σ' ≫ fZ) ≫ sB' := by
      simp only [Category.assoc]
      rw [← Category.assoc h' σ, comp_σ, Category.assoc, hh]
    refine ⟨hh', ι ▷ _, inferInstance, ?_⟩
    exact IsCobordantBlowup.smul_comp_eq_of_comp_eq ι act actZ (Over.homMk h hh) heq hσ act'
      smul_comp_σ smul_s hσ' actZ' smul_comp_σ' smul_s' (Over.homMk h' hh') comp_σ appTop_s
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K comap_wsi X' σ s act'
      isCB smul_comp_σ smul_s hX' hact' H heq_top μ h' comp_σ appTop_s ih =>
    obtain ⟨hh, ι, hι, heq⟩ := ih
    obtain ⟨inst, -, hσ⟩ := isCB
    have hh' : h' ≫ (σ ≫ fX) ≫ sB = fZ ≫ sB' := by
      simp only [Category.assoc]
      rw [← Category.assoc h' σ, comp_σ, hh]
    refine ⟨hh', lift ι (toUnit _ ≫ MonObj.one), inferInstance, ?_⟩
    exact smul_comp_eq_of_appTop_eq_one ι act actZ (Over.homMk h hh) heq hσ act' smul_comp_σ
      smul_s (Over.homMk h' hh') comp_σ appTop_s

/-- **Stable ideals along reduced pullbacks.** Let `S` be a cobordant sequence with labels `l` on
`(W, D_W, f)` ending at `X` with the action `act` of `T_n`, `g : Y ⟶ W` a morphism over `k`, and
`IsReducedPullback g S l S' l' h` its reduced pullback, ending at `Z` with the action `actZ` of
`T^Y_m` and last morphism `h : Z ⟶ X`. Then `h` is a morphism over `k`, there is a monoid morphism
`ι : T^Y_m ⟶ T_n` with `h (t · z) = ι(t) · h(z)`, and for every `T_n`-stable ideal `K` on `X` the
extension `K.comap h` and all its ideals of sections `J_e(K.comap h, d)`, `d ≥ 1`, are
`T^Y_m`-stable. -/
@[mmp "lem_tzn1_al_general_blocks_pullback_stable"]
public theorem CobordantSequence.IsReducedPullback.exists_isMonHom_smul_comp_eq
    {k : Type u} [Field k] {B W B' Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    {g : Y ⟶ W} (hg : g ≫ f ≫ sB = fY ≫ sB')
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
    (H : IsReducedPullback g S l S' l' h) :
    ∃ hh : h ≫ fX ≫ sB = fZ ≫ sB',
      ∃ ι : (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X ⟶
        (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X,
        IsMonHom ι ∧
        -- `h (t · z) = ι(t) · h(z)`
        actZ.smul ≫ (Over.homMk h hh : Over.mk (fZ ≫ sB') ⟶ Over.mk (fX ≫ sB)) =
          (ι ⊗ₘ (Over.homMk h hh : Over.mk (fZ ≫ sB') ⟶ Over.mk (fX ≫ sB))) ≫ act.smul ∧
        -- extensions of `T_n`-stable ideals and their ideals of sections are `T^Y_m`-stable
        ∀ K : X.IdealSheafData,
          K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left →
          (K.comap h).comap actZ.smul.left =
              (K.comap h).comap (snd _ (Over.mk (fZ ≫ sB'))).left ∧
            ∀ d : ℕ, 0 < d → ∀ e : ℤ,
              (weightedSectionIdeal (K.comap h) d e).comap actZ.smul.left =
                (weightedSectionIdeal (K.comap h) d e).comap
                  (snd _ (Over.mk (fZ ≫ sB'))).left := by
  obtain ⟨hh, ι, hι, heq⟩ := exists_isMonHom_smul_comp_eq_aux hg H
  refine ⟨hh, ι, hι, heq, fun K hK => ?_⟩
  have hst := comap_comap_smul_eq_of_equivariant ι _ heq hK
  haveI := smooth_torus_hom (k := k) m
  exact ⟨hst, fun d hd e => comap_weightedSectionIdeal_eq_of_grpObj _
    (Helpers_lem_tzn1_cb_simple_stabilizers.exists_grpObj_torus k m)
    (Over.mk (fZ ≫ sB')) hst hd e⟩

end MMP

end
