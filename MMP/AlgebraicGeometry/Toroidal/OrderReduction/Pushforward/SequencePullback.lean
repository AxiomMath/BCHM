module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.RestrictedBaseChange
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.BaseChange
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Sequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequenceLabelled
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Stages
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.PullbackKeptStep
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.PullbackDeletedStep
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.PullbackRestrict
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DependsOnlyOnSections
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothDefined
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.ReducedPullback
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Compose
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.CentreEtaleDescent
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Compose
public import MMP.AlgebraicGeometry.Morphisms.VarietyFibreDimension
public import MMP.AlgebraicGeometry.Resolution.BlowupChartClosedImmersion
public import MMP.AlgebraicGeometry.Singularities.CyclicCover.Basic
public import MMP.AlgebraicGeometry.StalkValuationRing
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLift
public import MMP.RingTheory.RegularLocalRing.QuotientRegularIff

/-!
# Pushforward from a submanifold commutes with pullback

Let `(W, D_W, f)` be a log smooth `B`-scheme, `H ⊆ W` a `B`-submanifold of codimension `1`
(`IsSubmanifoldOverBase`), `τ` a cobordant sequence on `(H, (D_W ∩ H)_red, f|_H)` with labels `λ`,
and `i_*τ` its pushforward to `W` (`CobordantSequence.IsPushforward`). Let `g : Y ⟶ W` be a test
morphism (`IsTestMorphism`), `H_Y = V(𝓘_H 𝒪_Y)` and `g_H : H_Y ⟶ H` the restriction of `g`. Then
the reduced pullback of `i_*τ` along `g` (`CobordantSequence.IsReducedPullback`) is the pushforward
along `H_Y ⊆ Y` of the reduced pullback of `τ` along `g_H`: `g^*(i_*τ) = (i_Y)_*(g_H^*τ)`, labels
included.

## Main results

* `CobordantSequence.IsPushforward.exists_isReducedPullback_isPushforward`: for every reduced
  pullback `τ'` of `τ` along `g_H`, with labels `λ'`, there are a reduced pullback `(S₁, λ')` of
  `i_*τ` along `g` and a pushforward `S₂` of `τ'` along `H_Y` such that `(S₁, λ')` and `(S₂, λ')`
  are equal labelled sequences.

## Implementation notes

* The closed subscheme `H_Y = V(𝓘_H 𝒪_Y)` is the ideal sheaf `H.comap g`, and the restriction `g_H`
  is `AlgebraicGeometry.Scheme.IdealSheafData.subschemeMap` applied to
  `AlgebraicGeometry.Scheme.IdealSheafData.le_map_comap`. As in `IsSubmanifoldOverBase`, the
  boundary of `H_Y` is `(D_Y ∩ H_Y)_red` and its structure morphism is `f_Y|_{H_Y}`.
* Both the reduced pullback and the pushforward are relations, as their constructions involve the
  choice of cobordant blow-ups (and of pushforwards of centres), each determined up to unique
  isomorphism. The equality `g^*(i_*τ) = (i_Y)_*(g_H^*τ)` is stated as: for any realization `τ'` of
  `g_H^*τ`, with labels `λ'`, some realization `(S₁, λ')` of `g^*(i_*τ)` and some realization `S₂`
  of `(i_Y)_*τ'` are equal labelled sequences. In particular the two sequences have the same
  length, that is, the same steps are deleted on both sides.
* Equality of labelled sequences is the relation used in `equivariantValue`, written out by the
  recursor of `CobordantSequence`: same length and labels and, recursively, the same ideals of
  sections `J_e(K_i, d_i)` (`weightedSectionIdeal`) for all `e`, on stages identified by
  isomorphisms over the previous ones matching the exceptional coordinates. The centres themselves
  need not agree: along a base change the pulled-back centre `K_k 𝒪_{Y_k}` of `g^*(i_*τ)` need not
  be integrally closed, while the centre `J_d(K'', d)` of a step of `(i_Y)_*(g_H^*τ)` is. For
  instance, let `B = 𝔸²` with coordinates `u₁, u₂` and boundary the axes, `W = B × 𝔸²` with
  coordinates `y, z`, `H = V(y)`, `τ` the one-step sequence on `H` with centre `(z², u₁u₂)` and
  `d = 2`, and `g` the base change along the blow-up of the origin of `B`; in the chart
  `u₁ = x, u₂ = xv`, `zxv` is integral over `K''` for every pushforward `K''` of the pulled-back
  centre, but does not lie in `K_0 𝒪_{W''}`.
* `(τ, λ)` is a labelled cobordant sequence (`CobordantSequence.IsLabelling`): the labels are
  strictly decreasing and no centre of `τ` is the unit ideal. Then no centre of the pushforward
  `i_*τ` is the unit ideal either, since a centre `K` of `i_*τ` is the unit ideal exactly when the
  centre of `τ` it pushes forward is. Along a base change the reduced pullback of a sequence with a
  unit centre need not be the base change of its stages, so the hypothesis is needed there.
* Base changes along base modifications are taken over an algebraically closed field of
  characteristic zero, as in `IsSubmanifoldOverBase.isNormalizedBaseChange_comap`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section PushforwardPullbackAux

open EvIso

variable {k : Type u} [Field k]

/-- The last stage of a cobordant sequence is log smooth. -/
private theorem ppAux_ls_last {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData} {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogSmoothOver sB DB fX DX := by
  cases S with
  | nil hW => exact hW
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX' hact' => exact hX'

/-- The base of a cobordant sequence is log smooth. -/
private theorem ppAux_ls_base {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData} {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogSmoothOver sB DB f DW := by
  induction S with
  | nil hW => exact hW
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX' hact' ih => exact ih

/-- If `(K, d)` is a pushforward of `(K_H, d)`, so is `(J_d(K, d), d)`. -/
private theorem ppAux_isCentrePushforward_J {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW H : W.IdealSheafData}
    {KH : H.subscheme.IdealSheafData} {K : W.IdealSheafData} {d : ℕ}
    (hK : IsCentrePushforward sB DB f DW H KH K d) :
    IsCentrePushforward sB DB f DW H KH (weightedSectionIdeal K d d) d := by
  have hd := hK.isToroidalCentre.pos
  obtain ⟨h1, h2, -⟩ := weightedSectionIdeal_weightedSectionIdeal_and_isCobordantBlowup_iff
    sB DB f DW K hd
  refine ⟨h2.2 hK.isToroidalCentre, ?_, fun e => ?_⟩
  · rw [h1 1]; exact hK.le_weightedSectionIdeal_one
  · rw [PushforwardDescentAux.weightedSectionIdeal_comap_weightedSectionIdeal _ K hd]
    exact hK.weightedSectionIdeal_comap e

private theorem ppAux_comap_iso_eq_top {X Y : Scheme.{u}} (φ : X ≅ Y) (I : Y.IdealSheafData) :
    I.comap φ.hom = ⊤ ↔ I = ⊤ := by
  refine ⟨fun h => ?_, fun h => by rw [h, Scheme.IdealSheafData.comap_top]⟩
  have : (I.comap φ.hom).comap φ.inv = I := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  rw [← this, h, Scheme.IdealSheafData.comap_top]

/-- The extension of a pushforward centre is the unit ideal exactly when that of the centre it
pushes forward is. -/
private theorem ppAux_keepdel_iff {B W Y Z T : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW H' : W.IdealSheafData} {KH : T.IdealSheafData}
    {K : W.IdealSheafData} {d : ℕ} (ε : H'.subscheme ≅ T)
    (hK : IsCentrePushforward sB DB f DW H' (KH.comap ε.hom) K d) (h : Y ⟶ W) (hZ : Z ⟶ T)
    (φ : (H'.comap h).subscheme ≅ Z)
    (hφ : φ.hom ≫ hZ = (H'.comap h).subschemeMap H' h (H'.le_map_comap h) ≫ ε.hom) :
    K.comap h = ⊤ ↔ KH.comap hZ = ⊤ := by
  rw [(hK.restrict_comap h).2.2]
  have : (KH.comap ε.hom).comap ((H'.comap h).subschemeMap H' h (H'.le_map_comap h)) =
      (KH.comap hZ).comap φ.hom := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hφ]
  rw [this]
  exact ppAux_comap_iso_eq_top φ _

/-- The main induction, over the derivation of the reduced pullback `A` of the pushforward `S`. -/
private theorem ppAux_main [CharZero k] {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {f : W ⟶ B}
    {DW H : W.IdealSheafData} (hH : IsSubmanifoldOverBase sB DB f DW H 1)
    {fY : Y ⟶ B'} {DY : Y.IdealSheafData} (g : Y ⟶ W)
    (hHY0 : IsSubmanifoldOverBase sB' DB' fY DY (H.comap g) 1)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s₀ : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s₀} {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (TorK k m).X (Over.mk (fZ ≫ sB'))} {t₀ : Fin m → Γ(Z, ⊤)}
    {A : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t₀} {lA : Fin m → Label} {h : Z ⟶ X}
    (H₁ : CobordantSequence.IsReducedPullback g S l A lA h) :
    ∀ {fS : X ⟶ B} {DS : X.IdealSheafData}
      {actS : ModObj (TorK k n).X (Over.mk (fS ≫ sB))} {sS : Fin n → Γ(X, ⊤)}
      (S_s : CobordantSequence sB DB f DW n X fS DS actS sS)
      (_ : (⟨n, X, fS, DS, actS, sS, S_s⟩ : Packed sB DB f DW) = ⟨n, X, fX, DX, act, s₀, S⟩)
      {XT : Scheme.{u}} {fXT : XT ⟶ B} {DXT : XT.IdealSheafData}
      {actXT : ModObj (TorK k n).X (Over.mk (fXT ≫ sB))} {sXT : Fin n → Γ(XT, ⊤)}
      (τ_a : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n XT fXT
        DXT actXT sXT)
      {H' : X.IdealSheafData} (e : H'.subscheme ≅ XT)
      (_ : CobordantSequence.IsPushforward H τ_a S_s H' e)
      {fXT' : XT ⟶ B} {DXT' : XT.IdealSheafData}
      {actXT' : ModObj (TorK k n).X (Over.mk (fXT' ≫ sB))} {sXT' : Fin n → Γ(XT, ⊤)}
      (τ_b : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n XT fXT'
        DXT' actXT' sXT')
      (_ : (⟨n, XT, fXT, DXT, actXT, sXT, τ_a⟩ :
          Packed sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical) =
        ⟨n, XT, fXT', DXT', actXT', sXT', τ_b⟩)
      {lτ : Fin n → Label} (_ : lτ = l)
      {m' : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B'} {DX₁ : X₁.IdealSheafData}
      {actX₁ : ModObj (TorK k m').X (Over.mk (fX₁ ≫ sB'))} {sX₁ : Fin m' → Γ(X₁, ⊤)}
      (τ' : CobordantSequence sB' DB' ((H.comap g).subschemeι ≫ fY)
        (DY.comap (H.comap g).subschemeι).radical m' X₁ fX₁ DX₁ actX₁ sX₁)
      {l' : Fin m' → Label} {hτ : X₁ ⟶ XT}
      (_ : CobordantSequence.IsReducedPullback ((H.comap g).subschemeMap H g (H.le_map_comap g))
        τ_b lτ τ' l' hτ),
      ∃ (hm : m = m'), HEq lA l' ∧
        ∃ (act₂ : ModObj (TorK k m').X (Over.mk (fZ ≫ sB'))) (t₂ : Fin m' → Γ(Z, ⊤))
          (S₂ : CobordantSequence sB' DB' fY DY m' Z fZ DZ act₂ t₂) (HY : Z.IdealSheafData)
          (e'' : HY.subscheme ≅ X₁),
        HEq act₂ actZ ∧ CobordantSequence.IsPushforward (H.comap g) τ' S₂ HY e'' ∧
        EqPay A lA S₂ l' (𝟙 Z) ∧ HY = H'.comap h ∧
        IsSubmanifoldOverBase sB' DB' fZ DZ HY 1 ∧ e''.hom ≫ fX₁ = HY.subschemeι ≫ fZ ∧
        DX₁.comap e''.hom = (DZ.comap HY.subschemeι).radical ∧
        ∀ hle : H' ≤ HY.map h, e''.hom ≫ hτ = HY.subschemeMap H' h hle ≫ e.hom := by
  induction H₁ with
  | nil hW hY =>
    intro fS DS actS sS S_s eS XT fXT DXT actXT sXT τ_a H' e hS fXT' DXT' actXT' sXT' τ_b eτ lτ
      hlτ m' X₂ fX₂ DX₂ actX₂ sX₂ τ' l' hτ hτ'
    cases hS with
    | nil hHl hWl =>
      cases hτ' with
      | nil hHl' hYl' =>
        exact ⟨rfl, HEq.rfl, _, _, .nil hY, H.comap g, Iso.refl _, HEq.rfl,
          CobordantSequence.IsPushforward.nil hYl' hY, rfl, rfl, hHY0, by simp, by simp,
          fun hle => by simp⟩
  | @keep n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ hK₁' cK₁' cJ₁' Z₁' σ₁' s₁' actZ₁' hCB₁' hσ₁'
      hs₁' hZ₁ hactZ₁ H₁ hne₁ μ₁ h₁' comp₁ app₁ ih =>
    intro fS DS actS sS S_s eS XT fXT DXT actXT sXT τ_a H' e hS fXT' DXT' actXT' sXT' τ_b eτ lτ
      hlτ m' X₂ fX₂ DX₂ actX₂ sX₂ τ' l' hτ hτ'
    cases hS with
    | @snoc n X fX DX actX sX τ₀ Y fY DY actY sY S₀ H'₀ e₀ hpf KH d hKH comapKH comapJH X'' σH sH
        actX' hcbH smulσH smulsH hX' hactX' K'' hK'' hK comapK comapJ Y' σW sW actY' hcbW smulσW
        smulsW hY' hactY' restrict e' g' hg he' hs =>
      have eS' := congrArg snocData eS
      simp only [snocData, Option.some.injEq] at eS'
      cases eS'
      cases hτ' with
      | @keep nT XT0 fXT0 DXT0 actT sT0 τ0 lT0 mT X20 fX20 DX20 actX20 t20 τ'0 l'0 hτ0 KH dT hKT
          cKT cJT XT' σH sH actT' hcbH smulσH smulsH hXT hactT hKZ cKZ cJZ X2' σZ sZ actX2'
          hcbZ smulσZ smulsZ hZ2 hactZ2 Hτ hneT μT hτ1 compT appT =>
        have eτ' := congrArg snocData eτ
        simp only [snocData, Option.some.injEq] at eτ'
        cases eτ'
        obtain ⟨hm₀, hlab₀, act₂₀, t₂₀, S₂₀, HY₀, e''₀, hact₀, hpf₂, hEq, hHYeq, hsub, hfX, hD, hmap⟩ :=
          ih S₁ rfl τ₀ e₀ hpf τ₀ rfl (Fin.snoc_inj.1 hlτ).1 τ'0 Hτ
        subst hHYeq
        subst hm₀
        have hlab := eq_of_heq hlab₀
        subst hlab
        have hact := eq_of_heq hact₀
        subst hact
        have hμ := (Fin.snoc_inj.1 hlτ).2
        subst hμ
        have hd : 0 < d₁ := hK₁'.pos
        have hSlog := ppAux_ls_last S₁
        have hYlog := ppAux_ls_last A₁
        have hZlog := ppAux_ls_last τ'0
        have hH'₀ : IsSubmanifoldOverBase sB DB fX₁ DX₁ H'₀ 1 :=
          (CobordantSequence.IsPushforward.stage_spec hH hpf).1
        have hKJ := ppAux_isCentrePushforward_J hK''
        obtain ⟨instσ, -, hσ⟩ := id hCB₁
        obtain ⟨instσ', hres', hσ'⟩ := id hCB₁'
        obtain ⟨instσH, -, hσH⟩ := id hcbH
        obtain ⟨instσZ, -, hσZ⟩ := id hcbZ
        have hcompε : e'.hom ≫ σH ≫ e₀.inv ≫ H'₀.subschemeι =
            (cobordantStrictTransform σ₁ s₁ H'₀).subschemeι ≫ σ₁ := by
          rw [← Category.assoc, he', Category.assoc, Iso.hom_inv_id_assoc]; exact hg
        obtain ⟨⟨P, -⟩, ⟨hstrict, hsubm⟩, φ₁, hφ₁σ, hφ₁s, hφ₁D, hφ₁h⟩ :=
          IsCentrePushforward.comap_cobordantBlowup_step hSlog hH'₀ e₀ hKJ hσ hσH e' hcompε hs
            hYlog hZlog h₁ hsub hτ0 e''₀ hfX hD (hmap (H'₀.le_map_comap h₁)) hK₁' hKZ hσ' hσZ
            h₁' comp₁ app₁ hτ compT appT
        have key : ∀ C : Z₁'.IdealSheafData,
            (cobordantStrictTransform σ₁ s₁ H'₀).comap h₁' = C →
            ∃ φ₂ : C.subscheme ≅ X₂,
              φ₂.hom ≫ σZ ≫ e''₀.inv ≫ (H'₀.comap h₁).subschemeι = C.subschemeι ≫ σ₁' ∧
              φ₂.hom.appTop sZ = C.subschemeι.appTop s₁' ∧
              (DX20.comap σZ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sZ})).radical.comap
                  φ₂.hom =
                ((DZ₁.comap σ₁' ⊓ Scheme.IdealSheafData.ofIdealTop
                  (Ideal.span {s₁'})).radical.comap C.subschemeι).radical ∧
              ∀ hle : cobordantStrictTransform σ₁ s₁ H'₀ ≤ C.map h₁',
                φ₂.hom ≫ hτ = C.subschemeMap (cobordantStrictTransform σ₁ s₁ H'₀) h₁' hle ≫
                  e'.hom := by
          intro C hC
          subst hC
          exact ⟨φ₁, hφ₁σ, hφ₁s, hφ₁D, fun hle => hφ₁h⟩
        obtain ⟨φ₂, hφ₂σ, hφ₂s, hφ₂D, hφ₂h⟩ := key _ hstrict
        obtain ⟨hJ1, hJ2, -, -, hJ5⟩ :=
          weightedSectionIdeal_weightedSectionIdeal_and_isCobordantBlowup_iff sB' DB' fZ₁ DZ₁
            ((weightedSectionIdeal K'' d₁ d₁).comap h₁) hd
        have hg₂ : (φ₂.hom ≫ σZ ≫ e''₀.inv) ≫ (H'₀.comap h₁).subschemeι =
            (cobordantStrictTransform σ₁' s₁' (H'₀.comap h₁)).subschemeι ≫ σ₁' := by
          simpa only [Category.assoc] using hφ₂σ
        have he'₂ : φ₂.hom ≫ σZ = (φ₂.hom ≫ σZ ≫ e''₀.inv) ≫ e''₀.hom := by simp
        have hrestrict : ∀ i : ℤ, (weightedSectionIdeal (weightedSectionIdeal
            ((weightedSectionIdeal K'' d₁ d₁).comap h₁) d₁ d₁) d₁ i).comap
              (H'₀.comap h₁).subschemeι =
            (weightedSectionIdeal (KH.comap hτ0) d₁ i).comap e''₀.hom := by
          intro i
          rw [hJ1 i, ← IsToroidalCentre.weightedSectionIdeal_comap_subschemeι hYlog
            P.isToroidalCentre hsub P.le_weightedSectionIdeal_one i, P.weightedSectionIdeal_comap i,
            weightedSectionIdeal_comap_of_smooth e''₀.hom (KH.comap hτ0) hd i]
        refine ⟨rfl, HEq.rfl, _, _,
          S₂₀.snoc (weightedSectionIdeal ((weightedSectionIdeal K'' d₁ d₁).comap h₁) d₁ d₁) d₁
            (hJ2.2 hK₁') (cJ₁' (d₁ : ℤ)) (fun e => by rw [hJ1 e]; exact cJ₁' e) σ₁' s₁' actZ₁'
            ⟨instσ', hres', (hJ5 (fZ₁ ≫ sB') σ₁' s₁').2 hσ'⟩ hσ₁' hs₁' hZ₁ hactZ₁,
          cobordantStrictTransform σ₁' s₁' (H'₀.comap h₁), φ₂, HEq.rfl, ?_, ?_, hstrict.symm, ?_, ?_,
          hφ₂D, hφ₂h⟩
        · exact CobordantSequence.IsPushforward.snoc hpf₂
            ((weightedSectionIdeal K'' d₁ d₁).comap h₁) P hrestrict φ₂ (φ₂.hom ≫ σZ ≫ e''₀.inv)
            hg₂ he'₂ hφ₂s
        · refine ⟨by simp, 𝟙 _, ?_, fun e => ?_, inferInstance, by simp, by simp⟩
          · rw [Fin.init_snoc]; exact hEq
          · rw [Scheme.IdealSheafData.comap_id]; exact (hJ1 e).symm
        · rw [← hstrict]; exact hsubm
        · calc φ₂.hom ≫ σZ ≫ fX20 = (φ₂.hom ≫ σZ ≫ e''₀.inv) ≫ (e''₀.hom ≫ fX20) := by simp
            _ = (φ₂.hom ≫ σZ ≫ e''₀.inv) ≫ ((H'₀.comap h₁).subschemeι ≫ fZ₁) := by rw [hfX]
            _ = _ := by rw [← Category.assoc, hg₂, Category.assoc]
      | @delete nT XT0 fXT0 DXT0 actT sT0 τ0 lT0 mT X20 fX20 DX20 actX20 t20 τ'0 l'0 hτ0 KH dT hKT
          cKT cJT XT' σH sH actT' hcbH smulσH smulsH hXT hactT Hτ htopT μT hτ1 compT appT =>
        have eτ' := congrArg snocData eτ
        simp only [snocData, Option.some.injEq] at eτ'
        cases eτ'
        obtain ⟨hm₀, hlab₀, act₂₀, t₂₀, S₂₀, HY₀, e''₀, hact₀, hpf₂, hEq, hHYeq, hsub, hfX, hD, hmap⟩ :=
          ih S₁ rfl τ₀ e₀ hpf τ₀ rfl (Fin.snoc_inj.1 hlτ).1 τ' Hτ
        subst hHYeq
        exact absurd ((ppAux_keepdel_iff e₀ (ppAux_isCentrePushforward_J hK'') h₁ hτ0 e''₀
          (hmap (H'₀.le_map_comap h₁))).2 htopT) hne₁
  | @delete n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ H₁ htop₁ μ₁ h₁' comp₁ app₁ ih =>
    intro fS DS actS sS S_s eS XT fXT DXT actXT sXT τ_a H' e hS fXT' DXT' actXT' sXT' τ_b eτ lτ
      hlτ m' X₂ fX₂ DX₂ actX₂ sX₂ τ' l' hτ hτ'
    cases hS with
    | @snoc n X fX DX actX sX τ₀ Y fY DY actY sY S₀ H'₀ e₀ hpf KH d hKH comapKH comapJH X'' σH sH
        actX' hcbH smulσH smulsH hX' hactX' K'' hK'' hK comapK comapJ Y' σW sW actY' hcbW smulσW
        smulsW hY' hactY' restrict e' g' hg he' hs =>
      have eS' := congrArg snocData eS
      simp only [snocData, Option.some.injEq] at eS'
      cases eS'
      cases hτ' with
      | @keep nT XT0 fXT0 DXT0 actT sT0 τ0 lT0 mT X20 fX20 DX20 actX20 t20 τ'0 l'0 hτ0 KH dT hKT
          cKT cJT XT' σH sH actT' hcbH smulσH smulsH hXT hactT hKZ cKZ cJZ X2' σZ sZ actX2'
          hcbZ smulσZ smulsZ hZ2 hactZ2 Hτ hneT μT hτ1 compT appT =>
        have eτ' := congrArg snocData eτ
        simp only [snocData, Option.some.injEq] at eτ'
        cases eτ'
        obtain ⟨hm₀, hlab₀, act₂₀, t₂₀, S₂₀, HY₀, e''₀, hact₀, hpf₂, hEq, hHYeq, hsub, hfX, hD, hmap⟩ :=
          ih S₁ rfl τ₀ e₀ hpf τ₀ rfl (Fin.snoc_inj.1 hlτ).1 τ'0 Hτ
        subst hHYeq
        exact absurd ((ppAux_keepdel_iff e₀ (ppAux_isCentrePushforward_J hK'') h₁ hτ0 e''₀
          (hmap (H'₀.le_map_comap h₁))).1 htop₁) hneT
      | @delete nT XT0 fXT0 DXT0 actT sT0 τ0 lT0 mT X20 fX20 DX20 actX20 t20 τ'0 l'0 hτ0 KH dT hKT
          cKT cJT XT' σH sH actT' hcbH smulσH smulsH hXT hactT Hτ htopT μT hτ1 compT appT =>
        have eτ' := congrArg snocData eτ
        simp only [snocData, Option.some.injEq] at eτ'
        cases eτ'
        obtain ⟨hm₀, hlab₀, act₂₀, t₂₀, S₂₀, HY₀, e''₀, hact₀, hpf₂, hEq, hHYeq, hsub, hfX, hD, hmap⟩ :=
          ih S₁ rfl τ₀ e₀ hpf τ₀ rfl (Fin.snoc_inj.1 hlτ).1 τ' Hτ
        subst hHYeq
        obtain ⟨instσH, -, hσH⟩ := id hcbH
        obtain ⟨hI, hmap'⟩ := exists_comap_cobordantStrictTransform_eq_of_appTop_eq_one hg hσH
          he' hs comp₁ app₁ (hmap (H'₀.le_map_comap h₁)) compT appT
        exact ⟨hm₀, hlab₀, act₂₀, t₂₀, S₂₀, H'₀.comap h₁, e''₀, hact₀, hpf₂, hEq, hI.symm, hsub,
          hfX, hD,
          fun hle => hmap'⟩

/-- The preimage of the submanifold along a test morphism is a submanifold of codimension `1`. -/
private theorem ppAux_hHY0 [IsAlgClosed k] [CharZero k] {B W B' Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW H : W.IdealSheafData}
    (hH : IsSubmanifoldOverBase sB DB f DW H 1) (hW : IsLogSmoothOver sB DB f DW)
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g) :
    IsSubmanifoldOverBase sB' DB' fY DY (H.comap g) 1 := by
  cases hg with
  | of_smooth g => exact IsSubmanifoldOverBase.comap_of_smooth hH g
  | of_isNormalizedBaseChange hβ h =>
    exact IsSubmanifoldOverBase.comap_of_isNormalizedBaseChange hH hW hβ h

/-- A labelled cobordant sequence has a reduced pullback along every test morphism. -/
private theorem ppAux_exists_rp [IsAlgClosed k] [CharZero k] {B W B' W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {f' : W' ⟶ B'}
    {DW' : W'.IdealSheafData} {g : W' ⟶ W}
    (hg : IsTestMorphism sB DB f DW sB' DB' f' DW' g)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    (hl : S.IsLabelling l) :
    ∃ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B') (DZ : Z.IdealSheafData)
      (actZ : ModObj (TorK k m).X (Over.mk (fZ ≫ sB'))) (t : Fin m → Γ(Z, ⊤))
      (A : CobordantSequence sB' DB' f' DW' m Z fZ DZ actZ t) (lA : Fin m → Label)
      (h : Z ⟶ X), CobordantSequence.IsReducedPullback g S l A lA h := by
  cases hg with
  | of_smooth g =>
    exact CobordantSequence.exists_isReducedPullback_of_smooth S l g
  | of_isNormalizedBaseChange hβ h =>
    obtain ⟨X'', gX, fX'', DX'', act'', S'', rp, -, -⟩ :=
      hl.exists_isReducedPullback_of_isNormalizedBaseChange hβ h
    exact ⟨n, X'', fX'', DX'', act'', _, S'', l, gX, rp⟩

end PushforwardPullbackAux

/-- **Pushforward commutes with pullback.** Let `H` be a `B`-submanifold of codimension `1` of
`(W, D_W, f)`, `S` a pushforward `i_*τ` to `W` of a labelled cobordant sequence `(τ, l)` on `H`,
and `g : Y ⟶ W` a test morphism, with `H_Y = V(𝓘_H 𝒪_Y)` and restriction `g_H : H_Y ⟶ H`. If
`(τ', l')` is the reduced pullback of `(τ, l)` along `g_H`, then there are a reduced pullback
`(S₁, l')` of `(S, l)` along `g` and a pushforward `S₂` of `τ'` along `H_Y` such that `(S₁, l')`
and `(S₂, l')` are equal labelled sequences: `g^*(i_*τ) = (i_Y)_*(g_H^*τ)`. -/
@[mmp "lem_tzn1_al_pushforward_pullback"]
public theorem CobordantSequence.IsPushforward.exists_isReducedPullback_isPushforward
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW H : W.IdealSheafData} (hH : IsSubmanifoldOverBase sB DB f DW H 1)
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {sX : Fin n → Γ(X, ⊤)}
    {τ : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n X fX DX
      actX sX}
    {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fZ ≫ sB))}
    {sZ : Fin n → Γ(Z, ⊤)} {S : CobordantSequence sB DB f DW n Z fZ DZ actZ sZ}
    {H' : Z.IdealSheafData} {e : H'.subscheme ≅ X} (hS : IsPushforward H τ S H' e)
    (l : Fin n → Label) (hl : τ.IsLabelling l)
    {m : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B'} {DX₁ : X₁.IdealSheafData}
    {actX₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX₁ ≫ sB'))}
    {sX₁ : Fin m → Γ(X₁, ⊤)}
    {τ' : CobordantSequence sB' DB' ((H.comap g).subschemeι ≫ fY)
      (DY.comap (H.comap g).subschemeι).radical m X₁ fX₁ DX₁ actX₁ sX₁}
    {l' : Fin m → Label} {hτ : X₁ ⟶ X}
    (hτ' : IsReducedPullback ((H.comap g).subschemeMap H g (H.le_map_comap g)) τ l τ' l' hτ) :
    ∃ (Z₁ : Scheme.{u}) (fZ₁ : Z₁ ⟶ B') (DZ₁ : Z₁.IdealSheafData)
      (actZ₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fZ₁ ≫ sB')))
      (sZ₁ : Fin m → Γ(Z₁, ⊤)) (S₁ : CobordantSequence sB' DB' fY DY m Z₁ fZ₁ DZ₁ actZ₁ sZ₁)
      (h : Z₁ ⟶ Z)
      (Z₂ : Scheme.{u}) (fZ₂ : Z₂ ⟶ B') (DZ₂ : Z₂.IdealSheafData)
      (actZ₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fZ₂ ≫ sB')))
      (sZ₂ : Fin m → Γ(Z₂, ⊤)) (S₂ : CobordantSequence sB' DB' fY DY m Z₂ fZ₂ DZ₂ actZ₂ sZ₂)
      (H'' : Z₂.IdealSheafData) (e'' : H''.subscheme ≅ X₁) (φ : Z₂ ⟶ Z₁),
      -- `(S₁, l') = g^*(i_*τ)` and `S₂ = (i_Y)_*τ'`
      IsReducedPullback g S l S₁ l' h ∧ IsPushforward (H.comap g) τ' S₂ H'' e'' ∧
      -- `(S₁, l') = (S₂, l')` as labelled sequences, via `φ`
      CobordantSequence.rec
        (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
          ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B') (DX₂ : X₂.IdealSheafData)
            (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
              (Over.mk (fX₂ ≫ sB')))
            (t₂ : Fin n₂ → Γ(X₂, ⊤)),
            CobordantSequence sB' DB' fY DY n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
              (X₂ ⟶ X₁) → Prop)
        (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
          CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ Y) → Prop)
            (fun _ φ ↦ φ = 𝟙 Y)
            (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ ↦ False) S₂ φ)
        (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂ φ ↦
          CobordantSequence.rec
            (motive := fun n₂ X₂ _ _ _ _ _ ↦ (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
            (fun _ _ _ ↦ False)
            (fun {m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀} S₂₀ K₂ d₂ _ _ _ {_} σ₂ s₂ _ _ _ _ _ _ _ l₂ φ ↦
              l₁ (Fin.last n₁) = l₂ (Fin.last m) ∧
              ∃ φ₀ : X₂₀ ⟶ X₁₀,
                ih (Fin.init l₁) m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀ S₂₀ (Fin.init l₂) φ₀ ∧
                (∀ e : ℤ,
                  (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
                IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
            S₂ l₂ φ)
        S₁ l' m Z₂ fZ₂ DZ₂ actZ₂ sZ₂ S₂ l' φ := by
  obtain ⟨m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, A, lA, h, hrp⟩ :=
    ppAux_exists_rp hg (CobordantSequence.IsPushforward.isLabelling hS hl)
  have hHY0 := ppAux_hHY0 hH (ppAux_ls_base S) hg
  obtain ⟨hm, hlab, act₂, t₂, S₂, HY, e'', hact, hpf, hEq, -⟩ :=
    ppAux_main hH g hHY0 hrp S rfl τ e hS τ rfl rfl τ' hτ'
  subst hm
  have hlab' := eq_of_heq hlab
  subst hlab'
  exact ⟨Z₁, fZ₁, DZ₁, actZ₁, t₁, A, h, Z₁, fZ₁, DZ₁, act₂, t₂, S₂, HY, e'', 𝟙 Z₁, hrp, hpf, hEq⟩

end MMP

end
