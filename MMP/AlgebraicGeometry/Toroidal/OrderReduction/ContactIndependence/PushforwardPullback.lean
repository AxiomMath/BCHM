module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Sequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequencePullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.StageSections
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DependsOnlyOnSections
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequencePullback
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Compose

/-!
# Smooth reduced pullbacks of pushforwards are pushforwards

Let `(W, D_W, f)` be a log smooth `B`-scheme, `H ⊆ W` a `B`-submanifold of codimension `1`
(`IsSubmanifoldOverBase`), `(τ, λ)` a labelled cobordant sequence on `(H, (D_W ∩ H)_red, f|_H)` and
`σ` a pushforward `i_*τ` (`CobordantSequence.IsPushforward`). Let `g : Y ⟶ W` be smooth, `Y` having
the boundary `g⁻¹(D_W)_red` and the structure morphism `g ≫ f`, let `H_Y = V(𝓘_H 𝒪_Y)` and
`g_H : H_Y ⟶ H` the restriction of `g`, and let `(τ', λ')` be a reduced pullback of `(τ, λ)` along
`g_H` (`CobordantSequence.IsReducedPullback`). Then every reduced pullback `(A, λ_A)` of `(σ, λ)`
along `g` has the labels `λ'` and *is* a pushforward `(i_Y)_*τ'` of `τ'` along `H_Y`: its centres
are of the form `J_d(K'', d)` for pushforwards `(K'', d)` of the corresponding centres of `τ'`,
their Rees algebras restrict to those of `τ'`, and the strict transforms of `H_Y` in its stages are
identified with the stages of `τ'`.

## Main results

* `CobordantSequence.IsPushforward.exists_isPushforward_of_isReducedPullback_of_smooth`: every
  reduced pullback of `i_*τ` along a smooth `g` has length and labels those of `g_H^*τ`, and is a
  pushforward of `g_H^*τ` along `H_Y ⊆ Y`.

## Implementation notes

* The closed subscheme `H_Y = V(𝓘_H 𝒪_Y)` is the ideal sheaf `H.comap g`, and the restriction
  `g_H` is `AlgebraicGeometry.Scheme.IdealSheafData.subschemeMap` applied to
  `AlgebraicGeometry.Scheme.IdealSheafData.le_map_comap`. As in `IsSubmanifoldOverBase`, the
  boundary of `H_Y` is `(D_Y ∩ H_Y)_red` and its structure morphism is `(g ≫ f)|_{H_Y}`.
* Along a smooth morphism the comparison holds on the nose: the reduced pullback itself, not merely
  a labelled sequence equal to it, is a pushforward. A reduced pullback `A` of length `m₁` and the
  sequence `τ'` of length `m` live a priori in different types; the conclusion gives `m₁ = m` and
  a sequence `S₂` of length `m` on the same last stage, with the same action, exceptional
  coordinates and sequence as `A` up to the transport along `m₁ = m` (recorded by `HEq`), which is
  a pushforward of `τ'`.
* Log smoothness of `(W, D_W, f)` is not a hypothesis: it is part of the cobordant sequence `σ`.
* Abramovich–Temkin–Włodarczyk work over `ℂ`; here only characteristic zero of the base field is
  assumed.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section ContactPushforwardPullbackAux

open EvIso

variable {k : Type u} [Field k]

/-- The main induction, over the derivation of the reduced pullback `A` of the pushforward `S`
along the smooth morphism `g`: `A` itself is a pushforward of the reduced pullback `τ'`. -/
private theorem cppAux_main [CharZero k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW H : W.IdealSheafData} (hH : IsSubmanifoldOverBase sB DB f DW H 1)
    (g : Y ⟶ W) [Smooth g]
    (hHY0 : IsSubmanifoldOverBase sB DB (g ≫ f) (DW.comap g).radical (H.comap g) 1)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s₀ : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s₀} {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (TorK k m).X (Over.mk (fZ ≫ sB))} {t₀ : Fin m → Γ(Z, ⊤)}
    {A : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t₀}
    {lA : Fin m → Label} {h : Z ⟶ X}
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
      {m' : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
      {actX₁ : ModObj (TorK k m').X (Over.mk (fX₁ ≫ sB))} {sX₁ : Fin m' → Γ(X₁, ⊤)}
      (τ' : CobordantSequence sB DB ((H.comap g).subschemeι ≫ g ≫ f)
        ((DW.comap g).radical.comap (H.comap g).subschemeι).radical m' X₁ fX₁ DX₁ actX₁ sX₁)
      {l' : Fin m' → Label} {hτ : X₁ ⟶ XT}
      (_ : CobordantSequence.IsReducedPullback ((H.comap g).subschemeMap H g (H.le_map_comap g))
        τ_b lτ τ' l' hτ),
      ∃ (hm : m = m'), HEq lA l' ∧
        ∃ (act₂ : ModObj (TorK k m').X (Over.mk (fZ ≫ sB))) (t₂ : Fin m' → Γ(Z, ⊤))
          (S₂ : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m' Z fZ DZ act₂ t₂)
          (HY : Z.IdealSheafData) (e'' : HY.subscheme ≅ X₁),
        HEq act₂ actZ ∧ HEq t₂ t₀ ∧ HEq S₂ A ∧
        CobordantSequence.IsPushforward (H.comap g) τ' S₂ HY e'' ∧ HY = H'.comap h ∧
        IsSubmanifoldOverBase sB DB fZ DZ HY 1 ∧ e''.hom ≫ fX₁ = HY.subschemeι ≫ fZ ∧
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
        exact ⟨rfl, HEq.rfl, _, _, .nil hY, H.comap g, Iso.refl _, HEq.rfl, HEq.rfl, HEq.rfl,
          CobordantSequence.IsPushforward.nil hYl' hY, rfl, hHY0, by simp, by simp,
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
        obtain ⟨hm₀, hlab₀, act₂₀, t₂₀, S₂₀, HY₀, e''₀, hact₀, ht₀, hS₀, hpf₂, hHYeq, hsub, hfX,
          hD, hmap⟩ := ih S₁ rfl τ₀ e₀ hpf τ₀ rfl (Fin.snoc_inj.1 hlτ).1 τ'0 Hτ
        subst hHYeq
        subst hm₀
        have hlab := eq_of_heq hlab₀
        subst hlab
        have hact := eq_of_heq hact₀
        subst hact
        have ht := eq_of_heq ht₀
        subst ht
        have hSA := eq_of_heq hS₀
        subst hSA
        have hμ := (Fin.snoc_inj.1 hlτ).2
        subst hμ
        have hd : 0 < d₁ := hK₁'.pos
        have hSlog := ppAux_ls_last S₁
        have hYlog := ppAux_ls_last S₂₀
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
          weightedSectionIdeal_weightedSectionIdeal_and_isCobordantBlowup_iff sB DB fZ₁ DZ₁
            ((weightedSectionIdeal K'' d₁ d₁).comap h₁) hd
        obtain ⟨hI1, -, -, -, -⟩ :=
          weightedSectionIdeal_weightedSectionIdeal_and_isCobordantBlowup_iff sB DB fX₁ DX₁
            K'' hd
        have hKA : (weightedSectionIdeal K'' d₁ d₁).comap h₁ =
            weightedSectionIdeal ((weightedSectionIdeal K'' d₁ d₁).comap h₁) d₁ d₁ :=
          (H₁.weightedSectionIdeal_comap (weightedSectionIdeal K'' d₁ d₁) hd cK₁ cJ₁).2
            (hI1 d₁).symm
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
            ⟨instσ', hres', (hJ5 (fZ₁ ≫ sB) σ₁' s₁').2 hσ'⟩ hσ₁' hs₁' hZ₁ hactZ₁,
          cobordantStrictTransform σ₁' s₁' (H'₀.comap h₁), φ₂, HEq.rfl, HEq.rfl, ?_, ?_,
          hstrict.symm, ?_, ?_, hφ₂D, hφ₂h⟩
        · exact heq_of_eq (by congr 1; exact hKA.symm)
        · exact CobordantSequence.IsPushforward.snoc hpf₂
            ((weightedSectionIdeal K'' d₁ d₁).comap h₁) P hrestrict φ₂ (φ₂.hom ≫ σZ ≫ e''₀.inv)
            hg₂ he'₂ hφ₂s
        · rw [← hstrict]; exact hsubm
        · calc φ₂.hom ≫ σZ ≫ fX20 = (φ₂.hom ≫ σZ ≫ e''₀.inv) ≫ (e''₀.hom ≫ fX20) := by simp
            _ = (φ₂.hom ≫ σZ ≫ e''₀.inv) ≫ ((H'₀.comap h₁).subschemeι ≫ fZ₁) := by rw [hfX]
            _ = _ := by rw [← Category.assoc, hg₂, Category.assoc]
      | @delete nT XT0 fXT0 DXT0 actT sT0 τ0 lT0 mT X20 fX20 DX20 actX20 t20 τ'0 l'0 hτ0 KH dT hKT
          cKT cJT XT' σH sH actT' hcbH smulσH smulsH hXT hactT Hτ htopT μT hτ1 compT appT =>
        have eτ' := congrArg snocData eτ
        simp only [snocData, Option.some.injEq] at eτ'
        cases eτ'
        obtain ⟨hm₀, hlab₀, act₂₀, t₂₀, S₂₀, HY₀, e''₀, hact₀, ht₀, hS₀, hpf₂, hHYeq, hsub, hfX,
          hD, hmap⟩ := ih S₁ rfl τ₀ e₀ hpf τ₀ rfl (Fin.snoc_inj.1 hlτ).1 τ' Hτ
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
        obtain ⟨hm₀, hlab₀, act₂₀, t₂₀, S₂₀, HY₀, e''₀, hact₀, ht₀, hS₀, hpf₂, hHYeq, hsub, hfX,
          hD, hmap⟩ := ih S₁ rfl τ₀ e₀ hpf τ₀ rfl (Fin.snoc_inj.1 hlτ).1 τ'0 Hτ
        subst hHYeq
        exact absurd ((ppAux_keepdel_iff e₀ (ppAux_isCentrePushforward_J hK'') h₁ hτ0 e''₀
          (hmap (H'₀.le_map_comap h₁))).1 htop₁) hneT
      | @delete nT XT0 fXT0 DXT0 actT sT0 τ0 lT0 mT X20 fX20 DX20 actX20 t20 τ'0 l'0 hτ0 KH dT hKT
          cKT cJT XT' σH sH actT' hcbH smulσH smulsH hXT hactT Hτ htopT μT hτ1 compT appT =>
        have eτ' := congrArg snocData eτ
        simp only [snocData, Option.some.injEq] at eτ'
        cases eτ'
        obtain ⟨hm₀, hlab₀, act₂₀, t₂₀, S₂₀, HY₀, e''₀, hact₀, ht₀, hS₀, hpf₂, hHYeq, hsub, hfX,
          hD, hmap⟩ := ih S₁ rfl τ₀ e₀ hpf τ₀ rfl (Fin.snoc_inj.1 hlτ).1 τ' Hτ
        subst hHYeq
        obtain ⟨instσH, -, hσH⟩ := id hcbH
        obtain ⟨hI, hmap'⟩ := exists_comap_cobordantStrictTransform_eq_of_appTop_eq_one hg hσH
          he' hs comp₁ app₁ (hmap (H'₀.le_map_comap h₁)) compT appT
        exact ⟨hm₀, hlab₀, act₂₀, t₂₀, S₂₀, H'₀.comap h₁, e''₀, hact₀, ht₀, hS₀, hpf₂, hI.symm,
          hsub, hfX, hD, fun hle => hmap'⟩

end ContactPushforwardPullbackAux

/-- **Smooth reduced pullbacks of pushforwards are pushforwards.** Let `H` be a `B`-submanifold
of codimension `1` of `(W, D_W, f)`, `S` a pushforward `i_*τ` of a labelled cobordant sequence
`(τ, l)` on `H`, `g : Y ⟶ W` smooth, `H_Y = V(𝓘_H 𝒪_Y)` with restriction `g_H : H_Y ⟶ H`, and
`(τ', l')` a reduced pullback of `(τ, l)` along `g_H`. Then every reduced pullback `(A, l_A)` of
`(S, l)` along `g` has the length and the labels of `(τ', l')` and is a pushforward of `τ'` along
`H_Y`. -/
@[mmp "lem_tzn1_al_contact_independence_pushforward_pullback"]
public theorem CobordantSequence.IsPushforward.exists_isPushforward_of_isReducedPullback_of_smooth
    {k : Type u} [Field k] [CharZero k]
    {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW H : W.IdealSheafData} (hH : IsSubmanifoldOverBase sB DB f DW H 1)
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
    {l : Fin n → Label} (hl : τ.IsLabelling l)
    (g : Y ⟶ W) [Smooth g]
    {m : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {actX₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX₁ ≫ sB))}
    {sX₁ : Fin m → Γ(X₁, ⊤)}
    {τ' : CobordantSequence sB DB ((H.comap g).subschemeι ≫ g ≫ f)
      ((DW.comap g).radical.comap (H.comap g).subschemeι).radical m X₁ fX₁ DX₁ actX₁ sX₁}
    {l' : Fin m → Label} {hτ : X₁ ⟶ X}
    (hτ' : IsReducedPullback ((H.comap g).subschemeMap H g (H.le_map_comap g)) τ l τ' l' hτ)
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
      (Over.mk (fZ₁ ≫ sB))}
    {sZ₁ : Fin m₁ → Γ(Z₁, ⊤)}
    {A : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m₁ Z₁ fZ₁ DZ₁ actZ₁ sZ₁}
    {lA : Fin m₁ → Label} {h : Z₁ ⟶ Z} (hA : IsReducedPullback g S l A lA h) :
    ∃ (_ : m₁ = m), HEq lA l' ∧
      ∃ (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fZ₁ ≫ sB)))
        (t₂ : Fin m → Γ(Z₁, ⊤))
        (S₂ : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z₁ fZ₁ DZ₁ act₂ t₂)
        (HY : Z₁.IdealSheafData) (e'' : HY.subscheme ≅ X₁),
        HEq act₂ actZ₁ ∧ HEq t₂ sZ₁ ∧ HEq S₂ A ∧ IsPushforward (H.comap g) τ' S₂ HY e'' := by
  obtain ⟨hm, hlab, act₂, t₂, S₂, HY, e'', hact, ht, hSA, hpf, -⟩ :=
    cppAux_main hH g (IsSubmanifoldOverBase.comap_of_smooth hH g) hA S rfl τ e hS τ rfl rfl τ' hτ'
  exact ⟨hm, hlab, act₂, t₂, S₂, HY, e'', hact, ht, hSA, hpf⟩

end MMP

end
