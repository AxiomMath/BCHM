module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.CentrePushforwardStrictTransform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransformSubmanifold
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.CentrePushforward
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContact
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.OrderReduction
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizedSumSupport
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.DerivativeSupport
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContactSupport
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.LogOrderRestriction
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.RelativeParameterCriterion
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.CentreUnique
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivationTransform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedAdaptedChartAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.TorusReductionAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.EulerDerivationAux
import all MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizationEquivalent
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizedSumTransform
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizedSumAdmissible
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.DerivativeTransform
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.DerivativeAdmissible
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ControlledTransform
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealCoherent
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContactTransform
public import MMP.AlgebraicGeometry.StalkValuationRing
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLift

/-!
# Order reduction through a maximal contact

Let `(ℐ, a)` be a marked ideal with `a ≥ 1` on a log smooth `B`-scheme `(W, D_W, f)` [ATW20], and
let `H ⊆ W` be a maximal contact for `(ℐ, a)` (`MarkedIdeal.IsMaximalContact`), with boundary
`D_H = (D_W ∩ H)_red` and structure morphism `f|_H`. Let `τ : H_n → ⋯ → H_0 = H` be an order
reduction (`MarkedIdeal.IsOrderReduction`) of the marked ideal `(𝒞(ℐ, a) 𝒪_H, a!)`, where `𝒞(ℐ, a)`
is the coefficient ideal (`MarkedIdeal.coefficientIdeal`), with centres `(K^H_k, d_k)`. Let
`σ : W_n → ⋯ → W_0 = W` be a cobordant sequence (`CobordantSequence`) with centres `(K_k, d_k)`
built along `τ`: with `H'_0 = H` identified with `H_0`, each `(K_k, d_k)` is a pushforward
(`IsCentrePushforward`) of `(K^H_k, d_k)` along `H'_k ≅ H_k`, and the strict transform
`H'_{k+1} ⊆ W_{k+1}` of `H'_k` (`cobordantStrictTransform`) is identified with `H_{k+1}`, over
`H'_k ≅ H_k` and compatibly with the exceptional coordinates. Then `σ` is an order reduction of
`(ℐ, a)`.

## Main results

* `MarkedIdeal.IsMaximalContact.isOrderReduction_of_pushforward`: a cobordant sequence on `W` built
  by pushing forward, along the successive strict transforms of a maximal contact `H`, the centres
  of an order reduction of `(𝒞(ℐ, a) 𝒪_H, a!)` is an order reduction of `(ℐ, a)`.

## Implementation notes

* The relation between `σ` and `τ` is the hypothesis `htower` of
  `isOrderReduction_of_pushforward`, defined by structural recursion on `σ` in
  continuation-passing form: to `σ` of length `n` with last stage `W_n` it attaches the predicate
  "there are a cobordant sequence `τ_n` of length `n` on `H`, a closed subscheme `H'_n ⊆ W_n` and
  an isomorphism `e_n : H'_n ≅ H_n` onto the last stage of `τ_n`, related to `σ` stage by stage
  through pushforwards of centres and strict transforms, such that `P H'_n τ_n e_n`", for a
  predicate `P`. For the empty sequence, `τ_0` is the empty sequence on `H`, `H'_0 = H` and `e_0`
  is the identity. For `σ` extended by the cobordant blow-up `W_{n+1} ⟶ W_n` along `K^{1/d}` with
  exceptional coordinate `s`, `τ_{n+1}` is `τ_n` extended by a cobordant blow-up
  `σ_H : H_{n+1} ⟶ H_n` along `(K^H)^{1/d}` with exceptional coordinate `s_H`, where `(K, d)` is a
  pushforward of `(e_n^* K^H, d)` along `H'_n`; `H'_{n+1}` is the strict transform of `H'_n`, and
  `e_{n+1}` lies over `e_n` through the restriction `g : H'_{n+1} ⟶ H'_n` of the blow-up and pulls
  `s_H` back to the restriction of `s`. In `isOrderReduction_of_pushforward`, `P` is the predicate
  "`τ_n` is an order reduction of `(𝒞(ℐ, a) 𝒪_H, a!)`".
* The identification `H'_{k+1} ≅ H_{k+1}` is recorded by two defining properties: it lies over
  `H'_k ≅ H_k` and pulls the exceptional coordinate of `τ` back to that of `σ`. The centre `K_k` of
  `σ` is an arbitrary pushforward of `K^H_k`; it need not be the ideal `J_{d_k}(K', d_k)` of
  sections of weight `d_k` (`weightedSectionIdeal`) of a pushforward `K'`.
* `𝒞(ℐ, a) 𝒪_H` is the pullback of the ideal of `𝒞(ℐ, a)` along the closed immersion `H ⟶ W`.
* That `(ℐ, a)` has maximal order is a standing assumption of [ATW19, Theorem 2.8.1], not a
  hypothesis of `isOrderReduction_of_pushforward`.
* Log smoothness of `W` and of `H` are fields of the empty cobordant sequences on `W` and on `H`.
* [ATW19] works over `ℂ`; here the base field is any field of characteristic zero, over which
  derivations lift from a hypersurface and maximal contacts are preserved under blow-ups.

## References

* [ATW19] D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal
  orbifolds*, arXiv:1709.03185, Theorem 2.8.1
* [ATW20] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization
  of ideals*, arXiv:2003.03659
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Opposite

universe u

namespace MMP

namespace RestrAux

variable {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

private theorem mem_support_inf_iff {X : Scheme.{u}} (P Q : X.IdealSheafData) (x : X) :
    x ∈ (P ⊓ Q).support ↔ x ∈ P.support ∨ x ∈ Q.support := by
  have h : (P ⊓ Q).support = P.support ⊔ Q.support := by
    refine le_antisymm ?_ (sup_le (Scheme.IdealSheafData.support_antitone inf_le_left)
      (Scheme.IdealSheafData.support_antitone inf_le_right))
    rw [← Scheme.IdealSheafData.support_mul]
    refine Scheme.IdealSheafData.support_antitone ?_
    rw [Scheme.IdealSheafData.le_def]
    intro U
    rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_inf]
    exact Ideal.mul_le_inf
  rw [h, ← SetLike.mem_coe, TopologicalSpace.Closeds.coe_sup]
  rfl

private theorem mem_support_comap_iff {X Y : Scheme.{u}} (I : Y.IdealSheafData) (g : X ⟶ Y)
    (x : X) : x ∈ (I.comap g).support ↔ g x ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

/-- The boundaries of the successive stages of the two sequences correspond. -/
private theorem bdry_step {Y₀ Y₁ X₀ X₁ Z₀ Z₁ : Scheme.{u}}
    (DY₀ : Y₀.IdealSheafData) (DX₀ : X₀.IdealSheafData)
    (σ : Y₁ ⟶ Y₀) (t : Γ(Y₁, ⊤)) (σH : X₁ ⟶ X₀) (sH : Γ(X₁, ⊤))
    (ι₀ : Z₀ ⟶ Y₀) (ι'' : Z₁ ⟶ Y₁) (e₀ : Z₀ ⟶ X₀) (e' : Z₁ ⟶ X₁) [IsIso e'] (g : Z₁ ⟶ Z₀)
    (hbd : DX₀.comap e₀ = (DY₀.comap ι₀).radical)
    (hg : g ≫ ι₀ = ι'' ≫ σ) (he' : e' ≫ σH = g ≫ e₀) (hs : e'.appTop sH = ι''.appTop t) :
    ((DX₀.comap σH ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sH})).radical).comap e' =
      ((DY₀.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).radical.comap
        ι'').radical := by
  rw [Helpers_lem_tzn1_al_centre_descends_torus_reduction.comap_rad_of_isIso,
    Helpers_lem_tzn1_al_centre_descends_torus_reduction.rad_comap_rad,
    ← Scheme.IdealSheafData.vanishingIdeal_support,
    ← Scheme.IdealSheafData.vanishingIdeal_support
      (I := (DY₀.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).comap ι'')]
  congr 1
  refine TopologicalSpace.Closeds.ext (Set.ext fun x => ?_)
  rw [SetLike.mem_coe, SetLike.mem_coe]
  have hE : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {sH})).comap e' =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).comap ι'' := by
    rw [Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image',
      Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image',
      Set.image_singleton, Set.image_singleton, hs]
  have key : ∀ y : Z₀, e₀ y ∈ DX₀.support ↔ ι₀ y ∈ DY₀.support := fun y => by
    rw [← mem_support_comap_iff, hbd, Scheme.IdealSheafData.support_radical,
      mem_support_comap_iff]
  have hx1 : σH (e' x) = e₀ (g x) := by
    rw [← Scheme.Hom.comp_apply, he', Scheme.Hom.comp_apply]
  have hx2 : ι₀ (g x) = σ (ι'' x) := by
    rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply]
  rw [mem_support_comap_iff, mem_support_comap_iff, mem_support_inf_iff, mem_support_inf_iff,
    mem_support_comap_iff, mem_support_comap_iff]
  have hE' : e' x ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {sH})).support ↔
      ι'' x ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).support := by
    rw [← mem_support_comap_iff, ← mem_support_comap_iff, hE]
  rw [hE', hx1, key, hx2]

/-- The controlled transforms of corresponding ideals restrict to corresponding ideals. -/
private theorem cct_restrict {Y₀ Y₁ X₀ X₁ Z₀ Z₁ : Scheme.{u}}
    (G : Y₀.IdealSheafData) (T : X₀.IdealSheafData) (e : ℕ)
    (σ : Y₁ ⟶ Y₀) (t : Γ(Y₁, ⊤)) (σH : X₁ ⟶ X₀) (sH : Γ(X₁, ⊤))
    (ι₀ : Z₀ ⟶ Y₀) (ι'' : Z₁ ⟶ Y₁) (e₀ : Z₀ ⟶ X₀) (e' : Z₁ ≅ X₁) (g : Z₁ ⟶ Z₀)
    (ht : Stacks.Divisors.IsEffectiveCartierDivisor
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})))
    (hs : Stacks.Divisors.IsEffectiveCartierDivisor
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {sH})))
    (hGle : G.comap σ ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {t ^ e}))
    (hTle : T.comap σH ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sH ^ e}))
    (hGT : G.comap ι₀ = T.comap e₀)
    (hg : g ≫ ι₀ = ι'' ≫ σ) (he' : e'.hom ≫ σH = g ≫ e₀) (hst : e'.hom.appTop sH = ι''.appTop t) :
    (cobordantControlledTransform σ t G e).comap ι'' =
      (cobordantControlledTransform σH sH T e).comap e'.hom := by
  set EH := Scheme.IdealSheafData.ofIdealTop (Ideal.span {sH}) with hEH
  have h1 := DerivTransformAux.comap_eq_pow_mul σ t ht G e hGle
  have h2 := DerivTransformAux.comap_eq_pow_mul σH sH hs T e hTle
  have hE : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).comap ι'' = EH.comap e'.hom := by
    rw [hEH, Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image',
      Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image',
      Set.image_singleton, Set.image_singleton, hst]
  have key : (EH.comap e'.hom) ^ e * (cobordantControlledTransform σ t G e).comap ι'' =
      (EH.comap e'.hom) ^ e * (cobordantControlledTransform σH sH T e).comap e'.hom := by
    calc (EH.comap e'.hom) ^ e * (cobordantControlledTransform σ t G e).comap ι''
        = ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})) ^ e *
            cobordantControlledTransform σ t G e).comap ι'' := by
          rw [Stacks.IdealSheaf.comap_mul, comap_pow_sheaf, hE]
      _ = (G.comap σ).comap ι'' := by rw [h1]
      _ = (T.comap σH).comap e'.hom := by
          rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, ← hg]
          rw [Scheme.IdealSheafData.comap_comp, hGT, ← Scheme.IdealSheafData.comap_comp, ← he']
      _ = (EH ^ e * cobordantControlledTransform σH sH T e).comap e'.hom := by rw [h2]
      _ = _ := by rw [Stacks.IdealSheaf.comap_mul, comap_pow_sheaf]
  have k2 := congrArg (fun J => J.comap e'.inv) key
  simp only [Stacks.IdealSheaf.comap_mul, comap_pow_sheaf, ← Scheme.IdealSheafData.comap_comp,
    Iso.inv_hom_id, Scheme.IdealSheafData.comap_id] at k2
  have hc := Stacks.Divisors.isEffectiveCartierDivisor_pow hs e
  have k4 : (cobordantControlledTransform σ t G e).comap (e'.inv ≫ ι'') =
      cobordantControlledTransform σH sH T e := by
    rw [← idealColon_mul_cancel_left' (EH ^ e) ((cobordantControlledTransform σ t G e).comap
      (e'.inv ≫ ι'')) hc, k2, idealColon_mul_cancel_left' _ _ hc]
  have k5 := congrArg (fun J => J.comap e'.hom) k4
  simp only [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id_assoc] at k5
  exact k5

/-- The type of the predicates relating the stages of the two sequences. -/
private abbrev PredT (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
    (DW : W.IdealSheafData) (H : W.IdealSheafData) (n : ℕ) (Y : Scheme.{u}) : Sort _ :=
  ∀ (H' : Y.IdealSheafData) {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {sX : Fin n → Γ(X, ⊤)},
    CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n X fX DX
      actX sX → (H'.subscheme ≅ X) → Prop

/-- The relation between `S` and a cobordant sequence on `H`, defined by recursion on `S`: the
centres of `S` are pushforwards of those of the sequence on `H` along the successive strict
transforms of `H`, and `P` holds of the last stage. -/
private abbrev Tower (H : W.IdealSheafData)
    {n : ℕ} {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fY ≫ sB))}
    {sY : Fin n → Γ(Y, ⊤)} (S : CobordantSequence sB DB f DW n Y fY DY actY sY)
    (P : PredT sB DB f DW H n Y) : Prop :=
  CobordantSequence.rec
      (motive := fun n Y _ _ _ _ _ ↦ PredT sB DB f DW H n Y → Prop)
      (fun _ P ↦ ∃ hH₀ : IsLogSmoothOver sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical,
        P H (.nil hH₀) (Iso.refl _))
      (fun {_ _ fY₀ DY₀ _ _} _ K d _ _ _ {_} σW sW _ _ _ _ _ _ ih P ↦
        ih fun H'₀ {X fX DX actX sX} τ₀ e₀ ↦
          ∃ (KH : X.IdealSheafData) (hKH : _) (comapKH : _) (comapJH : _) (X' : Scheme.{u})
            (σH : X' ⟶ X) (sH : Γ(X', ⊤)) (actX' : _) (hcbH : _) (smulσH : _) (smulsH : _)
            (hX' : _) (hactX' : _)
            (e' : (cobordantStrictTransform σW sW H'₀).subscheme ≅ X')
            (g : (cobordantStrictTransform σW sW H'₀).subscheme ⟶ H'₀.subscheme),
            IsCentrePushforward sB DB fY₀ DY₀ H'₀ (KH.comap e₀.hom) K d ∧
            g ≫ H'₀.subschemeι = (cobordantStrictTransform σW sW H'₀).subschemeι ≫ σW ∧
            e'.hom ≫ σH = g ≫ e₀.hom ∧
            e'.hom.appTop sH = (cobordantStrictTransform σW sW H'₀).subschemeι.appTop sW ∧
            P (cobordantStrictTransform σW sW H'₀)
              (τ₀.snoc KH d hKH comapKH comapJH σH sH actX' hcbH smulσH smulsH hX' hactX') e')
      S P

/-- The family of local derivations transported along the sequence: all of `𝒟_{W/B}` on `W`, and
the transformed module `σ^c(𝓕_k)` after each blow-up. -/
private noncomputable def Fam {n : ℕ} {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fY ≫ sB))}
    {sY : Fin n → Γ(Y, ⊤)} (S : CobordantSequence sB DB f DW n Y fY DY actY sY) :
    ∀ X₀ : Y.Opens,
      Set ((PresheafOfModulesOfCommRing.unit X₀.toScheme.presheaf).Derivation (X₀.ι ≫ fY).c) :=
  S.rec (motive := fun _ X' fX' _ _ _ _ ↦ ∀ X₀ : X'.Opens,
            Set ((PresheafOfModulesOfCommRing.unit X₀.toScheme.presheaf).Derivation
              (X₀.ι ≫ fX').c))
    (fun _ ↦ fun _ ↦ Set.univ)
    (fun {_ _ fXk DXk _ _} _ _ _ _ _ _ {_} σ t _ _ _ _ _ _ Fk ↦
      transformedDerivations fXk DXk σ t Fk)

/-- Near every point of `H'` there are a generator `h` of the ideal of `H'` and a derivation
`∂` of the family `F`, logarithmic along `D_Y`, with `∂ h = 1`. -/
private def LocalData {Y : Scheme.{u}} (fY : Y ⟶ B) (DY H' : Y.IdealSheafData)
    (F : ∀ X₀ : Y.Opens,
      Set ((PresheafOfModulesOfCommRing.unit X₀.toScheme.presheaf).Derivation (X₀.ι ≫ fY).c)) :
    Prop :=
  ∀ x ∈ H'.support, ∃ (U : Y.Opens) (_ : x ∈ U) (h : Γ(U.toScheme, ⊤)),
    H'.comap U.ι = Scheme.IdealSheafData.ofIdealTop (Ideal.span {h}) ∧
    ∃ D ∈ F U, IsLogDerivation (DY.comap U.ι) D ∧
      D.d (X := Opposite.op ⊤) h = (1 : Γ(U.toScheme, ⊤))

/-- Local comparison of ideal sheaves along open immersions. -/
private theorem le_of_forall_exists_comap_le {Y : Scheme.{u}} {I J : Y.IdealSheafData}
    (h : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ I.comap U.ι ≤ J.comap U.ι) : I ≤ J := by
  refine Scheme.IdealSheafData.le_def.2 fun V g hg => ?_
  refine Helpers_lem_tzn1_mk_derivative_ideal_coherent.mem_of_local V _ g fun y hy => ?_
  obtain ⟨U, hyU, hle⟩ := h y
  obtain ⟨yh, rfl⟩ : y ∈ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]; exact hyU
  obtain ⟨Vh, hVh, hyh, hsub⟩ := exists_isAffineOpen_mem_and_subset (X := U.toScheme) (x := yh)
    (U := U.ι ⁻¹ᵁ V.1) hy
  have hle' : (Helpers_lem_tzn1_mk_derivative_ideal_coherent.imgAff U ⟨Vh, hVh⟩).1 ≤ V.1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact hsub hz
  refine ⟨Helpers_lem_tzn1_mk_derivative_ideal_coherent.imgAff U ⟨Vh, hVh⟩, hle',
    ⟨yh, hyh, rfl⟩, ?_⟩
  rw [show Ideal.map (Helpers_lem_tzn1_mk_derivative_ideal_coherent.rs hle') (J.ideal V) =
    J.ideal (Helpers_lem_tzn1_mk_derivative_ideal_coherent.imgAff U ⟨Vh, hVh⟩) from
    J.map_ideal hle']
  have h1 : Helpers_lem_tzn1_mk_derivative_ideal_coherent.rs hle' g ∈
      I.ideal (Helpers_lem_tzn1_mk_derivative_ideal_coherent.imgAff U ⟨Vh, hVh⟩) := by
    rw [← I.map_ideal hle']; exact Ideal.mem_map_of_mem _ hg
  have h2 : (U.ι.appIso Vh).hom (Helpers_lem_tzn1_mk_derivative_ideal_coherent.rs hle' g) ∈
      (I.comap U.ι).ideal ⟨Vh, hVh⟩ := by
    rw [Helpers_lem_tzn1_mk_derivative_ideal_coherent.mem_comap_iff, Iso.hom_inv_id_apply]
    exact h1
  have h3 := Scheme.IdealSheafData.le_def.1 hle ⟨Vh, hVh⟩ h2
  rw [Helpers_lem_tzn1_mk_derivative_ideal_coherent.mem_comap_iff, Iso.hom_inv_id_apply] at h3
  exact h3

private theorem foldr_replicate_eq_iterate {α R : Type*} (φ : α → R → R) (a : α) (i : ℕ) (g : R) :
    (List.replicate i a).foldr (fun δ h ↦ φ δ h) g = (φ a)^[i] g := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']

/-- Iterates of a log derivation of the family lie in the corresponding derivative ideal. -/
private theorem iterate_mem_logDerivativeIdeal {W B : Scheme.{u}} {f : W ⟶ B}
    {DW I : W.IdealSheafData}
    (F : ∀ W₀ : W.Opens,
      Set ((PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c))
    (hF : CbFlemAux.FT f DW F) (U : W.Opens)
    (D : (PresheafOfModulesOfCommRing.unit U.toScheme.presheaf).Derivation (U.ι ≫ f).c)
    (hDF : D ∈ F U) (hD : IsLogDerivation (DW.comap U.ι) D) (i : ℕ)
    (V : U.toScheme.affineOpens) (g : Γ(U.toScheme, V.1)) (hg : g ∈ (I.comap U.ι).ideal V) :
    (D.d (X := op V.1))^[i] g ∈ ((logDerivativeIdeal f DW i I F).comap U.ι).ideal V := by
  obtain ⟨K, hK1, hK2⟩ := CbFlemAux.exists_K f DW I F hF i
  have hKS : K ∈ condSet f DW i I F := by
    refine bridge_bwd f DW i I F ?_
    intro W₀ l hl hadm V g hg
    rw [hK2]
    exact Omega_le_Tid f DW i I F _
      (Ideal.subset_span ⟨W₀, l, image_le W₀ V.1, hl, hadm, g, hg, rfl⟩)
  rw [hK1]
  have := hKS U (List.replicate i D) (by simp) (by
    intro δ hδ
    rw [List.eq_of_mem_replicate hδ]
    exact ⟨hDF, hD⟩) V g hg
  have e := foldr_replicate_eq_iterate (R := Γ(U.toScheme, V.1))
    (fun (δ : (PresheafOfModulesOfCommRing.unit U.toScheme.presheaf).Derivation (U.ι ≫ f).c)
      (h : Γ(U.toScheme, V.1)) => δ.d (X := op V.1) h) D i g
  exact e ▸ this

/-- Restriction of sections of an ideal to a closed subscheme, over an open `U`. -/
private theorem restrict_mem {Y : Scheme.{u}} (H 𝒢 : Y.IdealSheafData)
    (𝒥 : H.subscheme.IdealSheafData) (h𝒢 : 𝒢.comap H.subschemeι ≤ 𝒥) (U : Y.Opens)
    (V : U.toScheme.affineOpens) (g : Γ(U.toScheme, V.1)) (hg : g ∈ (𝒢.comap U.ι).ideal V) :
    (H.subschemeι ∣_ U).app V.1 g ∈ (𝒥.comap (H.subschemeι ⁻¹ᵁ U).ι).ideal
        ⟨(H.subschemeι ∣_ U) ⁻¹ᵁ V.1, V.2.preimage _⟩ := by
  have h1 : ((𝒢.comap U.ι).comap (H.subschemeι ∣_ U)) ≤ 𝒥.comap (H.subschemeι ⁻¹ᵁ U).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι,
      Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono _ h𝒢
  have h2 : (H.subschemeι ∣_ U).app V.1 g ∈ ((𝒢.comap U.ι).comap (H.subschemeι ∣_ U)).ideal
      ⟨(H.subschemeι ∣_ U) ⁻¹ᵁ V.1, V.2.preimage _⟩ := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isAffineOpen _ _ V _ le_rfl,
      ← Scheme.Hom.app_eq_appLE]
    exact Ideal.mem_map_of_mem _ hg
  exact Scheme.IdealSheafData.le_def.1 h1 _ h2

/-- The transform of an ideal is contained in the sections of weight `a` of a pushforward
centre, when this holds after restriction of the derivatives to the submanifold. -/
private theorem le_weightedSectionIdeal_of_localData {k : Type u} [Field k] [CharZero k]
    {B Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {fY : Y ⟶ B}
    {DY : Y.IdealSheafData} (hY : IsLogSmoothOver sB DB fY DY)
    {H' : Y.IdealSheafData} (hsub : IsSubmanifoldOverBase sB DB fY DY H' 1)
    {KH : H'.subscheme.IdealSheafData} {K : Y.IdealSheafData} {d : ℕ}
    (hpush : IsCentrePushforward sB DB fY DY H' KH K d)
    (F : ∀ X₀ : Y.Opens,
      Set ((PresheafOfModulesOfCommRing.unit X₀.toScheme.presheaf).Derivation (X₀.ι ≫ fY).c))
    (hloc : LocalData fY DY H' F) {ℐ : Y.IdealSheafData} {a : ℕ} (𝒢 : ℕ → Y.IdealSheafData)
    (hder : ∀ i < a, ∀ (U : Y.Opens)
      (D : (PresheafOfModulesOfCommRing.unit U.toScheme.presheaf).Derivation (U.ι ≫ fY).c),
      D ∈ F U → IsLogDerivation (DY.comap U.ι) D → ∀ (V : U.toScheme.affineOpens)
      (g : Γ(U.toScheme, V.1)), g ∈ (ℐ.comap U.ι).ideal V →
        (D.d (X := op V.1))^[i] g ∈ ((𝒢 i).comap U.ι).ideal V)
    (hrestr : ∀ i < a, (𝒢 i).comap H'.subschemeι ≤ weightedSectionIdeal KH d ((a - i : ℕ) : ℤ)) :
    ℐ ≤ weightedSectionIdeal K d a := by
  refine le_of_forall_exists_comap_le fun y => ?_
  by_cases hy : y ∈ H'.support
  · obtain ⟨U, hyU, h, hh, D, hDF, hD, hDh⟩ := hloc y hy
    refine ⟨U, hyU, Scheme.IdealSheafData.le_def.2 fun V g hg => ?_⟩
    refine (hpush.mem_comap_weightedSectionIdeal_iff hY hsub U h hh D hD hDh a V g).2
      fun i hi => ?_
    exact restrict_mem H' (𝒢 i) _ (hrestr i hi) U V _ (hder i hi U D hDF hD V g hg)
  · let O : Y.Opens := ⟨(H'.support : Set Y)ᶜ, H'.support.isClosed.isOpen_compl⟩
    refine ⟨O, hy, ?_⟩
    have h1 : H'.comap O.ι = ⊤ := by
      rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
      refine le_bot_iff.1 fun x hx => ?_
      exact absurd hx x.2
    have h2 : H' ≤ weightedSectionIdeal K d (((1 : ℕ)) : ℤ) := by
      simpa using hpush.le_weightedSectionIdeal_one
    have h3 := pow_le_weightedSectionIdeal K d h2 a
    have h4 : (H' ^ a).comap O.ι = ⊤ := by
      rw [comap_pow_sheaf, h1, ← Scheme.IdealSheafData.one_eq_top, one_pow]
    have h5 : (H' ^ a).comap O.ι ≤ (weightedSectionIdeal K d a).comap O.ι :=
      Scheme.IdealSheafData.comap_mono O.ι (by simpa using h3)
    rw [h4] at h5
    exact le_top.trans h5

/-- Division of a global section by a section which is a non-zero-divisor on every open,
glued from the affine opens. -/
private theorem exists_eq_mul_of_ofIdealTop_le {X : Scheme.{u}} (s x : Γ(X, ⊤))
    (hs : ∀ O : X.Opens, (X.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op).hom s ∈
      nonZeroDivisors Γ(X, O))
    (hle : Scheme.IdealSheafData.ofIdealTop (Ideal.span {x}) ≤
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})) :
    ∃ y : Γ(X, ⊤), x = s * y := by
  have hloc : ∀ V : X.affineOpens, ∃ y : Γ(X, V.1),
      (X.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom x =
        (X.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom s * y := by
    intro V
    have h1 := Scheme.IdealSheafData.le_def.1 hle V
    have h2 : (X.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom x ∈
        (Scheme.IdealSheafData.ofIdealTop (Ideal.span {x})).ideal V := by
      rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]
      exact Ideal.mem_span_singleton_self _
    have h3 := h1 h2
    rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton'] at h3
    obtain ⟨y, hy⟩ := h3
    exact ⟨y, by rw [← hy, mul_comm]⟩
  choose y hy using hloc
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf (fun V : X.affineOpens => V.1)
      (fun V => y V) := by
    intro V V'
    have hnzd := hs (V.1 ⊓ V'.1)
    have e1 : ∀ (W : X.Opens) (hW : W ≤ V.1),
        (X.presheaf.map (homOfLE hW).op).hom
          ((X.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom x) =
          (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom x := fun W hW => by
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
    have e2 : ∀ (W : X.Opens) (hW : W ≤ V.1),
        (X.presheaf.map (homOfLE hW).op).hom
          ((X.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom s) =
          (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom s := fun W hW => by
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
    have e1' : ∀ (W : X.Opens) (hW : W ≤ V'.1),
        (X.presheaf.map (homOfLE hW).op).hom
          ((X.presheaf.map (homOfLE (le_top : V'.1 ≤ ⊤)).op).hom x) =
          (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom x := fun W hW => by
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
    have e2' : ∀ (W : X.Opens) (hW : W ≤ V'.1),
        (X.presheaf.map (homOfLE hW).op).hom
          ((X.presheaf.map (homOfLE (le_top : V'.1 ≤ ⊤)).op).hom s) =
          (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom s := fun W hW => by
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
    have h1 := congrArg (X.presheaf.map (homOfLE (inf_le_left : V.1 ⊓ V'.1 ≤ V.1)).op).hom (hy V)
    have h2 := congrArg (X.presheaf.map (homOfLE (inf_le_right : V.1 ⊓ V'.1 ≤ V'.1)).op).hom
      (hy V')
    rw [e1 _ inf_le_left, map_mul, e2 _ inf_le_left] at h1
    rw [e1' _ inf_le_right, map_mul, e2' _ inf_le_right] at h2
    have h3 := h1.symm.trans h2
    have h4 := mem_nonZeroDivisors_iff_right.1 hnzd
    have h5 : ((X.presheaf.map (homOfLE (inf_le_left : V.1 ⊓ V'.1 ≤ V.1)).op).hom (y V) -
          (X.presheaf.map (homOfLE (inf_le_right : V.1 ⊓ V'.1 ≤ V'.1)).op).hom (y V')) *
        (X.presheaf.map (homOfLE (le_top : V.1 ⊓ V'.1 ≤ ⊤)).op).hom s = 0 := by
      rw [mul_comm, mul_sub, h3, sub_self]
    exact sub_eq_zero.1 (h4 _ h5)
  obtain ⟨z, hz, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf (fun V : X.affineOpens => V.1) ⊤
    (fun V => homOfLE le_top) (by
      intro p _
      obtain ⟨V, hV, hpV, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := p)
        (U := ⊤) trivial
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨V, hV⟩, hpV⟩) (fun V => y V) hcompat
  obtain ⟨z, hz⟩ : ∃ z : Γ(X, ⊤), ∀ V : X.affineOpens,
      (X.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom z = y V := ⟨z, fun V => hz V⟩
  refine ⟨z, ?_⟩
  refine TopCat.Presheaf.IsSheaf.section_ext X.sheaf.property ?_
  intro p hp
  obtain ⟨V, hV, hpV, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := p)
    (U := ⊤) trivial
  refine ⟨V, le_top, hpV, ?_⟩
  show (X.presheaf.map (homOfLE le_top).op).hom x =
    (X.presheaf.map (homOfLE le_top).op).hom (s * z)
  rw [map_mul]
  have h6 := hz ⟨V, hV⟩
  rw [h6]
  exact hy ⟨V, hV⟩

/-- Cancellation of a section which is a non-zero-divisor on every open. -/
private theorem cancel_ofIdealTop {X : Scheme.{u}} (s : Γ(X, ⊤))
    (hs : ∀ O : X.Opens, (X.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op).hom s ∈
      nonZeroDivisors Γ(X, O))
    {Q R : X.IdealSheafData}
    (h : Scheme.IdealSheafData.ofIdealTop (Ideal.span {s}) * Q =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {s}) * R) : Q = R := by
  have key : ∀ (Q R : X.IdealSheafData),
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {s}) * Q =
        Scheme.IdealSheafData.ofIdealTop (Ideal.span {s}) * R → Q ≤ R := by
    intro Q R h
    refine Scheme.IdealSheafData.le_def.2 fun V x hx => ?_
    have h1 : (X.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom s * x ∈
        (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s}) * R).ideal V := by
      rw [← h, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Scheme.IdealSheafData.ofIdealTop_ideal,
        Ideal.map_span, Set.image_singleton]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hx
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Scheme.IdealSheafData.ofIdealTop_ideal,
      Ideal.map_span, Set.image_singleton] at h1
    obtain ⟨z, hz, hzx⟩ := Ideal.mem_span_singleton_mul.1 h1
    have : (X.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom s * (z - x) = 0 := by
      rw [mul_sub, hzx, sub_self]
    have h2 := mem_nonZeroDivisors_iff_left.1 (hs V.1) _ this
    rwa [sub_eq_zero.1 h2] at hz
  exact le_antisymm (key Q R h) (key R Q h.symm)

/-- The strict transform of a hypersurface, generated near a point of the blown-down scheme. -/
private theorem strict_gen {W W' : Scheme.{u}} (σ : W' ⟶ W) (t : Γ(W', ⊤))
    (ht : Stacks.Divisors.IsEffectiveCartierDivisor
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})))
    (U₀ : W.Opens)
    (hnzd : ∀ O : (σ ⁻¹ᵁ U₀).toScheme.Opens,
      (σ ⁻¹ᵁ U₀).ι.appLE ⊤ O le_top t ∈ nonZeroDivisors Γ((σ ⁻¹ᵁ U₀).toScheme, O))
    (H : W.IdealSheafData)
    (hHle : H.comap σ ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {t ^ 1}))
    (h : Γ(U₀.toScheme, ⊤))
    (hh : H.comap U₀.ι = Scheme.IdealSheafData.ofIdealTop (Ideal.span {h})) :
    ∃ h' : Γ((σ ⁻¹ᵁ U₀).toScheme, ⊤),
      (σ ∣_ U₀).appTop h = (σ ⁻¹ᵁ U₀).ι.appTop t * h' ∧
      (cobordantStrictTransform σ t H).comap (σ ⁻¹ᵁ U₀).ι =
        Scheme.IdealSheafData.ofIdealTop (Ideal.span {h'}) := by
  set U₁ := σ ⁻¹ᵁ U₀ with hU₁
  have hE := DerivTransformAux.comap_eq_pow_mul σ t ht H 1 hHle
  have hE1 := congrArg (fun J => J.comap U₁.ι) hE
  simp only [Stacks.IdealSheaf.comap_mul, comap_pow_sheaf, pow_one] at hE1
  have hc1 : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).comap U₁.ι =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {U₁.ι.appTop t}) := by
    rw [Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image',
      Set.image_singleton]
  have hc2 : (H.comap σ).comap U₁.ι =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {(σ ∣_ U₀).appTop h}) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← morphismRestrict_ι,
      Scheme.IdealSheafData.comap_comp, hh,
      Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image',
      Set.image_singleton]
  rw [hc1, hc2] at hE1
  have hnzd' : ∀ O : U₁.toScheme.Opens, (U₁.toScheme.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op).hom
      (U₁.ι.appTop t) ∈ nonZeroDivisors Γ(U₁.toScheme, O) := fun O => hnzd O
  have hle : Scheme.IdealSheafData.ofIdealTop (Ideal.span {(σ ∣_ U₀).appTop h}) ≤
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {U₁.ι.appTop t}) := by
    rw [← hE1]; exact Scheme.IdealSheafData.mul_le_left _ _
  obtain ⟨y, hy⟩ := exists_eq_mul_of_ofIdealTop_le _ _ hnzd' hle
  refine ⟨y, hy, ?_⟩
  refine cancel_ofIdealTop _ hnzd' ?_
  rw [hE1, hy, ← ofIdealTop_span_mul]

private theorem appLE_top_eq_appTop' {X Y : Scheme.{u}} (f : X ⟶ Y)
    (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) : f.appLE ⊤ ⊤ e = f.appTop := by
  have h : (X.presheaf.map (homOfLE e).op) = 𝟙 _ := X.presheaf.map_id (op (f ⁻¹ᵁ ⊤))
  exact (congrArg (fun m => f.app ⊤ ≫ m) h).trans (Category.comp_id (f.app ⊤))

private theorem appLE_top_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) (a : Γ(Y, ⊤)) :
    (ConcreteCategory.hom (f.appLE ⊤ ⊤ e)) a = (ConcreteCategory.hom f.appTop) a :=
  congrArg (fun m => (ConcreteCategory.hom m) a) (appLE_top_eq_appTop' f e)

/-- The local data of the strict transform: the transformed derivation `s ∂` of a logarithmic
derivation `∂` with `∂ h = 1` takes the value `1` on the generator `h' = s⁻¹ σ^* h` of the
strict transform. -/
private theorem localData_step {k : Type u} [Field k] [CharZero k] {B Y₀ Y₁ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {fY : Y₀ ⟶ B} {DY : Y₀.IdealSheafData}
    (hY : IsLogSmoothOver sB DB fY DY) {K : Y₀.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB fY DY K d) {σ : Y₁ ⟶ Y₀} {t : Γ(Y₁, ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ fY ≫ sB))]
    (hσ : IsCobordantBlowup (fY ≫ sB) K d σ t)
    {H' : Y₀.IdealSheafData} (hH' : IsAdmissibleFor K d H' 1)
    (F : ∀ X₀ : Y₀.Opens,
      Set ((PresheafOfModulesOfCommRing.unit X₀.toScheme.presheaf).Derivation (X₀.ι ≫ fY).c))
    (hloc : LocalData fY DY H' F) :
    LocalData (σ ≫ fY) (DY.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {t})).radical
      (cobordantStrictTransform σ t H') (transformedDerivations fY DY σ t F) := by
  intro x hx
  have hHle : H'.comap σ ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {t ^ 1}) := by
    simpa using hσ.comap_le_ofIdealTop_span_pow hH'
  have hcart := isEffectiveCartierDivisor_ofIdealTop_span hσ
  have hE := DerivTransformAux.comap_eq_pow_mul σ t hcart H' 1 hHle
  have hsup : σ x ∈ H'.support := by
    have h1 : H'.comap σ ≤ cobordantStrictTransform σ t H' := by
      rw [← hE]; exact Scheme.IdealSheafData.mul_le_right _ _
    have h2 := Scheme.IdealSheafData.support_antitone h1 hx
    rwa [Scheme.IdealSheafData.support_comap] at h2
  obtain ⟨U₀, hxU₀, h, hh, D, hDF, hD, hDh⟩ := hloc (σ x) hsup
  have hnzd : ∀ O : (σ ⁻¹ᵁ U₀).toScheme.Opens,
      (σ ⁻¹ᵁ U₀).ι.appLE ⊤ O le_top t ∈ nonZeroDivisors Γ((σ ⁻¹ᵁ U₀).toScheme, O) :=
    fun O => hσ.appLE_mem_nonZeroDivisors (σ ⁻¹ᵁ U₀).ι O
  obtain ⟨h', hh'1, hh'2⟩ := strict_gen σ t hcart U₀ hnzd H' hHle h hh
  obtain ⟨E, hE', hEval⟩ := CbFlemAux.exists_E hY hK hσ F (fun _ : Fin 1 => D)
    (fun _ => ⟨hDF, hD⟩)
  refine ⟨σ ⁻¹ᵁ U₀, hxU₀, h', hh'2, E 0, (hE' 0).1, (hE' 0).2, ?_⟩
  have hUV : (⊤ : (σ ⁻¹ᵁ U₀).toScheme.Opens) ≤ ((σ ⁻¹ᵁ U₀).ι ≫ σ) ⁻¹ᵁ U₀ := fun z _ => z.2
  have hEt : (E 0).d (X := op ⊤) ((σ ⁻¹ᵁ U₀).ι.appTop t) = 0 := by
    have e : ((σ ⁻¹ᵁ U₀).ι.appLE ⊤ ⊤ (by simp)) t = (σ ⁻¹ᵁ U₀).ι.appTop t :=
      appLE_top_apply _ _ t
    rw [← e]; exact (hEval 0 ⊤).1
  have htop : (⊤ : U₀.toScheme.Opens) ≤ U₀.ι ⁻¹ᵁ U₀ := MaxContactAux.top_le_preimage U₀
  have hA : ∀ g : Γ(Y₀, U₀), (((σ ⁻¹ᵁ U₀).ι ≫ σ).appLE U₀ ⊤ hUV) g =
      (σ ∣_ U₀).appTop (U₀.topIso.inv g) := by
    intro g
    have hc : (σ ∣_ U₀) ≫ U₀.ι = (σ ⁻¹ᵁ U₀).ι ≫ σ := morphismRestrict_ι σ U₀
    have key : ∀ (m m' : (σ ⁻¹ᵁ U₀).toScheme ⟶ Y₀) (hm : m = m') (e1 : ⊤ ≤ m ⁻¹ᵁ U₀)
        (e2 : ⊤ ≤ m' ⁻¹ᵁ U₀), (m.appLE U₀ ⊤ e1) g = (m'.appLE U₀ ⊤ e2) g := by
      intro m m' hm; subst hm; intros; rfl
    have e1 : (⊤ : (σ ⁻¹ᵁ U₀).toScheme.Opens) ≤ ((σ ∣_ U₀) ≫ U₀.ι) ⁻¹ᵁ U₀ := fun z _ =>
      ((σ ∣_ U₀) z).2
    rw [← key _ _ hc e1 hUV]
    have h2 := Scheme.Hom.appLE_comp_appLE (σ ∣_ U₀) U₀.ι U₀ ⊤ ⊤ htop
      (Scheme.Hom.preimage_top (σ ∣_ U₀)).ge
    have h3 := congrArg (fun m => (ConcreteCategory.hom m) g) h2
    simp only [CommRingCat.comp_apply] at h3
    rw [← h3, MaxContactAux.appLE_top_eq U₀ g htop, appLE_top_apply]
  have hg1 : act D U₀ le_rfl (U₀.topIso.hom h) = 1 := by
    rw [MaxContactAux.act_self, Iso.hom_inv_id_apply, hDh]; exact map_one _
  have hEg := (hEval 0 ⊤).2 U₀ le_rfl hUV (U₀.topIso.hom h)
  rw [hA, Iso.hom_inv_id_apply, hg1, hA 1, map_one, map_one, mul_one] at hEg
  have e : ((σ ⁻¹ᵁ U₀).ι.appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge) t =
      (σ ⁻¹ᵁ U₀).ι.appTop t := appLE_top_apply _ _ t
  have hEg' : (E 0).d (X := op ⊤) ((σ ∣_ U₀).appTop h) = (σ ⁻¹ᵁ U₀).ι.appTop t :=
    hEg.trans e
  have hnz : (σ ⁻¹ᵁ U₀).ι.appTop t ∈ nonZeroDivisors Γ((σ ⁻¹ᵁ U₀).toScheme, ⊤) := by
    rw [← e]; exact hnzd ⊤
  have hd := (E 0).d_mul ((σ ⁻¹ᵁ U₀).ι.appTop t) h'
  rw [← hh'1, hEg'] at hd
  obtain ⟨z, hz⟩ : ∃ z : Γ((σ ⁻¹ᵁ U₀).toScheme, ⊤), z = (E 0).d (X := op ⊤) h' := ⟨_, rfl⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z : Γ((σ ⁻¹ᵁ U₀).toScheme, ⊤), z = (E 0).d (X := op ⊤)
    ((σ ⁻¹ᵁ U₀).ι.appTop t) := ⟨_, rfl⟩
  have hz₂0 : z₂ = 0 := hz₂.trans hEt
  have hd' : (σ ⁻¹ᵁ U₀).ι.appTop t = (σ ⁻¹ᵁ U₀).ι.appTop t * z + h' * z₂ := by
    rw [hz, hz₂]; exact hd
  rw [hz₂0, mul_zero, add_zero] at hd'
  have h5 : (σ ⁻¹ᵁ U₀).ι.appTop t * (z - 1) = 0 := by
    rw [mul_sub, mul_one]; exact sub_eq_zero.2 hd'.symm
  have h6 := mem_nonZeroDivisors_iff_left.1 hnz _ h5
  exact hz.symm.trans (sub_eq_zero.1 h6)

/-- The ideal of a closed subscheme generated by one section on an affine open is generated on
every smaller open by the corresponding global section. -/
private theorem comap_eq_ofIdealTop_of_span {W : Scheme.{u}} (H : W.IdealSheafData)
    (U : W.affineOpens) (s : Γ(W, U.1)) (hHU : H.ideal U = Ideal.span {s})
    (U₂ : W.Opens) (hle : U₂ ≤ U.1) :
    H.comap U₂.ι = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {U₂.topIso.inv (Helpers_lem_tzn1_mk_derivative_ideal_coherent.rs hle s)}) := by
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  have e : V.1 ≤ U₂.ι ⁻¹ᵁ U.1 := fun z _ => hle z.2
  have e₂ : V.1 ≤ U₂.ι ⁻¹ᵁ U₂ := fun z _ => z.2
  rw [Scheme.IdealSheafData.ideal_comap_of_isAffineOpen H U₂.ι U V e, hHU,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Ideal.map_span, Set.image_singleton,
    Set.image_singleton]
  congr 2
  have h1 := Scheme.Hom.map_appLE U₂.ι e₂ (homOfLE hle).op
  have h2 := congrArg (fun m => (ConcreteCategory.hom m) s) h1
  simp only [CommRingCat.comp_apply] at h2
  have h3 := Scheme.Hom.appLE_map U₂.ι (U := U₂) (V := ⊤) (V' := V.1) (by exact fun z _ => z.2)
    (homOfLE le_top).op
  have h4 := congrArg (fun m => (ConcreteCategory.hom m)
    (Helpers_lem_tzn1_mk_derivative_ideal_coherent.rs hle s)) h3
  simp only [CommRingCat.comp_apply] at h4
  rw [MaxContactAux.appLE_top_eq U₂ _ (fun z _ => z.2)] at h4
  exact h2.symm.trans h4.symm

/-- A logarithmic derivation whose value on a section is a unit can be rescaled so that the value
is `1`. -/
private theorem exists_normalized_derivation {Y B : Scheme.{u}} {g : Y ⟶ B}
    (D : (PresheafOfModulesOfCommRing.unit Y.presheaf).Derivation g.c) (DY : Y.IdealSheafData)
    (hD : IsLogDerivation DY D) (h u : Γ(Y, ⊤)) (hu : IsUnit u)
    (hDh : D.d (X := op ⊤) h = u) :
    ∃ D' : (PresheafOfModulesOfCommRing.unit Y.presheaf).Derivation g.c,
      IsLogDerivation DY D' ∧ D'.d (X := op ⊤) h = (1 : Γ(Y, ⊤)) := by
  obtain ⟨v, rfl⟩ := hu
  refine ⟨Helpers_lem_tzn1_al_centre_descends_euler.lincomb g
    (fun _ : Unit => ((v⁻¹ : Units _) : Γ(Y, ⊤))) (fun _ => D), ?_, ?_⟩
  · intro V a ha
    rw [Helpers_lem_tzn1_al_centre_descends_euler.lincomb_d]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    have h1 := Ideal.mul_mem_left (DY.ideal V)
      (Y.presheaf.map (homOfLE le_top : V.1 ⟶ ⊤).op ((v⁻¹ : Units _) : Γ(Y, ⊤))) (hD V a ha)
    exact h1
  · rw [Helpers_lem_tzn1_al_centre_descends_euler.lincomb_d]
    simp only [Finset.univ_unique, Finset.sum_singleton, hDh,
      Helpers_lem_tzn1_al_centre_descends_euler.res_top]
    exact v.inv_mul

/-- At stage `0`: a `B`-submanifold of codimension `1` is locally generated by a section `h` with a
logarithmic derivation `∂`, `∂ h = 1`. -/
private theorem localData_zero {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) {H : W.IdealSheafData}
    (hsub : IsSubmanifoldOverBase sB DB f DW H 1) :
    LocalData f DW H (fun _ => Set.univ) := by
  intro x hx
  unfold IsSubmanifoldOverBase at hsub
  obtain ⟨U, hxU, s, hrel, hHU⟩ := hsub x hx
  have hHU' : H.ideal U = Ideal.span {s 0} := by
    rw [hHU, Set.range_unique]; rfl
  have hmax : W.presheaf.germ U.1 x hxU (s 0) ∈ IsLocalRing.maximalIdeal (W.presheaf.stalk x) := by
    have hmem : x ∈ W.zeroLocus (U := U.1) (H.ideal U) :=
      (Scheme.IdealSheafData.mem_support_iff_of_mem hxU).1 hx
    have hsH : s 0 ∈ H.ideal U := by rw [hHU']; exact Ideal.mem_span_singleton_self _
    have hnb : x ∉ W.basicOpen (s 0) :=
      (Scheme.mem_zeroLocus_iff W (H.ideal U : Set Γ(W, U.1)) x).1 hmem (s 0) hsH
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    exact hnb ((Scheme.mem_basicOpen _ (s 0) x hxU).2 hunit)
  have hrel' : IsRelativeParameters sB DB f DW ![W.presheaf.germ U.1 x hxU (s 0)] := by
    have heq : (fun i : Fin 1 => W.presheaf.germ U.1 x hxU (s i)) =
        ![W.presheaf.germ U.1 x hxU (s 0)] := by
      funext i; fin_cases i; rfl
    rw [← heq]; exact hrel
  obtain ⟨W₀, hw, δ, hδ, s', hs1, hs2⟩ := (hW.isRelativeParameters_iff_exists_isUnit hmax).1 hrel'
  have hs1' : W₀.toScheme.presheaf.germ (W₀.ι ⁻¹ᵁ U.1) ⟨x, hw⟩ hxU (W₀.ι.app U.1 (s 0)) =
      W₀.toScheme.presheaf.germ ⊤ ⟨x, hw⟩ trivial s' :=
    (Scheme.Hom.germ_stalkMap_apply W₀.ι U.1 ⟨x, hw⟩ hxU (s 0)).symm.trans hs1
  obtain ⟨V₀, hxV₀, iU, iV, hV₀⟩ :=
    TopCat.Presheaf.germ_eq W₀.toScheme.presheaf (U := W₀.ι ⁻¹ᵁ U.1) (V := ⊤) ⟨x, hw⟩ hxU
      (show (⟨x, hw⟩ : W₀.toScheme) ∈ (⊤ : W₀.toScheme.Opens) from trivial) _ _ hs1'
  have hxr : (⟨x, hw⟩ : W₀.toScheme) ∈ W₀.toScheme.basicOpen (δ.d (X := op ⊤) s') :=
    (Scheme.mem_basicOpen W₀.toScheme (U := ⊤) _ ⟨x, hw⟩
      (show (⟨x, hw⟩ : W₀.toScheme) ∈ (⊤ : W₀.toScheme.Opens) from trivial)).2 hs2
  set V₂ : W₀.toScheme.Opens := V₀ ⊓ W₀.toScheme.basicOpen (δ.d (X := op ⊤) s') with hV₂
  have hxV₂ : (⟨x, hw⟩ : W₀.toScheme) ∈ V₂ := ⟨hxV₀, hxr⟩
  have hV₂V₀ : V₂ ≤ V₀ := inf_le_left
  have hV₂r : V₂ ≤ W₀.toScheme.basicOpen (δ.d (X := op ⊤) s') := inf_le_right
  have hV₂U : V₂ ≤ W₀.ι ⁻¹ᵁ U.1 := hV₂V₀.trans (leOfHom iU)
  set U₂ : W.Opens := W₀.ι ''ᵁ V₂ with hU₂
  have hU₂W₀ : U₂ ≤ W₀ := W₀.ι_image_le V₂
  have hU₂U : U₂ ≤ U.1 := by
    rintro _ ⟨v, hv, rfl⟩
    exact hV₂U hv
  have hxU₂ : x ∈ U₂ := ⟨⟨x, hw⟩, hxV₂, rfl⟩
  obtain ⟨D', hD'log, hD'act⟩ := MaxContactAux.exists_restrict_der f hU₂W₀ δ DW hδ
  set a : Γ(W, U₂) := Helpers_lem_tzn1_mk_derivative_ideal_coherent.rs hU₂U (s 0) with ha
  set h : Γ(U₂.toScheme, ⊤) := U₂.topIso.inv a with hh
  have hhh : H.comap U₂.ι = Scheme.IdealSheafData.ofIdealTop (Ideal.span {h}) :=
    comap_eq_ofIdealTop_of_span H U (s 0) hHU' U₂ hU₂U
  have hy : (ConcreteCategory.hom (W₀.ι.appLE U.1 V₂ hV₂U)) (s 0) =
      (ConcreteCategory.hom (W₀.toScheme.presheaf.map (homOfLE (le_top : V₂ ≤ ⊤)).op)) s' := by
    have e1 : (ConcreteCategory.hom (W₀.ι.appLE U.1 V₂ hV₂U)) (s 0) =
        (ConcreteCategory.hom (W₀.toScheme.presheaf.map (homOfLE hV₂V₀).op))
          ((ConcreteCategory.hom (W₀.toScheme.presheaf.map iU.op))
            ((ConcreteCategory.hom (W₀.ι.app U.1)) (s 0))) := by
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
    have e2 : (ConcreteCategory.hom (W₀.toScheme.presheaf.map (homOfLE (le_top : V₂ ≤ ⊤)).op)) s' =
        (ConcreteCategory.hom (W₀.toScheme.presheaf.map (homOfLE hV₂V₀).op))
          ((ConcreteCategory.hom (W₀.toScheme.presheaf.map iV.op)) s') := by
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
    rw [e1, e2, hV₀]
  have hy2 : (ConcreteCategory.hom (W₀.ι.appIso V₂).hom) a =
      (ConcreteCategory.hom (W₀.ι.appLE U.1 V₂ hV₂U)) (s 0) := by
    have h1 := Scheme.Hom.map_appLE W₀.ι (U := U₂) (V := V₂) (W₀.ι.preimage_image_eq V₂).ge
      (homOfLE hU₂U).op
    have h2 := congrArg (fun m => (ConcreteCategory.hom m) (s 0)) h1
    simp only [CommRingCat.comp_apply] at h2
    have h0 := Scheme.Hom.appIso_hom' W₀.ι V₂
    rw [h0]
    exact h2
  set y : Γ(W₀.toScheme, V₂) :=
    (ConcreteCategory.hom (W₀.toScheme.presheaf.map (homOfLE (le_top : V₂ ≤ ⊤)).op)) s' with hydef
  have hinv : (ConcreteCategory.hom (W₀.ι.appIso V₂).inv) y = a := by
    rw [← hy, ← hy2, Iso.hom_inv_id_apply]
  have hdd := appIso_inv_dd δ V₂ y
  rw [hinv] at hdd
  have hddy : dd δ V₂ y =
      (ConcreteCategory.hom (W₀.toScheme.presheaf.map (homOfLE (le_top : V₂ ≤ ⊤)).op))
        (δ.d (X := op ⊤) s') := dd_map δ (le_top : V₂ ≤ ⊤) s'
  have hunit_r : IsUnit ((ConcreteCategory.hom
      (W₀.toScheme.presheaf.map (homOfLE (le_top : V₂ ≤ ⊤)).op)) (δ.d (X := op ⊤) s')) := by
    have h1 := RingedSpace.isUnit_res_basicOpen W₀.toScheme.toRingedSpace (δ.d (X := op ⊤) s')
    have h2 := h1.map (ConcreteCategory.hom (W₀.toScheme.presheaf.map (homOfLE hV₂r).op))
    have e : ∀ r : Γ(W₀.toScheme, ⊤), (ConcreteCategory.hom
        (W₀.toScheme.presheaf.map (homOfLE (le_top : V₂ ≤ ⊤)).op)) r =
        (ConcreteCategory.hom (W₀.toScheme.presheaf.map (homOfLE hV₂r).op))
          ((ConcreteCategory.hom (W₀.toScheme.presheaf.map
            (homOfLE (W₀.toScheme.basicOpen_le (δ.d (X := op ⊤) s'))).op)) r) := by
      intro r
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
    rw [e (δ.d (X := op ⊤) s')]
    exact h2
  have hu_act : IsUnit (act δ U₂ (image_le W₀ V₂) a) := by
    rw [← hdd, hddy]
    exact hunit_r.map _
  have hact := MaxContactAux.act_self D' a
  have hDh : D'.d (X := op ⊤) h = (ConcreteCategory.hom U₂.topIso.inv) (act D' U₂ le_rfl a) :=
    ((Iso.hom_inv_id_apply U₂.topIso (D'.d (X := op ⊤) h)).symm).trans
      (congrArg (ConcreteCategory.hom U₂.topIso.inv) hact.symm)
  have hu : IsUnit ((ConcreteCategory.hom U₂.topIso.inv) (act D' U₂ le_rfl a)) := by
    rw [hD'act U₂ le_rfl a]
    exact hu_act.map _
  obtain ⟨D'', hD''log, hD''h⟩ := exists_normalized_derivation D' (DW.comap U₂.ι) hD'log h _ hu hDh
  exact ⟨U₂, hxU₂, h, hhh, D'', Set.mem_univ _, hD''log, hD''h⟩

/-- The invariant of the induction along `S`: the stage `H'_k ≅ H_k`. It records that the
identification lies over `B` and respects the boundaries, that near `H'_k` there are local
generators `h_k` with a transformed derivation `∂_k`, `∂_k h_k = 1`, and, when `τ` is admissible
for the restrictions of the derivative ideals, that `S` is admissible for `(ℐ, a)`, that `H'_k`
is a maximal contact for the running transform, and that the running transforms of the derivative
ideals restrict to those of `τ` (`𝒢_{j,k} 𝒪_{H_k} = 𝒯_{j,k}`). -/
private structure Rel (I : W.IdealSheafData) (a : ℕ) (H : W.IdealSheafData)
    {n : ℕ} {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fY ≫ sB))}
    {sY : Fin n → Γ(Y, ⊤)} (S : CobordantSequence sB DB f DW n Y fY DY actY sY)
    (H' : Y.IdealSheafData) {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {sX : Fin n → Γ(X, ⊤)}
    (τ : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n X fX DX
      actX sX) (e : H'.subscheme ≅ X) : Prop where
  fst_eq : e.hom ≫ fX = H'.subschemeι ≫ fY
  bdry : DX.comap e.hom = (DY.comap H'.subschemeι).radical
  localData : LocalData fY DY H' (Fam S)
  concl : (∀ j < a, StepsAdmissible τ ((logDerivativeIdeal f DW j I).comap H.subschemeι)
        (a - j)) →
    StepsAdmissible S I a ∧
    MarkedIdeal.IsMaximalContact sB DB fY DY ⟨S.transform I a, a⟩ H' ∧
    ∀ j < a, (S.transform (logDerivativeIdeal f DW j I) (a - j)).comap H'.subschemeι =
      (τ.transform ((logDerivativeIdeal f DW j I).comap H.subschemeι) (a - j)).comap e.hom

/-- Induction along `S`: the tower of the hypothesis produces the closed subscheme `H'_n`, the
sequence `τ` and the identification `e`, together with the invariant. -/
private theorem main {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) {H : W.IdealSheafData}
    (hH : 𝔞.IsMaximalContact sB DB f DW H)
    {n : ℕ} {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fY ≫ sB))}
    {sY : Fin n → Γ(Y, ⊤)} (S : CobordantSequence sB DB f DW n Y fY DY actY sY)
    (P : PredT sB DB f DW H n Y) (htower : Tower H S P) :
    ∃ (H' : Y.IdealSheafData) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fX ≫ sB)))
      (sX : Fin n → Γ(X, ⊤))
      (τ : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n X fX DX
        actX sX) (e : H'.subscheme ≅ X), P H' τ e ∧ Rel 𝔞.I 𝔞.m H S H' τ e := by
  induction S with
  | nil hW =>
    obtain ⟨hH₀, hP⟩ := htower
    refine ⟨H, _, _, _, _, _, _, _, hP, ?_⟩
    refine ⟨by simp, by simp, ?_,
      fun _ ↦ ⟨trivial, hH, fun j _ ↦ by simp [CobordantSequence.transform]⟩⟩
    exact localData_zero hW hH.1
  | snoc S₀ K d hK cK cW σ t act' hb sσ st hX' hact' ih =>
    rename_i n₀ Y₀ fY₀ DY₀ actY₀ sY₀ Y₁
    obtain ⟨H'₀, X₀, fX₀, DX₀, actX₀, sX₀, τ₀, e₀, hP₀, hR₀⟩ := ih _ htower
    obtain ⟨KH, hKH, comapKH, comapJH, X', σH, sH, actX', hcbH, smulσH, smulsH, hX'', hactX',
      e', g, hpush, hg, he', hsH, hP⟩ := hP₀
    refine ⟨_, _, _, _, _, _, _, e', hP, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · show e'.hom ≫ σH ≫ fX₀ = _ ≫ σ ≫ _
      rw [← Category.assoc, he', Category.assoc, hR₀.fst_eq, ← Category.assoc, hg,
        Category.assoc]
    · exact bdry_step _ _ σ t σH sH H'₀.subschemeι _ e₀.hom e'.hom g hR₀.bdry hg he' hsH
    · obtain ⟨inst, -, hblow⟩ := id hb
      exact localData_step (DerivTransformAux.logSmooth_of_seq S₀) hK hblow
        hpush.le_weightedSectionIdeal_one (Fam S₀) hR₀.localData
    · intro hadm
      obtain ⟨hA₀, hM₀, hG₀⟩ := hR₀.concl fun j hj ↦ (hadm j hj).1
      obtain ⟨inst, -, hblow⟩ := id hb
      have hA : IsAdmissibleFor K d (S₀.transform 𝔞.I 𝔞.m) 𝔞.m := by
        have hY₀ := DerivTransformAux.logSmooth_of_seq S₀
        have hW0 := DerivAdmissibleAux.logSmooth_base S₀
        have hFT : CbFlemAux.FT f DW (fun _ => Set.univ) := fun y =>
          MaxContactAux.exists_local_generators hW0 y
        have hFTY := DerivTransformAux.ft_famRec (fun _ => Set.univ) hFT S₀
        refine le_weightedSectionIdeal_of_localData hY₀ hM₀.1 hpush (Fam S₀) hR₀.localData
          (fun i ↦ logDerivativeIdeal fY₀ DY₀ i (S₀.transform 𝔞.I 𝔞.m) (Fam S₀)) ?_ ?_
        · intro i _ U D hDF hD V g hg
          exact iterate_mem_logDerivativeIdeal (Fam S₀) hFTY U D hDF hD i V g hg
        · intro i hi
          have hmain := DerivTransformAux.main_aux (fun _ => Set.univ) hFT S₀ 𝔞.I 𝔞.m i hi.le
            hA₀ (fun j _ ↦ DerivAdmissibleAux.derivative_steps hW0 S₀ 𝔞.I 𝔞.m j hA₀)
          have hmain' : logDerivativeIdeal fY₀ DY₀ i (S₀.transform 𝔞.I 𝔞.m) (Fam S₀) =
              ⨆ (j : ℕ) (_ : j ≤ i), S₀.transform (logDerivativeIdeal f DW j 𝔞.I) (𝔞.m - j) :=
            hmain
          show (logDerivativeIdeal fY₀ DY₀ i (S₀.transform 𝔞.I 𝔞.m) (Fam S₀)).comap
            H'₀.subschemeι ≤ _
          rw [hmain', comap_iSup_sheaf]
          refine iSup_le fun j ↦ ?_
          rw [comap_iSup_sheaf]
          refine iSup_le fun hji ↦ ?_
          have hjlt : j < 𝔞.m := lt_of_le_of_lt hji hi
          rw [hG₀ j hjlt]
          have hd := hpush.isToroidalCentre.pos
          calc (τ₀.transform ((logDerivativeIdeal f DW j 𝔞.I).comap H.subschemeι) (𝔞.m - j)).comap
                e₀.hom
              ≤ (weightedSectionIdeal KH d ((𝔞.m - j : ℕ) : ℤ)).comap e₀.hom :=
                Scheme.IdealSheafData.comap_mono _ (hadm j hjlt).2
            _ = weightedSectionIdeal (KH.comap e₀.hom) d ((𝔞.m - j : ℕ) : ℤ) :=
                (weightedSectionIdeal_comap_of_smooth e₀.hom KH hd _).symm
            _ ≤ weightedSectionIdeal (KH.comap e₀.hom) d ((𝔞.m - i : ℕ) : ℤ) :=
                (weightedSectionIdeal_mul_le_and_antitone _ d).2 (by omega)
      refine ⟨⟨hA₀, hA⟩, ?_, ?_⟩
      · exact hM₀.cobordantStrictTransform ha (DerivTransformAux.logSmooth_of_seq S₀) hK hblow hA
          hpush.le_weightedSectionIdeal_one
      · intro j hj
        obtain ⟨instH, -, hblowH⟩ := id hcbH
        have hW0 := DerivAdmissibleAux.logSmooth_base S₀
        have hStep := DerivAdmissibleAux.derivative_steps hW0
          (S₀.snoc K d hK cK cW σ t act' hb sσ st hX' hact') 𝔞.I 𝔞.m j ⟨hA₀, hA⟩
        have hGle := hblow.comap_le_ofIdealTop_span_pow hStep.2
        have hTle := hblowH.comap_le_ofIdealTop_span_pow (hadm j hj).2
        exact cct_restrict _ _ (𝔞.m - j) σ t σH sH H'₀.subschemeι _ _ e' g
          (isEffectiveCartierDivisor_ofIdealTop_span hblow)
          (isEffectiveCartierDivisor_ofIdealTop_span hblowH) hGle hTle (hG₀ j hj) hg he' hsH

private theorem logOrder_anti' {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    (hY : IsLogSmoothOver sB DB fY DY) {X₁ Y₁ : Y.IdealSheafData} (h : Y₁ ≤ X₁) (w : Y) :
    logOrder fY DY X₁ w ≤ logOrder fY DY Y₁ w := by
  have h1 := hY.logOrder_add X₁ Y₁ w
  rw [Scheme.IdealSheafData.add_eq_sup, sup_eq_left.2 h] at h1
  rw [h1]
  exact min_le_right _ _

private theorem comap_homogenizedSum {X Y : Scheme.{u}} (g : Y ⟶ X) {ι : Type*} [Fintype ι]
    (c : ℕ) (𝔞 : ι → MarkedIdeal X) :
    (MarkedIdeal.homogenizedSum c 𝔞).I.comap g =
      (MarkedIdeal.homogenizedSum c
        fun i ↦ (⟨(𝔞 i).I.comap g, (𝔞 i).m⟩ : MarkedIdeal Y)).I := by
  show (⨆ (l : ι → ℕ) (_ : ∑ i, l i * (𝔞 i).m = c), ∏ i, (𝔞 i).I ^ l i).comap g =
    ⨆ (l : ι → ℕ) (_ : ∑ i, l i * (𝔞 i).m = c), ∏ i, ((𝔞 i).I.comap g) ^ l i
  rw [comap_iSup_sheaf]
  refine iSup_congr fun l ↦ ?_
  rw [comap_iSup_sheaf]
  refine iSup_congr fun hl ↦ ?_
  rw [comap_prod_sheaf]
  simp only [comap_pow_sheaf]

/-- The conclusion: from the invariant at the last stage and the order reduction `τ` of the
coefficient ideal, the sequence `S` is an order reduction of `𝔞`. -/
private theorem final {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) {H : W.IdealSheafData}
    (hH : 𝔞.IsMaximalContact sB DB f DW H)
    {n : ℕ} {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fY ≫ sB))}
    {sY : Fin n → Γ(Y, ⊤)} (S : CobordantSequence sB DB f DW n Y fY DY actY sY)
    {H' : Y.IdealSheafData} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {sX : Fin n → Γ(X, ⊤)}
    {τ : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n X fX DX
      actX sX} {e : H'.subscheme ≅ X} (hR : Rel 𝔞.I 𝔞.m H S H' τ e)
    (hτ : MarkedIdeal.IsOrderReduction
      ⟨(𝔞.coefficientIdeal f DW).I.comap H.subschemeι, 𝔞.m.factorial⟩ τ) :
    𝔞.IsOrderReduction S := by
  classical
  have hW := DerivAdmissibleAux.logSmooth_base S
  have hY := DerivTransformAux.logSmooth_of_seq S
  have hXτ := DerivTransformAux.logSmooth_of_seq τ
  let Gr : Fin 𝔞.m → MarkedIdeal H.subscheme := fun i ↦
    ⟨(logDerivativeIdeal f DW i 𝔞.I).comap H.subschemeι, 𝔞.m - i⟩
  have hc : (⟨(𝔞.coefficientIdeal f DW).I.comap H.subschemeι, 𝔞.m.factorial⟩ :
      MarkedIdeal H.subscheme) = MarkedIdeal.homogenizedSum 𝔞.m.factorial Gr :=
    congrArg (fun J ↦ (⟨J, 𝔞.m.factorial⟩ : MarkedIdeal H.subscheme))
      (comap_homogenizedSum H.subschemeι 𝔞.m.factorial
        (fun i : Fin 𝔞.m ↦ (⟨logDerivativeIdeal f DW i 𝔞.I, 𝔞.m - i⟩ : MarkedIdeal W)))
  obtain ⟨hτA, hτS⟩ := hτ
  rw [hc] at hτA hτS
  have hpos : 0 < 𝔞.m.factorial := Nat.factorial_pos _
  have hdvd : ∀ i : Fin 𝔞.m, (Gr i).m ∣ 𝔞.m.factorial := fun i ↦
    Nat.dvd_factorial (by have := i.2; show 0 < 𝔞.m - i; omega) (by show 𝔞.m - i ≤ 𝔞.m; omega)
  have hτA' := (MarkedIdeal.isAdmissible_homogenizedSum_iff hpos hdvd τ).1 hτA
  have hadm : ∀ j < 𝔞.m, StepsAdmissible τ ((logDerivativeIdeal f DW j 𝔞.I).comap H.subschemeι)
      (𝔞.m - j) := fun j hj ↦
    (hτA' ⟨j, hj⟩).elim fun _ h ↦ (stepsAdmissible_of_isAdmissible h).2
  obtain ⟨hA, hM, hG⟩ := hR.concl hadm
  refine ⟨⟨_, DerivAdmissibleAux.isAdmissible_of_stepsAdmissible S _ _ hA⟩, ?_⟩
  refine Set.eq_empty_iff_forall_notMem.2 fun w hw ↦ ?_
  have hwH : w ∈ (H'.support : Set Y) := hM.logSupport_subset_support ha hw
  obtain ⟨p, rfl⟩ : w ∈ Set.range H'.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact hwH
  have hsum := MarkedIdeal.homogenizedSum_transform 𝔞.m.factorial Gr τ hτA' hτA
  rw [hsum, IsLogSmoothOver.logSupport_homogenizedSum hXτ hpos hdvd] at hτS
  have hmem : e.hom p ∈ ⋂ i : Fin 𝔞.m, ((Gr i).transform τ).logSupport fX DX := by
    refine Set.mem_iInter.2 fun i ↦ ?_
    have hi : (i : ℕ) < 𝔞.m := i.2
    have h1 : ((𝔞.m - i : ℕ) : ℕ∞) ≤
        logOrder fY DY (logDerivativeIdeal fY DY i (S.transform 𝔞.I 𝔞.m)) (H'.subschemeι p) := by
      have := MarkedIdeal.logSupport_logDerivativeIdeal hY
        (⟨S.transform 𝔞.I 𝔞.m, 𝔞.m⟩ : MarkedIdeal Y) hi
      have hw' : H'.subschemeι p ∈
          MarkedIdeal.logSupport fY DY (⟨S.transform 𝔞.I 𝔞.m, 𝔞.m⟩ : MarkedIdeal Y) := hw
      rw [← this] at hw'
      exact hw'
    have h2 := HomogEquivAux.transform_le_derivative hW S 𝔞.I (a := 𝔞.m) i hi.le hA
    have h3 := logOrder_anti' hY h2 (H'.subschemeι p)
    have h5 := IsLogSmoothOver.logOrder_le_logOrder_comap_of_isSubmanifoldOverBase hY hM.1
      (S.transform (logDerivativeIdeal f DW i 𝔞.I) (𝔞.m - i)) p
    rw [hG i hi] at h5
    have h6 := hXτ.logOrder_comap_of_smooth e.hom
      (τ.transform ((logDerivativeIdeal f DW i 𝔞.I).comap H.subschemeι) (𝔞.m - i)) p
    rw [hR.fst_eq, hR.bdry, Helpers_lem_tzn1_al_centre_descends_torus_reduction.rad_rad] at h6
    show ((𝔞.m - i : ℕ) : ℕ∞) ≤ logOrder fX DX
      (τ.transform ((logDerivativeIdeal f DW i 𝔞.I).comap H.subschemeι) (𝔞.m - i)) (e.hom p)
    exact h1.trans (h3.trans (h5.trans (le_of_eq h6)))
  rw [hτS] at hmem
  exact hmem

end RestrAux

namespace MarkedIdeal

/-- **Order reduction through a maximal contact.** Let `H` be a maximal contact for the marked
ideal `𝔞 = (ℐ, a)`, `a ≥ 1`, on `(W, D_W, f)`, and let `S` be a cobordant sequence on `W` built
along a cobordant sequence `τ` on `(H, (D_W ∩ H)_red, f|_H)`: starting from `H'_0 = H ≅ H_0`, each
centre `(K_k, d_k)` of `S` is a pushforward of the centre `(K^H_k, d_k)` of `τ` along
`H'_k ≅ H_k`, and the strict transform `H'_{k+1}` of `H'_k` is identified with `H_{k+1}` over
`H'_k ≅ H_k`, compatibly with the exceptional coordinates. If `τ` is an order reduction of
`(𝒞(ℐ, a) 𝒪_H, a!)`, then `S` is an order reduction of `(ℐ, a)`. -/
@[mmp "lem_tzn1_mk_restriction_order_reduction"]
public theorem _root_.MMP.MarkedIdeal.IsMaximalContact.isOrderReduction_of_pushforward
    {k : Type u} [Field k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) {H : W.IdealSheafData}
    (hH : 𝔞.IsMaximalContact sB DB f DW H)
    {n : ℕ} {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fY ≫ sB))}
    {sY : Fin n → Γ(Y, ⊤)} (S : CobordantSequence sB DB f DW n Y fY DY actY sY)
    (htower : CobordantSequence.rec
      (motive := fun n Y _ _ _ _ _ ↦
        (∀ (H' : Y.IdealSheafData) {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
          {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
            (Over.mk (fX ≫ sB))}
          {sX : Fin n → Γ(X, ⊤)},
          CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n X fX DX
            actX sX → (H'.subscheme ≅ X) → Prop) → Prop)
      (fun _ P ↦ ∃ hH₀ : IsLogSmoothOver sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical,
        P H (.nil hH₀) (Iso.refl _))
      (fun {_ _ fY₀ DY₀ _ _} _ K d _ _ _ {_} σW sW _ _ _ _ _ _ ih P ↦
        ih fun H'₀ {X fX DX actX sX} τ₀ e₀ ↦
          ∃ (KH : X.IdealSheafData) (hKH : _) (comapKH : _) (comapJH : _) (X' : Scheme.{u})
            (σH : X' ⟶ X) (sH : Γ(X', ⊤)) (actX' : _) (hcbH : _) (smulσH : _) (smulsH : _)
            (hX' : _) (hactX' : _)
            (e' : (cobordantStrictTransform σW sW H'₀).subscheme ≅ X')
            (g : (cobordantStrictTransform σW sW H'₀).subscheme ⟶ H'₀.subscheme),
            IsCentrePushforward sB DB fY₀ DY₀ H'₀ (KH.comap e₀.hom) K d ∧
            g ≫ H'₀.subschemeι = (cobordantStrictTransform σW sW H'₀).subschemeι ≫ σW ∧
            e'.hom ≫ σH = g ≫ e₀.hom ∧
            e'.hom.appTop sH = (cobordantStrictTransform σW sW H'₀).subschemeι.appTop sW ∧
            P (cobordantStrictTransform σW sW H'₀)
              (τ₀.snoc KH d hKH comapKH comapJH σH sH actX' hcbH smulσH smulsH hX' hactX') e')
      S (fun _ {_ _ _ _ _} τ _ ↦
        IsOrderReduction ⟨(𝔞.coefficientIdeal f DW).I.comap H.subschemeι, 𝔞.m.factorial⟩ τ)) :
    𝔞.IsOrderReduction S := by
  obtain ⟨H', X, fX, DX, actX, sX, τ, e, hP, hR⟩ := RestrAux.main ha hH S _ htower
  exact RestrAux.final ha hH S hR hP

end MarkedIdeal

end MMP

end
