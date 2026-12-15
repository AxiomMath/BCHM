module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Sequence
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Homogenization
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContact
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.OrderReduction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.OrderReductionMaximalContact
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.EquivalentOrderReduction
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizationEquivalent
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizationEquivalent
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Stages

/-!
# Pushforwards of values of an order reduction functor are order reductions

Let `𝓕'` be an order reduction functor in relative logarithmic dimension `≤ n - 1`
(`IsLogOrderReductionFunctor`), and let `(W, ℐ, a) ∈ 𝒞_n^max`: `W` is a log smooth `B`-scheme over
an SNC base `(B, D_B)` all of whose toroidal charts have relative logarithmic dimension `≤ n`, and
`(ℐ, a)` is a marked ideal of maximal order with `a ≥ 1`. Let `𝒳` be the ideal of the
homogenization `ℋ(ℐ, a)` (`MarkedIdeal.homogenization`), `𝒞 = 𝒞(𝒳, a)` its coefficient ideal
(`MarkedIdeal.coefficientIdeal`) and `H` a maximal contact for `(ℐ, a)`
(`MarkedIdeal.IsMaximalContact`) with inclusion `i`. If `τ = 𝓕'(H, 𝒞 𝒪_H, a!)` is a sequence, then
its pushforward `i_*τ` (`CobordantSequence.IsPushforward`) is an order reduction of `(ℐ, a)`
(`MarkedIdeal.IsOrderReduction`).

## Main results

* `IsLogOrderReductionFunctor.isOrderReduction_of_isPushforward`: every pushforward `i_*τ`
  of the value `τ = 𝓕'(H, 𝒞 𝒪_H, a!)` is an order reduction of `(ℐ, a)`.

## Implementation notes

* The class `𝒞_n^max` is spelled out as the hypotheses `IsSNCBase`, `IsLogSmoothOver`, the bound
  on the relative logarithmic dimensions of the toroidal charts, `1 ≤ a` and
  `HasMaximalLogOrder`, the conjuncts of the class in `IsLogOrderReductionFunctor`.
* The submanifold `H` carries the boundary `(D_W ∩ H)_red` and the structure morphism `f|_H`, and
  `𝒞 𝒪_H` is the pullback `𝒞.comap i` along the closed immersion `i : H ⟶ W`.
* The pushforward involves the choice of the cobordant blow-ups, so it is a relation; the
  statement is that every cobordant sequence `S` on `W` which is a pushforward of `τ` is an order
  reduction of `(ℐ, a)`. The labels of `i_*τ` are those of `τ` and play no role in being an order
  reduction.
* The base field `k` is an arbitrary field of characteristic zero, rather than `ℂ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace PushOrdAux

variable {k : Type u} [Field k] {B W : Scheme.{u}}

/-- Monotonicity of the derivative ideal in the ideal. -/
private theorem logDerivativeIdeal_mono_ideal {W B : Scheme.{u}} (f : W ⟶ B)
    (DW : W.IdealSheafData) (a : ℕ) {I I' : W.IdealSheafData} (h : I ≤ I') :
    logDerivativeIdeal f DW a I ≤ logDerivativeIdeal f DW a I' := by
  unfold logDerivativeIdeal
  refine sInf_le_sInf fun J hJ W₀ l hl hδ V g hg => hJ W₀ l hl hδ V g ?_
  exact (Scheme.IdealSheafData.le_def.1 (Scheme.IdealSheafData.comap_mono W₀.ι h) V) hg

/-- The type of the continuation predicates in the tower hypothesis. -/
private abbrev TowerP (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
    (DW : W.IdealSheafData) (H : W.IdealSheafData) (n : ℕ) (Y : Scheme.{u}) : Type (u + 1) :=
  ∀ (H' : Y.IdealSheafData) {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {sX : Fin n → Γ(X, ⊤)},
    CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical n X fX DX
      actX sX → (H'.subscheme ≅ X) → Prop

/-- For a cobordant sequence `S` on `W` and a predicate `P` on cobordant sequences on `H`, the
assertion that the successive strict transforms of `H` under the blow-ups of `S` carry a cobordant
sequence on `H` whose centres push forward to the centres of `S`, and that `P` holds at its end. -/
private noncomputable def Tower (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
    (DW : W.IdealSheafData) (H : W.IdealSheafData)
    {n : ℕ} {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fY ≫ sB))}
    {sY : Fin n → Γ(Y, ⊤)} (S : CobordantSequence sB DB f DW n Y fY DY actY sY) :
    TowerP sB DB f DW H n Y → Prop :=
  CobordantSequence.rec
      (motive := fun n Y _ _ _ _ _ ↦ TowerP sB DB f DW H n Y → Prop)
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
      S

/-- A pushforward satisfies the tower hypothesis for every continuation holding at its end. -/
private theorem tower_of_isPushforward {H : W.IdealSheafData} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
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
    (h : CobordantSequence.IsPushforward H τ S H' e) :
    ∀ P : TowerP sB DB f DW H n Y, P H' τ e → Tower sB DB f DW H S P := by
  induction h with
  | nil hH hW => exact fun P hP ↦ ⟨hH, hP⟩
  | snoc h K' hK' restrict e' g hg he' hs ih =>
    exact fun P hP ↦ ih _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, e', g,
      isCentrePushforward_weightedSectionIdeal hK', hg, he', hs, hP⟩

end PushOrdAux

/-- **Pushforwards of values are order reductions.** Let `F'` be an order reduction functor in
relative logarithmic dimension `≤ n - 1`, and let `(W, ℐ, a) ∈ 𝒞_n^max`. Let `𝒳` be the ideal of
`ℋ(ℐ, a)`, `𝒞 = 𝒞(𝒳, a)`, and `H` a maximal contact for `(ℐ, a)` with inclusion `i`. If
`τ = F'(H, 𝒞 𝒪_H, a!)` is a sequence, then every pushforward `S = i_*τ` is an order reduction of
`(ℐ, a)`. -/
@[mmp "lem_tzn1_al_pushforward_order_reduction"]
public theorem IsLogOrderReductionFunctor.isOrderReduction_of_isPushforward {k : Type u}
    [Field k] [CharZero k] {n : ℤ}
    {F' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hF : IsLogOrderReductionFunctor k (n - 1) false F')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f DW)
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    (ha : 1 ≤ 𝔞.m) (hmax : 𝔞.HasMaximalLogOrder f DW)
    {H : W.IdealSheafData} (hH : 𝔞.IsMaximalContact sB DB f DW H)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))}
    {sX : Fin m → Γ(X, ⊤)}
    {τ : CobordantSequence sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical m X fX DX
      actX sX}
    {l : Fin m → Label} {hl : τ.IsLabelling l}
    (hτ : F' sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical
      ⟨((𝔞.homogenization f DW).coefficientIdeal f DW).I.comap H.subschemeι, 𝔞.m.factorial⟩ =
        some ⟨m, X, fX, DX, actX, sX, ⟨(τ, l), hl⟩⟩)
    {Y : Scheme.{u}} {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    {actY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fY ≫ sB))}
    {sY : Fin m → Γ(Y, ⊤)} {S : CobordantSequence sB DB f DW m Y fY DY actY sY}
    {H' : Y.IdealSheafData} {e : H'.subscheme ≅ X}
    (hS : CobordantSequence.IsPushforward H τ S H' e) :
    𝔞.IsOrderReduction S := by
  have hcls := MarkedIdeal.IsMaximalContact.logOrderReductionClass_coefficientIdeal_comap
    hB hW hdim hH
  have hord := hF.2.1 sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical
    ⟨((𝔞.homogenization f DW).coefficientIdeal f DW).I.comap H.subschemeι, 𝔞.m.factorial⟩
    hcls τ l hl hτ
  have hmono : logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I ≤
      logDerivativeIdeal f DW (𝔞.m - 1) (𝔞.homogenization f DW).I :=
    PushOrdAux.logDerivativeIdeal_mono_ideal f DW _ (HomogEquivAux.le_homog hW 𝔞.I ha)
  have hH' : (𝔞.homogenization f DW).IsMaximalContact sB DB f DW H := ⟨hH.1, hH.2.trans hmono⟩
  have hS' := MarkedIdeal.IsMaximalContact.isOrderReduction_of_pushforward
    (𝔞 := 𝔞.homogenization f DW) ha hH' S
    (PushOrdAux.tower_of_isPushforward hS _ hord)
  exact ((MarkedIdeal.homogenization_isEquivalent hW 𝔞).isOrderReduction_iff S).1 hS'

end MMP

end
