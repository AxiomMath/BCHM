module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.Basic
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.ValuePushforwardEtale
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.EqualityEquivalence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequenceExists
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.PushforwardEqual

/-!
# Two maximal contacts on a common étale scheme

Let `𝓕'` be an order reduction functor in relative logarithmic dimension `≤ n - 1`
(`IsLogOrderReductionFunctor`) over a field of characteristic zero. For `k = 1, 2` let
`(Y_k, ℐ_k, a) ∈ 𝒞_n^max`, let `H_k` be a maximal contact for `(ℐ_k, a)`
(`MarkedIdeal.IsMaximalContact`), `𝒳_k` the ideal of the homogenization `ℋ(ℐ_k, a)`
(`MarkedIdeal.homogenization`), and suppose that the value `τ_k = 𝓕'(H_k, 𝒞(𝒳_k, a) 𝒪_{H_k}, a!)`
(`MarkedIdeal.coefficientIdeal`) is a sequence with labels `λ_k`; let `S_k` be a pushforward
`(i_k)_* τ_k` (`CobordantSequence.IsPushforward`). Let `q_k : Y ⟶ Y_k` be étale with
`q₁^* ℐ₁ = q₂^* ℐ₂`, `f_{Y₁} q₁ = f_{Y₂} q₂` and `q₁⁻¹(D_{Y₁})_red = q₂⁻¹(D_{Y₂})_red`, `Y`
carrying this common log smooth structure. Then any reduced pullbacks `A_k` of `(S_k, λ_k)` along
`q_k` are equal: `A₂` is equal to `A₁` through some morphism of last stages.

## Main results

* `MarkedIdeal.exists_equalThrough_of_etale_of_isMaximalContact`: the reduced pullbacks along
  `q₁` and `q₂` of pushforwards of the values of `𝓕'` at two maximal contacts are equal through
  some morphism.

## Implementation notes

* The common structure on `Y` is a structure morphism `fY` and a boundary `DY` together with the
  equations `q_k ≫ f_k = fY` and `(D_k.comap q_k).radical = DY` for `k = 1, 2`, the structure of
  an étale pullback. The common pullback of the marked ideals is the pair of equations
  `𝔞₁.m = 𝔞₂.m` and `𝔞₁.I.comap q₁ = 𝔞₂.I.comap q₂`.
* "`τ_k` is a sequence" is the equation `F' … = some ⟨…, ⟨(τ_k, l_k), _⟩⟩`.
* "`A₂` is equal to `A₁` through `ψ`" is the relation of
  `CobordantSequence.IsReducedPullback.exists_equalThrough`, written by the recursor of
  `CobordantSequence`: the lengths and labels agree and there are isomorphisms of the stages
  compatible with the blow-downs, the exceptional coordinates and the ideals of sections of the
  centres, the last one being `ψ`.
* Abramovich–Temkin–Włodarczyk work over `ℂ`; here the base field is any algebraically closed
  field of characteristic zero.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §2.9
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace MarkedIdeal

/-- The étale pullback of the value of `F'` at a maximal contact, with the structure `(fY, DY)`
and the marked ideal `𝔞Y` on `Y` given by equations: `H.comap q` is a maximal contact for `𝔞Y`,
the value of `F'` at its restricted coefficient ideal is a sequence `τY`, and every pushforward
`S'` of `τY` along `H.comap q` (one exists) is equal through some morphism to any reduced
pullback `A` of a pushforward of `τ`. -/
private theorem exists_value_isPushforward_of_etale_aux {k : Type u} [Field k] [CharZero k]
    {n : ℤ}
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
    {B Y₀ Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f₀ : Y₀ ⟶ B}
    {D₀ : Y₀.IdealSheafData} {𝔞 : MarkedIdeal Y₀} {H : Y₀.IdealSheafData}
    (h𝔞 : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f₀ D₀ ∧
      (∀ (y : Y₀) (c : ToroidalChartOverBase sB DB f₀ D₀ y), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ 𝔞.HasMaximalLogOrder f₀ D₀)
    (hH : 𝔞.IsMaximalContact sB DB f₀ D₀ H)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))}
    {sX : Fin m → Γ(X, ⊤)}
    {τ : CobordantSequence sB DB (H.subschemeι ≫ f₀) (D₀.comap H.subschemeι).radical m X fX DX
      actX sX}
    {l : Fin m → Label} {hl : τ.IsLabelling l}
    (hτ : F' sB DB (H.subschemeι ≫ f₀) (D₀.comap H.subschemeι).radical
      ⟨(coefficientIdeal f₀ D₀ (homogenization f₀ D₀ 𝔞)).I.comap H.subschemeι, 𝔞.m.factorial⟩ =
      some ⟨m, X, fX, DX, actX, sX, ⟨(τ, l), hl⟩⟩)
    {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {sZ : Fin m → Γ(Z, ⊤)} {S : CobordantSequence sB DB f₀ D₀ m Z fZ DZ actZ sZ}
    {H' : Z.IdealSheafData} {e : H'.subscheme ≅ X}
    (hS : CobordantSequence.IsPushforward H τ S H' e)
    (q : Y ⟶ Y₀) [Etale q] {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    (hf : q ≫ f₀ = fY) (hD : (D₀.comap q).radical = DY)
    {𝔞Y : MarkedIdeal Y} (h𝔞Y : (⟨𝔞.I.comap q, 𝔞.m⟩ : MarkedIdeal Y) = 𝔞Y)
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
      (Over.mk (fZ₁ ≫ sB))}
    {sZ₁ : Fin m₁ → Γ(Z₁, ⊤)}
    {A : CobordantSequence sB DB fY DY m₁ Z₁ fZ₁ DZ₁ actZ₁ sZ₁}
    {lA : Fin m₁ → Label} {h : Z₁ ⟶ Z}
    (hA : CobordantSequence.IsReducedPullback q S l A lA h) :
    (IsSNCBase sB DB ∧ IsLogSmoothOver sB DB fY DY ∧
      (∀ (y : Y) (c : ToroidalChartOverBase sB DB fY DY y), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞Y.m ∧ 𝔞Y.HasMaximalLogOrder fY DY) ∧
    𝔞Y.IsMaximalContact sB DB fY DY (H.comap q) ∧
    ∃ (mY : ℕ) (XY : Scheme.{u}) (fXY : XY ⟶ B) (DXY : XY.IdealSheafData)
      (actXY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mY).X
        (Over.mk (fXY ≫ sB)))
      (sXY : Fin mY → Γ(XY, ⊤))
      (τY : CobordantSequence sB DB ((H.comap q).subschemeι ≫ fY)
        (DY.comap (H.comap q).subschemeι).radical mY XY fXY DXY actXY sXY)
      (lY : Fin mY → Label) (hlY : τY.IsLabelling lY),
      F' sB DB ((H.comap q).subschemeι ≫ fY) (DY.comap (H.comap q).subschemeι).radical
          ⟨(coefficientIdeal fY DY (homogenization fY DY 𝔞Y)).I.comap (H.comap q).subschemeι,
            𝔞Y.m.factorial⟩ =
        some ⟨mY, XY, fXY, DXY, actXY, sXY, ⟨(τY, lY), hlY⟩⟩ ∧
      ∃ (W' : Scheme.{u}) (fW' : W' ⟶ B) (DW' : W'.IdealSheafData)
        (actW' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mY).X
          (Over.mk (fW' ≫ sB)))
        (sW' : Fin mY → Γ(W', ⊤)) (S' : CobordantSequence sB DB fY DY mY W' fW' DW' actW' sW')
        (HW' : W'.IdealSheafData) (e' : HW'.subscheme ≅ XY),
        CobordantSequence.IsPushforward (H.comap q) τY S' HW' e' ∧
        ∃ φ : W' ⟶ Z₁,
          -- `(S', lY)` is equal to `(A, lA)` through `φ`
          CobordantSequence.rec
            (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
              ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
                (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                  (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
                  (Over.mk (fX₂ ≫ sB)))
                (t₂ : Fin n₂ → Γ(X₂, ⊤)),
                CobordantSequence sB DB fY DY n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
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
            A lA mY W' fW' DW' actW' sW' S' lY φ := by
  subst hf hD h𝔞Y
  obtain ⟨hY, -, mT, ZT, fZT, DZT, actT, tT, T, lT, hT, hred,
      ⟨mY, XY, fXY, DXY, actXY, sXY, τY, lY, hlY, ψ, hFY, hE⟩, hpush⟩ :=
    hH.exists_value_isReducedPullback_isPushforward_of_etale hF h𝔞 hτ q
  obtain ⟨hHY, -⟩ := hH.coefficientIdeal_comap_subschemeMap_of_etale h𝔞.2.1 q
  obtain ⟨rfl, hlA, act₂, t₂, S₂, HY, e'', hact, ht, hS₂, hP⟩ := hpush hS hA
  cases hlA
  cases hact
  cases ht
  cases hS₂
  obtain ⟨W', fW', DW', actW', sW', S', HW', e', hS', -⟩ :=
    CobordantSequence.exists_isPushforward hY.2.1 hHY.1 τY
  obtain ⟨φ, hφ, -⟩ := CobordantSequence.IsPushforward.exists_equalThrough hHY.1 hE hP hS'
  exact ⟨hY, hHY, mY, XY, fXY, DXY, actXY, sXY, τY, lY, hlY, hFY, W', fW', DW', actW', sW', S',
    HW', e', hS', φ, hφ⟩

/-- **Two maximal contacts on a common étale scheme.** Let `F'` be an order reduction functor in
relative logarithmic dimension `≤ n - 1` over an algebraically closed field of characteristic zero.
For `k = 1, 2` let `(Y_k, 𝔞_k) ∈ 𝒞_n^max`, `H_k` a maximal contact for `𝔞_k`, `τ_k` the value of
`F'` at `(H_k, 𝒞(𝒳_k, a) 𝒪_{H_k}, a!)`, a sequence with labels `l_k`, where `𝒳_k` is the ideal of
`ℋ(𝔞_k)`, and `S_k` a pushforward of `τ_k` along `H_k`. Let `q_k : Y ⟶ Y_k` be étale, inducing the
same structure morphism `fY`, boundary `DY` and marked ideal on `Y`. Then for any reduced pullbacks
`(A_k, lA_k)` of `(S_k, l_k)` along `q_k`, `(A₂, lA₂)` is equal to `(A₁, lA₁)` through some
morphism `ψ` of last stages. -/
@[mmp "lem_tzn1_al_maximal_order_value_two_contacts"]
public theorem exists_equalThrough_of_etale_of_isMaximalContact {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] (n : ℤ)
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
    {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    -- the first datum `(Y₁, 𝔞₁) ∈ 𝒞_n^max` with maximal contact `H₁`
    {Y₁ : Scheme.{u}} {f₁ : Y₁ ⟶ B} {D₁ : Y₁.IdealSheafData} {𝔞₁ : MarkedIdeal Y₁}
    (h𝔞₁ : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f₁ D₁ ∧
      (∀ (w : Y₁) (c : ToroidalChartOverBase sB DB f₁ D₁ w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞₁.m ∧ 𝔞₁.HasMaximalLogOrder f₁ D₁)
    {H₁ : Y₁.IdealSheafData} (hH₁ : 𝔞₁.IsMaximalContact sB DB f₁ D₁ H₁)
    -- the second datum `(Y₂, 𝔞₂) ∈ 𝒞_n^max` with maximal contact `H₂`
    {Y₂ : Scheme.{u}} {f₂ : Y₂ ⟶ B} {D₂ : Y₂.IdealSheafData} {𝔞₂ : MarkedIdeal Y₂}
    (h𝔞₂ : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f₂ D₂ ∧
      (∀ (w : Y₂) (c : ToroidalChartOverBase sB DB f₂ D₂ w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞₂.m ∧ 𝔞₂.HasMaximalLogOrder f₂ D₂)
    {H₂ : Y₂.IdealSheafData} (hH₂ : 𝔞₂.IsMaximalContact sB DB f₂ D₂ H₂)
    -- the value `τ₁ = F'(H₁, 𝒞(𝒳₁, a) 𝒪_{H₁}, a!)`, with labels `l₁`
    {m₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {actX₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
      (Over.mk (fX₁ ≫ sB))}
    {sX₁ : Fin m₁ → Γ(X₁, ⊤)}
    {τ₁ : CobordantSequence sB DB (H₁.subschemeι ≫ f₁) (D₁.comap H₁.subschemeι).radical m₁ X₁
      fX₁ DX₁ actX₁ sX₁}
    {l₁ : Fin m₁ → Label} {hl₁ : τ₁.IsLabelling l₁}
    (hτ₁ : F' sB DB (H₁.subschemeι ≫ f₁) (D₁.comap H₁.subschemeι).radical
      ⟨(coefficientIdeal f₁ D₁ (homogenization f₁ D₁ 𝔞₁)).I.comap H₁.subschemeι,
        𝔞₁.m.factorial⟩ =
      some ⟨m₁, X₁, fX₁, DX₁, actX₁, sX₁, ⟨(τ₁, l₁), hl₁⟩⟩)
    -- the value `τ₂ = F'(H₂, 𝒞(𝒳₂, a) 𝒪_{H₂}, a!)`, with labels `l₂`
    {m₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {actX₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₂).X
      (Over.mk (fX₂ ≫ sB))}
    {sX₂ : Fin m₂ → Γ(X₂, ⊤)}
    {τ₂ : CobordantSequence sB DB (H₂.subschemeι ≫ f₂) (D₂.comap H₂.subschemeι).radical m₂ X₂
      fX₂ DX₂ actX₂ sX₂}
    {l₂ : Fin m₂ → Label} {hl₂ : τ₂.IsLabelling l₂}
    (hτ₂ : F' sB DB (H₂.subschemeι ≫ f₂) (D₂.comap H₂.subschemeι).radical
      ⟨(coefficientIdeal f₂ D₂ (homogenization f₂ D₂ 𝔞₂)).I.comap H₂.subschemeι,
        𝔞₂.m.factorial⟩ =
      some ⟨m₂, X₂, fX₂, DX₂, actX₂, sX₂, ⟨(τ₂, l₂), hl₂⟩⟩)
    -- the pushforwards `S₁ = (i₁)_*τ₁` and `S₂ = (i₂)_*τ₂`
    {W₁ : Scheme.{u}} {fW₁ : W₁ ⟶ B} {DW₁ : W₁.IdealSheafData}
    {actW₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
      (Over.mk (fW₁ ≫ sB))}
    {sW₁ : Fin m₁ → Γ(W₁, ⊤)} {S₁ : CobordantSequence sB DB f₁ D₁ m₁ W₁ fW₁ DW₁ actW₁ sW₁}
    {H₁' : W₁.IdealSheafData} {e₁ : H₁'.subscheme ≅ X₁}
    (hS₁ : CobordantSequence.IsPushforward H₁ τ₁ S₁ H₁' e₁)
    {W₂ : Scheme.{u}} {fW₂ : W₂ ⟶ B} {DW₂ : W₂.IdealSheafData}
    {actW₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₂).X
      (Over.mk (fW₂ ≫ sB))}
    {sW₂ : Fin m₂ → Γ(W₂, ⊤)} {S₂ : CobordantSequence sB DB f₂ D₂ m₂ W₂ fW₂ DW₂ actW₂ sW₂}
    {H₂' : W₂.IdealSheafData} {e₂ : H₂'.subscheme ≅ X₂}
    (hS₂ : CobordantSequence.IsPushforward H₂ τ₂ S₂ H₂' e₂)
    -- the étale `q₁, q₂` inducing one structure `(Y, DY, fY)` and one marked ideal on `Y`
    {Y : Scheme.{u}} (q₁ : Y ⟶ Y₁) (q₂ : Y ⟶ Y₂) [Etale q₁] [Etale q₂]
    {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    (hf₁ : q₁ ≫ f₁ = fY) (hf₂ : q₂ ≫ f₂ = fY)
    (hD₁ : (D₁.comap q₁).radical = DY) (hD₂ : (D₂.comap q₂).radical = DY)
    (hm : 𝔞₁.m = 𝔞₂.m) (hI : 𝔞₁.I.comap q₁ = 𝔞₂.I.comap q₂)
    -- the reduced pullbacks `A₁` of `(S₁, l₁)` along `q₁` and `A₂` of `(S₂, l₂)` along `q₂`
    {n₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₁).X
      (Over.mk (fZ₁ ≫ sB))}
    {tZ₁ : Fin n₁ → Γ(Z₁, ⊤)} {A₁ : CobordantSequence sB DB fY DY n₁ Z₁ fZ₁ DZ₁ actZ₁ tZ₁}
    {lA₁ : Fin n₁ → Label} {h₁ : Z₁ ⟶ W₁} (hA₁ : S₁.IsReducedPullback q₁ l₁ A₁ lA₁ h₁)
    {n₂ : ℕ} {Z₂ : Scheme.{u}} {fZ₂ : Z₂ ⟶ B} {DZ₂ : Z₂.IdealSheafData}
    {actZ₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
      (Over.mk (fZ₂ ≫ sB))}
    {tZ₂ : Fin n₂ → Γ(Z₂, ⊤)} {A₂ : CobordantSequence sB DB fY DY n₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂}
    {lA₂ : Fin n₂ → Label} {h₂ : Z₂ ⟶ W₂} (hA₂ : S₂.IsReducedPullback q₂ l₂ A₂ lA₂ h₂) :
    ∃ ψ : Z₂ ⟶ Z₁,
      -- `(A₂, lA₂)` is equal to `(A₁, lA₁)` through `ψ`
      CobordantSequence.rec
        (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
          ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
            (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
              (Over.mk (fX₂ ≫ sB)))
            (t₂ : Fin n₂ → Γ(X₂, ⊤)),
            CobordantSequence sB DB fY DY n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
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
        A₁ lA₁ n₂ Z₂ fZ₂ DZ₂ actZ₂ tZ₂ A₂ lA₂ ψ := by
  have h𝔞Y : (⟨𝔞₂.I.comap q₂, 𝔞₂.m⟩ : MarkedIdeal Y) = ⟨𝔞₁.I.comap q₁, 𝔞₁.m⟩ := by
    rw [hm, hI]
  obtain ⟨hY, hHY₁, mY₁, XY₁, fXY₁, DXY₁, actXY₁, sXY₁, τY₁, lY₁, hlY₁, hFY₁, W'₁, fW'₁, DW'₁,
      actW'₁, sW'₁, S'₁, HW'₁, e'₁, hP₁, φ₁, hφ₁⟩ :=
    exists_value_isPushforward_of_etale_aux hF h𝔞₁ hH₁ hτ₁ hS₁ q₁ hf₁ hD₁ rfl hA₁
  obtain ⟨-, hHY₂, mY₂, XY₂, fXY₂, DXY₂, actXY₂, sXY₂, τY₂, lY₂, hlY₂, hFY₂, W'₂, fW'₂, DW'₂,
      actW'₂, sW'₂, S'₂, HW'₂, e'₂, hP₂, φ₂, hφ₂⟩ :=
    exists_value_isPushforward_of_etale_aux hF h𝔞₂ hH₂ hτ₂ hS₂ q₂ hf₂ hD₂ h𝔞Y hA₂
  obtain ⟨φ, hφ⟩ :=
    exists_isReducedPullback_id_of_isMaximalContact n hF hY hHY₁ hHY₂ hFY₁ hFY₂ hP₁ hP₂
  obtain ⟨hiso₂, hφ₂'⟩ := CobordantSequence.equalThrough_refl_symm_trans.2.1 A₂ lA₂ S'₂ lY₂ φ₂ hφ₂
  have h₁ := CobordantSequence.equalThrough_refl_symm_trans.2.2 A₁ lA₁ S'₁ lY₁ S'₂ lY₂ φ₁ φ
    hφ₁ hφ
  exact ⟨_, CobordantSequence.equalThrough_refl_symm_trans.2.2 A₁ lA₁ S'₂ lY₂ A₂ lA₂ (φ ≫ φ₁)
    (inv φ₂) h₁ hφ₂'⟩

end MarkedIdeal

end MMP

end
