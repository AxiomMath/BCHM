module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.CoefficientEtalePullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.EtalePullbackClass
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.PushforwardPullback

/-!
# Values of order reduction functors and their pushforwards along étale morphisms

Let `𝓕'` be an order reduction functor in relative logarithmic dimension `≤ n - 1`
(`IsLogOrderReductionFunctor`) over a field of characteristic zero, let `(Y₀, ℐ, a) ∈ 𝒞_n^max`,
let `H` be a maximal contact for `(ℐ, a)` (`MarkedIdeal.IsMaximalContact`), `𝒳` the ideal of the
homogenization `ℋ(ℐ, a)` and `𝒞 = 𝒞(𝒳, a)` its coefficient ideal, and suppose the value
`τ = 𝓕'(H, 𝒞 𝒪_H, a!)` is a sequence, with labels `λ`. Let `q : Y ⟶ Y₀` be étale, `Y` carrying the
boundary `q⁻¹(D₀)_red` and the structure morphism `f₀ q`, let `H_Y = q⁻¹(H)` with the restriction
`q_H : H_Y ⟶ H` of `q`, and `𝒞_Y = 𝒞(𝒳_Y, a)` for the ideal `𝒳_Y` of `ℋ(q^*ℐ, a)` formed on `Y`.
Then

* `(Y, q^*ℐ, a) ∈ 𝒞_n^max` and `(H_Y, 𝒞_Y 𝒪_{H_Y}, a!) ∈ 𝒞_{n-1}`;
* some reduced pullback `T` of `(τ, λ)` along `q_H` exists, and the value
  `τ_Y = 𝓕'(H_Y, 𝒞_Y 𝒪_{H_Y}, a!)` is a sequence equal to `T` through some morphism;
* for every pushforward `S = i_*τ` of `τ` along `H`, every reduced pullback `A` of `(S, λ)` along
  `q` has the labels of `T` and is a pushforward `(i_{H_Y})_*T` of `T` along `H_Y`.

Indeed `q` preserves the class `𝒞_n^max`, `H_Y` is a maximal contact and `q_H` is an étale test
morphism along which `𝒞 𝒪_H` pulls back to `𝒞_Y 𝒪_{H_Y}`, so the étale-pullback axiom of
`IsLogOrderReductionFunctor` applies to `q_H`; the last claim is the comparison of reduced
pullbacks of pushforwards along the smooth `q`.

## Main results

* `MarkedIdeal.IsMaximalContact.exists_value_isReducedPullback_isPushforward_of_etale`: the
  pullbacks along `q` stay in the classes, the value `τ_Y` is equal through some morphism to a
  reduced pullback `T` of `τ` along `q_H`, and reduced pullbacks of pushforwards of `τ` are
  pushforwards of `T`.

## Implementation notes

* Membership in `𝒞_n^max` and `𝒞_{n-1}` is the conjunction defining these classes in
  `IsLogOrderReductionFunctor`, in the forms used by
  `MarkedIdeal.exists_isReducedPullback_id_of_isMaximalContact` and
  `MarkedIdeal.IsMaximalContact.logOrderReductionClass_coefficientIdeal_comap`.
* As in `MarkedIdeal.IsMaximalContact.coefficientIdeal_comap_subschemeMap_of_etale`, `H_Y` is the
  ideal sheaf `H.comap q`, `q_H` is
  `AlgebraicGeometry.Scheme.IdealSheafData.subschemeMap (H.comap q) H q _`, the closed subschemes
  carry the restricted structure morphisms and the reduced restricted boundaries, and the
  restriction `𝒥 𝒪_H` of an ideal sheaf is `𝒥.comap H.subschemeι`.
* "`τ` is a sequence" is the equation `𝓕' … = some ⟨…, ⟨(τ, λ), _⟩⟩`. "Equal through" is the
  relation of `CobordantSequence.IsReducedPullback.exists_equalThrough`, written out by the
  recursor of `CobordantSequence`, as in the étale-pullback axiom of `IsLogOrderReductionFunctor`;
  the value `τ_Y` itself need not be a reduced pullback, its centres being determined only up to
  their ideals of sections. A reduced pullback `A` and `T` live a priori over different lengths; as
  in `CobordantSequence.IsPushforward.exists_isPushforward_of_isReducedPullback_of_smooth`, the
  conclusion gives equality of the lengths, the labels up to that transport (`HEq`), and a
  sequence `S₂` agreeing with `A` up to the transport which is a pushforward of `τ_Y`.
* Abramovich–Temkin–Włodarczyk work over `ℂ`; only characteristic zero of the base field is
  assumed.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §5
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.2–5.3
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace MarkedIdeal

/-- **Values and their pushforwards along étale morphisms.** Let `F'` be an order reduction
functor in relative logarithmic dimension `≤ n - 1` over a field of characteristic zero,
`(Y₀, 𝔞) ∈ 𝒞_n^max`, `H` a maximal contact for `𝔞 = (ℐ, a)`, and suppose the value `τ` of `F'` at
`(H, 𝒞 𝒪_H, a!)` is a sequence with labels `l`, where `𝒞 = 𝒞(𝒳, a)` for the ideal `𝒳` of
`ℋ(ℐ, a)`. Let `q : Y ⟶ Y₀` be étale, `Y` with the structure `(q⁻¹(D₀)_red, q ≫ f₀)`,
`H_Y = q⁻¹(H)`, `q_H : H_Y ⟶ H` the restriction of `q` and `𝒞_Y = 𝒞(𝒳_Y, a)` for the ideal `𝒳_Y`
of `ℋ(q^*ℐ, a)`. Then `(Y, q^*𝔞) ∈ 𝒞_n^max`, `(H_Y, 𝒞_Y 𝒪_{H_Y}, a!) ∈ 𝒞_{n-1}`, the value `τ_Y`
of `F'` at `(H_Y, 𝒞_Y 𝒪_{H_Y}, a!)` is a sequence equal through some morphism to a reduced
pullback `(T, lT)` of `(τ, l)` along `q_H`, and for every pushforward `S` of `τ` along `H`, every
reduced pullback `A` of `(S, l)` along `q` has the length and the labels of `T` and is a
pushforward of `T` along `H_Y`. -/
@[mmp "lem_tzn1_al_maximal_order_value_value_pullback"]
public theorem IsMaximalContact.exists_value_isReducedPullback_isPushforward_of_etale
    {k : Type u} [Field k] [CharZero k] {n : ℤ}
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
    -- the value `τ = F'(H, 𝒞 𝒪_H, a!)`, with labels `l`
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
    (q : Y ⟶ Y₀) [Etale q] :
    let DY : Y.IdealSheafData := (D₀.comap q).radical
    let 𝔞Y : MarkedIdeal Y := ⟨𝔞.I.comap q, 𝔞.m⟩
    let qH : (H.comap q).subscheme ⟶ H.subscheme :=
      Scheme.IdealSheafData.subschemeMap (H.comap q) H q (H.le_map_comap q)
    let DHY : (H.comap q).subscheme.IdealSheafData := (DY.comap (H.comap q).subschemeι).radical
    let 𝔠Y : MarkedIdeal (H.comap q).subscheme :=
      ⟨(coefficientIdeal (q ≫ f₀) DY (homogenization (q ≫ f₀) DY 𝔞Y)).I.comap
        (H.comap q).subschemeι, 𝔞.m.factorial⟩
    -- `(Y, q^*ℐ, a) ∈ 𝒞_n^max`
    (IsSNCBase sB DB ∧ IsLogSmoothOver sB DB (q ≫ f₀) DY ∧
      (∀ (y : Y) (c : ToroidalChartOverBase sB DB (q ≫ f₀) DY y),
        (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞Y.m ∧ 𝔞Y.HasMaximalLogOrder (q ≫ f₀) DY) ∧
    -- `(H_Y, 𝒞_Y 𝒪_{H_Y}, a!) ∈ 𝒞_{n-1}`
    (IsSNCBase sB DB ∧ IsLogSmoothOver sB DB ((H.comap q).subschemeι ≫ q ≫ f₀) DHY ∧
      (∀ (y : (H.comap q).subscheme)
        (c : ToroidalChartOverBase sB DB ((H.comap q).subschemeι ≫ q ≫ f₀) DHY y),
        (c.relativeLogDimension : ℤ) ≤ n - 1) ∧
      1 ≤ 𝔠Y.m ∧
      (false = true → 𝔠Y.HasMaximalLogOrder ((H.comap q).subschemeι ≫ q ≫ f₀) DHY)) ∧
    -- a reduced pullback `(T, lT)` of `(τ, l)` along `q_H`, with last morphism `hT`
    ∃ (mT : ℕ) (ZT : Scheme.{u}) (fZT : ZT ⟶ B) (DZT : ZT.IdealSheafData)
      (actT : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mT).X
        (Over.mk (fZT ≫ sB)))
      (tT : Fin mT → Γ(ZT, ⊤))
      (T : CobordantSequence sB DB ((H.comap q).subschemeι ≫ q ≫ f₀) DHY mT ZT fZT DZT actT tT)
      (lT : Fin mT → Label) (hT : ZT ⟶ X),
      CobordantSequence.IsReducedPullback qH τ l T lT hT ∧
      -- the value `τ_Y = F'(H_Y, 𝒞_Y 𝒪_{H_Y}, a!)`, with labels `lY`, equal to `(T, lT)`
      -- through `ψ`
      (∃ (mY : ℕ) (XY : Scheme.{u}) (fXY : XY ⟶ B) (DXY : XY.IdealSheafData)
        (actXY : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mY).X
          (Over.mk (fXY ≫ sB)))
        (sXY : Fin mY → Γ(XY, ⊤))
        (τY : CobordantSequence sB DB ((H.comap q).subschemeι ≫ q ≫ f₀) DHY mY XY fXY DXY actXY
          sXY)
        (lY : Fin mY → Label) (hlY : τY.IsLabelling lY) (ψ : XY ⟶ ZT),
        F' sB DB ((H.comap q).subschemeι ≫ q ≫ f₀) DHY 𝔠Y =
            some ⟨mY, XY, fXY, DXY, actXY, sXY, ⟨(τY, lY), hlY⟩⟩ ∧
          CobordantSequence.rec
            (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
              ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
                (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                  (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
                  (Over.mk (fX₂ ≫ sB)))
                (t₂ : Fin n₂ → Γ(X₂, ⊤)),
                CobordantSequence sB DB ((H.comap q).subschemeι ≫ q ≫ f₀) DHY n₂ X₂ fX₂ DX₂ act₂
                  t₂ → (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
            (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
              CobordantSequence.rec
                (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ (H.comap q).subscheme) → Prop)
                (fun _ φ ↦ φ = 𝟙 (H.comap q).subscheme)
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
            T lT mY XY fXY DXY actXY sXY τY lY ψ) ∧
      -- every reduced pullback of a pushforward of `τ` along `q` is a pushforward of `T`
      ∀ {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
        {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fZ ≫ sB))}
        {sZ : Fin m → Γ(Z, ⊤)} {S : CobordantSequence sB DB f₀ D₀ m Z fZ DZ actZ sZ}
        {H' : Z.IdealSheafData} {e : H'.subscheme ≅ X},
        CobordantSequence.IsPushforward H τ S H' e →
        ∀ {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B} {DZ₁ : Z₁.IdealSheafData}
          {actZ₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
            (Over.mk (fZ₁ ≫ sB))}
          {sZ₁ : Fin m₁ → Γ(Z₁, ⊤)}
          {A : CobordantSequence sB DB (q ≫ f₀) DY m₁ Z₁ fZ₁ DZ₁ actZ₁ sZ₁}
          {lA : Fin m₁ → Label} {h : Z₁ ⟶ Z},
          CobordantSequence.IsReducedPullback q S l A lA h →
          ∃ (_ : m₁ = mT), HEq lA lT ∧
            ∃ (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mT).X
                (Over.mk (fZ₁ ≫ sB)))
              (t₂ : Fin mT → Γ(Z₁, ⊤))
              (S₂ : CobordantSequence sB DB (q ≫ f₀) DY mT Z₁ fZ₁ DZ₁ act₂ t₂)
              (HY : Z₁.IdealSheafData) (e'' : HY.subscheme ≅ ZT),
              HEq act₂ actZ₁ ∧ HEq t₂ sZ₁ ∧ HEq S₂ A ∧
                CobordantSequence.IsPushforward (H.comap q) T S₂ HY e'' := by
  intro DY 𝔞Y qH DHY 𝔠Y
  obtain ⟨hB, hY₀, hdim, hm, hmax⟩ := h𝔞
  obtain ⟨hB₁, hY₁, hdim₁, hm₁, hmax₁⟩ :=
    logOrderReductionClass_comap_of_etale n true ⟨hB, hY₀, hdim, hm, fun _ ↦ hmax⟩ q
  obtain ⟨hHY, -, -, -, -, htest, hC⟩ := hH.coefficientIdeal_comap_subschemeMap_of_etale hY₀ q
  have hclassY := hHY.logOrderReductionClass_coefficientIdeal_comap hB₁ hY₁ hdim₁
  have hclass := hH.logOrderReductionClass_coefficientIdeal_comap hB hY₀ hdim
  have h𝔠 : (⟨((coefficientIdeal f₀ D₀ (homogenization f₀ D₀ 𝔞)).I.comap H.subschemeι).comap qH,
      𝔞.m.factorial⟩ : MarkedIdeal (H.comap q).subscheme) = 𝔠Y := by
    rw [← hC]
  obtain ⟨mT, ZT, fZT, DZT, actT, tT, T, lT, hT, hred, mY, XY, fXY, DXY, actXY, sXY, τY, lY,
      hlY, ψ, hFY, hEq⟩ :=
    hF.2.2.1 sB DB (H.subschemeι ≫ f₀) (D₀.comap H.subschemeι).radical _ hclass sB DB
      ((H.comap q).subschemeι ≫ q ≫ f₀) DHY qH htest (by rw [h𝔠]; exact hclassY) τ l hl hτ
  rw [h𝔠] at hFY
  refine ⟨⟨hB₁, hY₁, hdim₁, hm₁, hmax₁ rfl⟩, hclassY, mT, ZT, fZT, DZT, actT, tT, T, lT, hT, hred,
    ⟨mY, XY, fXY, DXY, actXY, sXY, τY, lY, hlY, ψ, hFY, hEq⟩, ?_⟩
  intro Z fZ DZ actZ sZ S H' e hS m₁ Z₁ fZ₁ DZ₁ actZ₁ sZ₁ A lA h hA
  exact hS.exists_isPushforward_of_isReducedPullback_of_smooth hH.1 hl q hred hA

end MarkedIdeal

end MMP

end
