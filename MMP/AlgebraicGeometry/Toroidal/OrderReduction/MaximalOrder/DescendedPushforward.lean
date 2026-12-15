module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.CoproductContact
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.CoproductCover
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Sequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.Etale
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.TwoContacts
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequenceLabelled
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothDefined

/-!
# Descending the pushforward of the value on a maximal contact

Let `𝓕'` be an order reduction functor in relative logarithmic dimension `≤ n - 1`
(`IsLogOrderReductionFunctor`) over an algebraically closed field of characteristic zero, and let
`(W, ℐ, a) ∈ 𝒞_n^max`. Let `𝔡₀ = (U_α, H_α)` be a maximal contact datum of `(ℐ, a)`
(`MarkedIdeal.MaximalContactDatum`), with `p₀ : W̃₀ = ∐_α U_α → W`, boundary `D₀ = p₀⁻¹(D_W)_red`,
`H̃₀ = ∐_α H_α ⊆ W̃₀` and restricted coefficient ideal `𝒞̃₀ = 𝒞(𝒳₀, a) 𝒪_{H̃₀}`, `𝒳₀` the ideal of
the homogenization `ℋ(p₀^*ℐ, a)`. Suppose that the value `τ₀ = 𝓕'(H̃₀, 𝒞̃₀, a!)` is a sequence,
with labels `λ₀`, and let `S̃` be a pushforward of `τ₀` along `H̃₀`
(`CobordantSequence.IsPushforward`). Then `S̃` descends along `p₀`: there are a labelled cobordant
sequence `σ` on `W` and a reduced pullback `A` of `σ` along `p₀`
(`CobordantSequence.IsReducedPullback`) such that `(S̃, λ₀)` is equal to `A`; that is,
`p₀^*σ = i_*τ₀`.

The two reduced pullbacks of `S̃` to `W̃₀ ×_W W̃₀` agree, since the value of `𝓕'` on a maximal
contact is independent of the choice of maximal contact
(`MarkedIdeal.exists_equalThrough_of_etale_of_isMaximalContact`); hence `S̃` descends along the
surjective étale morphism `p₀`.

## Main results

* `MarkedIdeal.MaximalContactDatum.exists_isReducedPullback_equalThrough_of_isPushforward`: the
  pushforward `S̃` of `τ₀` is equal to a reduced pullback along `p₀` of a labelled cobordant
  sequence on `W`.

## Implementation notes

* The objects `p₀`, `D₀` and the ideal `H₀` of `H̃₀ ⊆ W̃₀` (the kernel of
  `∐_α H_α ⟶ ∐_α U_α`) are variables with defining equations, those of `maximalOrderConstruction`
  and of `MarkedIdeal.MaximalContactDatum.coproduct_contact`.
  The marked ideal on `H̃₀` is `(𝒞(𝒳₀, a).comap i, a!)`, with structure morphism `i ≫ p₀ ≫ f` and
  boundary `(D₀ ∩ H̃₀)_red`.
* "`τ₀` is a sequence" is the equation `F' … = some ⟨…, ⟨(τ₀, l₀), _⟩⟩`.
* "`(S̃, λ₀)` is equal to `A` through `φ`" is the relation of
  `CobordantSequence.IsReducedPullback.exists_equalThrough`, written out by the recursor of
  `CobordantSequence`, with `A` in the first and `S̃` in the second position and `φ` from the last
  stage of `S̃` to that of `A`.
* Abramovich, Temkin and Włodarczyk work over `ℂ`; here the base field is any algebraically
  closed field of characteristic zero.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §2.9, Case A
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.3
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- Reduced pullbacks along a smooth `g : Y ⟶ W` are defined, with the structure morphism and
boundary of `Y` given by equations `g ≫ f = fY` and `g⁻¹(D_W)_red = D_Y`. -/
private theorem exists_isReducedPullback_of_smooth_of_eq {k : Type u} [Field k] [CharZero k]
    {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (l : Fin n → Label) (g : Y ⟶ W) [Smooth g] {fY : Y ⟶ B} {DY : Y.IdealSheafData}
    (hf : g ≫ f = fY) (hD : (DW.comap g).radical = DY) :
    ∃ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B) (DZ : Z.IdealSheafData)
      (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fZ ≫ sB)))
      (t : Fin m → Γ(Z, ⊤))
      (S' : CobordantSequence sB DB fY DY m Z fZ DZ actZ t)
      (l' : Fin m → Label) (h : Z ⟶ X),
      CobordantSequence.IsReducedPullback g S l S' l' h := by
  subst hf hD
  exact S.exists_isReducedPullback_of_smooth l g

/-- The reduced pullbacks of a radical ideal sheaf along two morphisms with the same composite
to the base of the radical agree: `q₁⁻¹(p⁻¹(D)_red)_red = q₂⁻¹(p⁻¹(D)_red)_red` when
`q₁ ≫ p = q₂ ≫ p`. -/
private theorem radical_comap_radical_comap_eq {X Y Z : Scheme.{u}} (D : Z.IdealSheafData)
    (p : Y ⟶ Z) (q₁ q₂ : X ⟶ Y) (hq : q₁ ≫ p = q₂ ≫ p) :
    ((D.comap p).radical.comap q₂).radical = ((D.comap p).radical.comap q₁).radical := by
  have hsupp : ((D.comap p).radical.comap q₂).support = ((D.comap p).radical.comap q₁).support := by
    simp only [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_radical]
    ext x
    change p (q₂ x) ∈ D.support ↔ p (q₁ x) ∈ D.support
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hq]
  rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := (D.comap p).radical.comap q₂),
    ← Scheme.IdealSheafData.vanishingIdeal_support (I := (D.comap p).radical.comap q₁), hsupp]

namespace MarkedIdeal

namespace MaximalContactDatum

/-- **Descending the pushforward of the value on a maximal contact.** Let `F'` be an order
reduction functor in relative logarithmic dimension `≤ n - 1` over an algebraically closed field of
characteristic zero, `(W, 𝔞) ∈ 𝒞_n^max`, and `𝔡₀` a maximal contact datum of `𝔞 = (ℐ, a)`, with
`p₀ : ∐ U_α ⟶ W`, boundary `D₀ = p₀⁻¹(D_W)_red` and `H̃₀ = ∐ H_α` cut out by `H₀`. If the value
`τ₀` of `F'` at `(H̃₀, 𝒞(𝒳₀, a) 𝒪_{H̃₀}, a!)` is a sequence with labels `l₀`, where `𝒳₀` is the
ideal of `ℋ(p₀^*ℐ, a)`, and `S̃` is a pushforward of `τ₀` along `H₀`, then there are a labelled
sequence `(σ, l)` on `W` and a reduced pullback `(A, lA)` of it along `p₀` such that `(S̃, l₀)` is
equal to `(A, lA)` through some morphism of last stages. -/
@[mmp "lem_tzn1_al_maximal_order_value_descended"]
public theorem exists_isReducedPullback_equalThrough_of_isPushforward {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {n : ℤ}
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
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    -- `(W, 𝔞) ∈ 𝒞_n^max`
    (h𝔞 : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ 𝔞.HasMaximalLogOrder f DW)
    (𝔡₀ : MaximalContactDatum sB DB f DW 𝔞)
    -- `p₀ : W̃₀ = ∐ U_α ⟶ W`, the boundary `D₀` of `W̃₀`, and the ideal `H₀` of `H̃₀ = ∐ H_α`
    {p₀ : (∐ fun α ↦ (𝔡₀.U α).toScheme) ⟶ W} (hp₀ : p₀ = Limits.Sigma.desc fun α ↦ (𝔡₀.U α).ι)
    {D₀ : (∐ fun α ↦ (𝔡₀.U α).toScheme).IdealSheafData} (hD₀ : (DW.comap p₀).radical = D₀)
    {H₀ : (∐ fun α ↦ (𝔡₀.U α).toScheme).IdealSheafData}
    (hH₀ : (Limits.Sigma.map fun α ↦ (𝔡₀.H α).subschemeι).ker = H₀)
    -- the value `τ₀ = F'(H̃₀, 𝒞̃₀, a!)`, with labels `l₀`
    {m₀ : ℕ} {X₀ : Scheme.{u}} {fX₀ : X₀ ⟶ B} {DX₀ : X₀.IdealSheafData}
    {act₀ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₀).X
      (Over.mk (fX₀ ≫ sB))}
    {s₀ : Fin m₀ → Γ(X₀, ⊤)}
    {τ₀ : CobordantSequence sB DB (H₀.subschemeι ≫ p₀ ≫ f) (D₀.comap H₀.subschemeι).radical m₀ X₀
      fX₀ DX₀ act₀ s₀}
    {l₀ : Fin m₀ → Label} {hl₀ : τ₀.IsLabelling l₀}
    (h₀ : F' sB DB (H₀.subschemeι ≫ p₀ ≫ f) (D₀.comap H₀.subschemeι).radical
      ⟨(coefficientIdeal (p₀ ≫ f) D₀
        (homogenization (p₀ ≫ f) D₀ ⟨𝔞.I.comap p₀, 𝔞.m⟩)).I.comap H₀.subschemeι,
        𝔞.m.factorial⟩ =
      some ⟨m₀, X₀, fX₀, DX₀, act₀, s₀, ⟨(τ₀, l₀), hl₀⟩⟩)
    -- the pushforward `S̃ = i_*τ₀` along `H₀`, with last stage `Z₂`
    {Z₂ : Scheme.{u}} {fZ₂ : Z₂ ⟶ B} {DZ₂ : Z₂.IdealSheafData}
    {actZ₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₀).X
      (Over.mk (fZ₂ ≫ sB))}
    {t₂ : Fin m₀ → Γ(Z₂, ⊤)} {S : CobordantSequence sB DB (p₀ ≫ f) D₀ m₀ Z₂ fZ₂ DZ₂ actZ₂ t₂}
    {H' : Z₂.IdealSheafData} {e : H'.subscheme ≅ X₀}
    (hS : CobordantSequence.IsPushforward H₀ τ₀ S H' e) :
    -- the labelled sequence `(σ, l)` on `W`
    ∃ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)) (σ : CobordantSequence sB DB f DW m X fX DX act s)
      (l : Fin m → Label), σ.IsLabelling l ∧
      -- the reduced pullback `(A, lA)` of `(σ, l)` along `p₀`, and `(S̃, l₀)` equal to it
      ∃ (m₁ : ℕ) (Z₁ : Scheme.{u}) (fZ₁ : Z₁ ⟶ B) (DZ₁ : Z₁.IdealSheafData)
        (actZ₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
          (Over.mk (fZ₁ ≫ sB)))
        (t₁ : Fin m₁ → Γ(Z₁, ⊤)) (A : CobordantSequence sB DB (p₀ ≫ f) D₀ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁)
        (lA : Fin m₁ → Label) (h : Z₁ ⟶ X) (φ : Z₂ ⟶ Z₁),
        σ.IsReducedPullback p₀ l A lA h ∧
        CobordantSequence.rec
          (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
            ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
              (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
                (Over.mk (fX₂ ≫ sB)))
              (t₂ : Fin n₂ → Γ(X₂, ⊤)),
              CobordantSequence sB DB (p₀ ≫ f) D₀ n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
                (X₂ ⟶ X₁) → Prop)
          (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
            CobordantSequence.rec
              (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ ∐ fun α ↦ (𝔡₀.U α).toScheme) → Prop)
              (fun _ φ ↦ φ = 𝟙 _)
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
          A lA m₀ Z₂ fZ₂ DZ₂ actZ₂ t₂ S l₀ φ := by
  subst hD₀ hH₀
  obtain ⟨-, -, -, hEt, hSurj, -, -⟩ := coproduct_cover h𝔞.2.1 𝔡₀
  obtain ⟨hH, hC⟩ := coproduct_contact h𝔞.2.1 𝔡₀
  rw [← hp₀] at hEt hSurj hH hC
  obtain ⟨⟨hb, hls, hdim, hm, hmax⟩, -⟩ :=
    hC n ⟨h𝔞.1, h𝔞.2.1, h𝔞.2.2.1, h𝔞.2.2.2.1, fun _ ↦ h𝔞.2.2.2.2⟩
  have h𝔞₀ := And.intro hb (And.intro hls (And.intro hdim (And.intro hm (hmax rfl))))
  haveI := hEt
  haveI := hSurj
  have hq := IsPullback.of_hasPullback p₀ p₀
  have hlS := hS.isLabelling hl₀
  obtain ⟨n₁, Z₁, fZ₁, DZ₁, actZ₁, tZ₁, A₁, lA₁, h₁, hA₁⟩ :=
    S.exists_isReducedPullback_of_smooth l₀ (Limits.pullback.fst p₀ p₀)
  obtain ⟨n₂, Z₂', fZ₂', DZ₂', actZ₂', tZ₂', A₂, lA₂, h₂, hA₂⟩ :=
    exists_isReducedPullback_of_smooth_of_eq S l₀ (Limits.pullback.snd p₀ p₀)
      (fY := Limits.pullback.fst p₀ p₀ ≫ p₀ ≫ f)
      (by rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc])
      (radical_comap_radical_comap_eq DW p₀ _ _ Limits.pullback.condition)
  obtain ⟨ψ, hψ⟩ := exists_equalThrough_of_etale_of_isMaximalContact n hF h𝔞₀ hH h𝔞₀ hH h₀ h₀
    hS hS (Limits.pullback.fst p₀ p₀) (Limits.pullback.snd p₀ p₀) rfl
    (by rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc]) rfl
    (radical_comap_radical_comap_eq DW p₀ _ _ Limits.pullback.condition) rfl
    (by
      change (𝔞.I.comap p₀).comap _ = (𝔞.I.comap p₀).comap _
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Limits.pullback.condition])
    hA₁ hA₂
  exact CobordantSequence.IsLabelling.exists_isReducedPullback_of_etale h𝔞.2.1 p₀ rfl rfl hq rfl
    rfl hlS ⟨n₁, Z₁, fZ₁, DZ₁, actZ₁, tZ₁, A₁, lA₁, h₁, n₂, Z₂', fZ₂', DZ₂', actZ₂', tZ₂', A₂,
      lA₂, h₂, ψ, hA₁, hA₂, hψ⟩

end MaximalContactDatum

end MarkedIdeal

end MMP

end
