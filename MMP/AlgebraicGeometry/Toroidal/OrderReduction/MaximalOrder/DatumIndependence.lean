module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.DescendedPushforward
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.CoproductContact
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.CoproductCover
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.EqualityEquivalence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.TwoContacts
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequenceLabelled
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Compose
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackDescent
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothDefined

/-!
# Independence of the maximal contact datum for the value of a marked ideal

Let `𝓕'` be an order reduction functor in relative logarithmic dimension `≤ n - 1`
(`IsLogOrderReductionFunctor`) over an algebraically closed field of characteristic zero, and
let `𝔞 = (ℐ, a)`, with `a ≥ 1`, be a marked ideal of maximal logarithmic order on a logarithmically
smooth `W` of relative logarithmic dimension `≤ n`. A maximal contact datum `𝔡` of `𝔞`
(`MarkedIdeal.MaximalContactDatum`) is an open cover `(U_α)` of `W` with a maximal contact
`H_α ⊆ U_α` on each member; write `p_𝔡 : ∐ U_α ⟶ W`, `H̃_𝔡 = ∐ H_α`, and `τ_𝔡` for the value of
`𝓕'` at the restriction to `H̃_𝔡` of the coefficient ideal of the homogenized pullback of `𝔞` along
`p_𝔡`, marked with `a!`.

Fix a maximal contact datum `𝔡₀`, write `p₀`, `H̃₀` and `τ₀` for `p_𝔡₀`, `H̃_𝔡₀` and `τ_𝔡₀`, and
suppose that `τ₀` is a sequence with labels `λ₀`. Fix a pushforward `S̃` of `τ₀` along `H̃₀`
(`CobordantSequence.IsPushforward`), and a labelled cobordant sequence `(σ, λ)` on `W` with a
reduced pullback `A` along `p₀` (`CobordantSequence.IsReducedPullback`) such that `(S̃, λ₀)` is
equal to `A`.

Then the same `σ` works for every other maximal contact datum `𝔡`: if `τ_𝔡` is a sequence with
labels `λ_τ`, `S₂` is a pushforward of `τ_𝔡` along `H̃_𝔡` and `S₁` is a reduced pullback of `σ`
along `p_𝔡`, then `(S₂, λ_τ)` is equal to `S₁`.

The proof pulls everything back to `W̃₀ ×_W W̃_𝔡`, where `W̃₀` and `W̃_𝔡` are the sources of `p₀`
and `p_𝔡`, compares the pullbacks of `S̃` and `S₂` there by
`MarkedIdeal.exists_equalThrough_of_etale_of_isMaximalContact`, and descends the equality
along the surjective étale projection to `W̃_𝔡` by
`CobordantSequence.IsReducedPullback.exists_equalThrough_of_smooth_of_surjective`.

## Main results

* `MarkedIdeal.MaximalContactDatum.exists_equalThrough_of_isReducedPullback_of_isPushforward`:
  the pushforward of the value at any datum `𝔡` is equal to a reduced pullback of `σ` along `p_𝔡`.

## Implementation notes

* The objects `p`, `D` and the ideal `H` of `H̃ ⊆ W̃` attached to a datum are variables with
  defining equations, for both `𝔡₀` and `𝔡`: `p` is the map `∐ U_α ⟶ W`, `D = p⁻¹(D_W)_red` for
  the boundary `D_W` of `W`, and `H` is the kernel of `∐ H_α ⟶ ∐ U_α`.
* "`τ` is a sequence with labels `λ`" is the equation `𝓕' … = some ⟨…, ⟨(τ, λ), _⟩⟩`.
* "`(S₂, λ)` is equal to `S₁` through a morphism `ψ`" is the relation of
  `CobordantSequence.IsReducedPullback.exists_equalThrough`, written out by the recursor of
  `CobordantSequence`, with `S₁` in the first and `S₂` in the second position and `ψ` from the
  last stage of `S₂` to that of `S₁`. The hypothesis that `(S̃, λ₀)` is equal to `A` is the same
  relation.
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
private theorem exists_isReducedPullback_of_smooth_of_eq' {k : Type u} [Field k] [CharZero k]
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

/-- The reduced pullbacks of the radicals `p₁⁻¹(D)_red`, `p₂⁻¹(D)_red` along `q₁`, `q₂` agree when
`q₁ ≫ p₁ = q₂ ≫ p₂`. -/
private theorem radical_comap_radical_comap_eq_of_comp_eq {X Y₁ Y₂ Z : Scheme.{u}}
    (D : Z.IdealSheafData) (p₁ : Y₁ ⟶ Z) (p₂ : Y₂ ⟶ Z) (q₁ : X ⟶ Y₁) (q₂ : X ⟶ Y₂)
    (hq : q₁ ≫ p₁ = q₂ ≫ p₂) :
    ((D.comap p₂).radical.comap q₂).radical = ((D.comap p₁).radical.comap q₁).radical := by
  have hsupp : ((D.comap p₂).radical.comap q₂).support =
      ((D.comap p₁).radical.comap q₁).support := by
    simp only [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_radical]
    ext x
    change p₂ (q₂ x) ∈ D.support ↔ p₁ (q₁ x) ∈ D.support
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hq]
  rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := (D.comap p₂).radical.comap q₂),
    ← Scheme.IdealSheafData.vanishingIdeal_support (I := (D.comap p₁).radical.comap q₁), hsupp]

namespace MarkedIdeal

namespace MaximalContactDatum

set_option maxHeartbeats 400000 in
/-- **Independence of the maximal contact datum.** Let `F'` be an order reduction functor in
relative logarithmic dimension `≤ n - 1` over an algebraically closed field of characteristic zero
and `𝔞 = (ℐ, a)` a marked ideal of maximal logarithmic order on `W` of relative logarithmic
dimension `≤ n`. Let `𝔡₀` be a maximal contact datum of `𝔞` whose value `τ₀` is a sequence with
labels `l₀`, `S̃` a pushforward of `τ₀` along `H₀`, and `(σ, l)` a labelled sequence on `W` with a
reduced pullback `(A, lA)` along `p₀` such that `(S̃, l₀)` is equal to `(A, lA)`. Let `𝔡` be any
maximal contact datum of `𝔞`, with `p : ∐ U_α ⟶ W`, boundary `D = p⁻¹(D_W)_red` and
`H̃ = ∐ H_α` cut out by `H`. If the value `τ` of `F'` at the restriction to `H̃` of the coefficient
ideal of the homogenized pullback of `𝔞`, marked with `a!`, is a sequence with labels `lτ`, `S₂`
is a pushforward of `τ` along `H` and `(S₁, l₁)` is a reduced pullback of `(σ, l)` along `p`, then
`(S₂, lτ)` is equal to `(S₁, l₁)` through some morphism of last stages. -/
@[mmp "lem_tzn1_al_maximal_order_value_other_datum"]
public theorem exists_equalThrough_of_isReducedPullback_of_isPushforward {k : Type u} [Field k]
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
    -- the first datum `𝔡₀`, with `p₀ : W̃₀ ⟶ W`, the boundary `D₀` and the ideal `H₀` of `H̃₀`
    (𝔡₀ : MaximalContactDatum sB DB f DW 𝔞)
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
    (hS : CobordantSequence.IsPushforward H₀ τ₀ S H' e)
    -- the labelled sequence `(σ, l)` on `W`
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))}
    {s : Fin m → Γ(X, ⊤)} {σ : CobordantSequence sB DB f DW m X fX DX act s}
    {l : Fin m → Label} (hl : σ.IsLabelling l)
    -- the reduced pullback `(A, lA)` of `(σ, l)` along `p₀`, and `(S̃, l₀)` equal to it via `φ`
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
      (Over.mk (fZ₁ ≫ sB))}
    {t₁ : Fin m₁ → Γ(Z₁, ⊤)} {A : CobordantSequence sB DB (p₀ ≫ f) D₀ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁}
    {lA : Fin m₁ → Label} {h : Z₁ ⟶ X} (hA : σ.IsReducedPullback p₀ l A lA h)
    {φ : Z₂ ⟶ Z₁}
    (hφ : CobordantSequence.rec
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
      A lA m₀ Z₂ fZ₂ DZ₂ actZ₂ t₂ S l₀ φ)
    -- the other datum `𝔡`, with `p : W̃ ⟶ W`, the boundary `D` and the ideal `H` of `H̃`
    (𝔡 : MaximalContactDatum sB DB f DW 𝔞)
    {p : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W} (hp : p = Limits.Sigma.desc fun α ↦ (𝔡.U α).ι)
    {D : (∐ fun α ↦ (𝔡.U α).toScheme).IdealSheafData} (hD : (DW.comap p).radical = D)
    {H : (∐ fun α ↦ (𝔡.U α).toScheme).IdealSheafData}
    (hH : (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker = H)
    -- the value `τ = F'(H̃, 𝒞̃, a!)`, with labels `lτ`
    {mτ : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
    {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mτ).X
      (Over.mk (fXτ ≫ sB))}
    {sτ : Fin mτ → Γ(Xτ, ⊤)}
    {τ : CobordantSequence sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical mτ Xτ
      fXτ DXτ actτ sτ}
    {lτ : Fin mτ → Label} {hlτ : τ.IsLabelling lτ}
    (hτ : F' sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical
      ⟨(coefficientIdeal (p ≫ f) D
        (homogenization (p ≫ f) D ⟨𝔞.I.comap p, 𝔞.m⟩)).I.comap H.subschemeι,
        𝔞.m.factorial⟩ =
      some ⟨mτ, Xτ, fXτ, DXτ, actτ, sτ, ⟨(τ, lτ), hlτ⟩⟩)
    -- the pushforward `S₂ = i_*τ` along `H`, with last stage `Y₂`
    {Y₂ : Scheme.{u}} {fY₂ : Y₂ ⟶ B} {DY₂ : Y₂.IdealSheafData}
    {actY₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mτ).X
      (Over.mk (fY₂ ≫ sB))}
    {tY₂ : Fin mτ → Γ(Y₂, ⊤)} {S₂ : CobordantSequence sB DB (p ≫ f) D mτ Y₂ fY₂ DY₂ actY₂ tY₂}
    {H₂' : Y₂.IdealSheafData} {e₂ : H₂'.subscheme ≅ Xτ}
    (hS₂ : CobordantSequence.IsPushforward H τ S₂ H₂' e₂)
    -- the reduced pullback `(S₁, l₁)` of `(σ, l)` along `p`, with last stage `Y₁`
    {n₁ : ℕ} {Y₁ : Scheme.{u}} {fY₁ : Y₁ ⟶ B} {DY₁ : Y₁.IdealSheafData}
    {actY₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₁).X
      (Over.mk (fY₁ ≫ sB))}
    {tY₁ : Fin n₁ → Γ(Y₁, ⊤)} {S₁ : CobordantSequence sB DB (p ≫ f) D n₁ Y₁ fY₁ DY₁ actY₁ tY₁}
    {l₁ : Fin n₁ → Label} {h₁ : Y₁ ⟶ X} (hS₁ : σ.IsReducedPullback p l S₁ l₁ h₁) :
    ∃ ψ : Y₂ ⟶ Y₁,
      -- `(S₂, lτ)` is equal to `(S₁, l₁)` through `ψ`
      CobordantSequence.rec
        (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
          ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
            (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
              (Over.mk (fX₂ ≫ sB)))
            (t₂ : Fin n₂ → Γ(X₂, ⊤)),
            CobordantSequence sB DB (p ≫ f) D n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
              (X₂ ⟶ X₁) → Prop)
        (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
          CobordantSequence.rec
            (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ ∐ fun α ↦ (𝔡.U α).toScheme) → Prop)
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
        S₁ l₁ mτ Y₂ fY₂ DY₂ actY₂ tY₂ S₂ lτ ψ := by
  subst hD₀ hH₀ hD hH
  -- the two coproduct covers, their maximal contacts and their classes
  obtain ⟨-, -, -, hEt₀, hSurj₀, -, -⟩ := coproduct_cover h𝔞.2.1 𝔡₀
  obtain ⟨hHc₀, hC₀⟩ := coproduct_contact h𝔞.2.1 𝔡₀
  rw [← hp₀] at hEt₀ hSurj₀ hHc₀ hC₀
  obtain ⟨-, -, -, hEt, -, -, -⟩ := coproduct_cover h𝔞.2.1 𝔡
  obtain ⟨hHc, hC⟩ := coproduct_contact h𝔞.2.1 𝔡
  rw [← hp] at hEt hHc hC
  obtain ⟨⟨hb₀, hls₀, hdim₀, hm₀, hmax₀⟩, -⟩ :=
    hC₀ n ⟨h𝔞.1, h𝔞.2.1, h𝔞.2.2.1, h𝔞.2.2.2.1, fun _ ↦ h𝔞.2.2.2.2⟩
  have h𝔞₀ := And.intro hb₀ (And.intro hls₀ (And.intro hdim₀ (And.intro hm₀ (hmax₀ rfl))))
  obtain ⟨⟨hb, hls, hdim, hm, hmax⟩, -⟩ :=
    hC n ⟨h𝔞.1, h𝔞.2.1, h𝔞.2.2.1, h𝔞.2.2.2.1, fun _ ↦ h𝔞.2.2.2.2⟩
  have h𝔞d := And.intro hb (And.intro hls (And.intro hdim (And.intro hm (hmax rfl))))
  haveI := hEt₀
  haveI := hSurj₀
  haveI := hEt
  -- the common étale cover `Y' = W̃₀ ×_W W̃` with `q₀ = fst`, `q = snd`
  have hcond : Limits.pullback.fst p₀ p ≫ p₀ = Limits.pullback.snd p₀ p ≫ p :=
    Limits.pullback.condition
  have hfq : Limits.pullback.snd p₀ p ≫ p ≫ f = Limits.pullback.fst p₀ p ≫ p₀ ≫ f := by
    rw [← Category.assoc, ← hcond, Category.assoc]
  have hDq : ((DW.comap p).radical.comap (Limits.pullback.snd p₀ p)).radical =
      ((DW.comap p₀).radical.comap (Limits.pullback.fst p₀ p)).radical :=
    radical_comap_radical_comap_eq_of_comp_eq DW p₀ p _ _ hcond
  -- (a) the pullbacks of `σ` through `A` and through `S₁` agree on `Y'`
  obtain ⟨_, _, _, _, _, _, _, _, _, HA'⟩ :=
    A.exists_isReducedPullback_of_smooth lA (Limits.pullback.fst p₀ p)
  obtain ⟨_, _, _, _, _, _, _, _, _, HB₁⟩ :=
    exists_isReducedPullback_of_smooth_of_eq' S₁ l₁ (Limits.pullback.snd p₀ p) hfq hDq
  have hσA' := hA.comp HA'
  have hσB₁ := hS₁.comp HB₁
  rw [← hcond] at hσB₁
  have hrel := CobordantSequence.equalThrough_refl_symm_trans (sB := sB) (DB := DB)
    (f := Limits.pullback.fst p₀ p ≫ p₀ ≫ f)
    (DW := ((DW.comap p₀).radical.comap (Limits.pullback.fst p₀ p)).radical)
  obtain ⟨ψ₁, hψ₁, -⟩ := CobordantSequence.IsReducedPullback.exists_equalThrough
    ((CobordantSequence.equalThrough_refl_symm_trans).1 σ l) hσA' hσB₁
  -- (b) the pullback of `S̃` is equal to that of `A`
  obtain ⟨_, _, _, _, _, _, _, _, _, HC⟩ :=
    S.exists_isReducedPullback_of_smooth l₀ (Limits.pullback.fst p₀ p)
  obtain ⟨ψ₂, hψ₂, -⟩ := CobordantSequence.IsReducedPullback.exists_equalThrough hφ HA' HC
  -- (c) the pullbacks of `S̃` and `S₂` agree by the independence of the maximal contact
  obtain ⟨_, _, _, _, _, _, _, _, _, HB₂⟩ :=
    exists_isReducedPullback_of_smooth_of_eq' S₂ lτ (Limits.pullback.snd p₀ p) hfq hDq
  obtain ⟨ψ₃, hψ₃⟩ := exists_equalThrough_of_etale_of_isMaximalContact n hF h𝔞₀ hHc₀ h𝔞d hHc
    h₀ hτ hS hS₂ (Limits.pullback.fst p₀ p) (Limits.pullback.snd p₀ p) rfl hfq rfl hDq rfl
    (by
      change (𝔞.I.comap p₀).comap _ = (𝔞.I.comap p).comap _
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcond])
    HC HB₂
  -- (d) hence the pullbacks of `S₂` and `S₁` agree on `Y'`
  have h₁ := hrel.2.2 _ _ _ _ _ _ ψ₂ ψ₃ hψ₂ hψ₃
  obtain ⟨_, h₂⟩ := hrel.2.1 _ _ _ _ ψ₁ hψ₁
  have h₃ := hrel.2.2 _ _ _ _ _ _ _ _ h₂ h₁
  -- (e) descend along the surjective étale `q`
  obtain ⟨ψ, hψ, -⟩ :=
    CobordantSequence.IsReducedPullback.exists_equalThrough_of_smooth_of_surjective
      (Limits.pullback.snd p₀ p) hfq hDq (hS₁.isLabelling hl) (hS₂.isLabelling hlτ) HB₁ HB₂ h₃
  exact ⟨ψ, hψ⟩

end MaximalContactDatum

end MarkedIdeal

end MMP

end
