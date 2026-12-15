module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Sequence
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Homogenization
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContact
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.NearSupport
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.OffSupport
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.GluingNeighbourhood
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.LocalEquality
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequenceLabelled
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderUpperSemicontinuous

/-!
# Independence of the maximal contact

Let `F` be an order reduction functor in relative logarithmic dimension `≤ n - 1`
(`IsLogOrderReductionFunctor`), and let `(W, ℐ, a) ∈ 𝒞_n^max`: `W` is a log smooth `B`-scheme over
an SNC base all of whose toroidal charts have relative logarithmic dimension `≤ n`, and `(ℐ, a)` is
a marked ideal of maximal order with `a ≥ 1`. Let `𝒳` be the ideal of the homogenization `ℋ(ℐ, a)`
(`MarkedIdeal.homogenization`) and `𝒞 = 𝒞(𝒳, a)` its coefficient ideal
(`MarkedIdeal.coefficientIdeal`). If `H¹, H²` are maximal contacts for `(ℐ, a)`
(`MarkedIdeal.IsMaximalContact`) with inclusions `i¹, i²`, and the values
`τᵏ = F(Hᵏ, 𝒞 𝒪_{Hᵏ}, a!)` are sequences, then the pushforwards `i¹_*τ¹` and `i²_*τ²`
(`CobordantSequence.IsPushforward`) are equal as labelled sequences: `i²_*τ²` is equal to `i¹_*τ¹`
through some morphism.

## Main results

* `MarkedIdeal.exists_isReducedPullback_id_of_isMaximalContact`: for any pushforwards `(S₁, l₁)` of
  `τ¹` and `(S₂, l₂)` of `τ²`, `(S₂, l₂)` is equal to `(S₁, l₁)` through some morphism.

## Implementation notes

* The pushforward is a relation, `CobordantSequence.IsPushforward`, so the statement is about
  arbitrary pushforwards `S₁` of `τ¹` and `S₂` of `τ²`; the labels of a pushforward are those of
  the sequence pushed forward.
* Equality of labelled sequences on `W` is the relation "equal through `φ`" of
  `CobordantSequence.IsReducedPullback.exists_equalThrough`, written out by the recursor of
  `CobordantSequence`: the lengths and labels agree, and there are isomorphisms of the stages
  compatible with the blow-downs and the exceptional coordinates which identify the ideals of
  sections `weightedSectionIdeal` of the centres. The axioms of `IsLogOrderReductionFunctor`
  determine the values of `F` only up to the ideals of sections of their centres, so the two
  pushforwards are not reduced pullbacks of each other along `𝟙 W` in general.
* The maximal contact `Hᵏ` is the closed subscheme cut out by an ideal sheaf on `W`; it is a
  `B`-scheme by `Hᵏ.subschemeι ≫ f`, with boundary `(D_W ∩ Hᵏ)_red`, the conventions of
  `CobordantSequence.IsPushforward`. The marked ideal `𝒞 𝒪_{Hᵏ}` is the extension of the ideal of
  `𝒞(𝒳, a)` along `Hᵏ.subschemeι`, with weight `a!`. Since `ℋ(ℐ, a)` has weight `a`, the
  coefficient ideal of `ℋ(ℐ, a)` is `𝒞(𝒳, a)`.
* The membership `(W, ℐ, a) ∈ 𝒞_n^max` is the conjunction defining that class in
  `IsLogOrderReductionFunctor`.
* The base field is any field of characteristic zero.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace MarkedIdeal

/-- **Independence of the maximal contact.** Let `F` be an order reduction functor in relative
logarithmic dimension `≤ n - 1` over a field of characteristic zero, `(W, 𝔞) ∈ 𝒞_n^max`, and
`H₁, H₂` maximal contacts for `𝔞 = (ℐ, a)`. Suppose the values `τᵢ` of `F` at
`(Hᵢ, 𝒞(𝒳, a) 𝒪_{Hᵢ}, a!)` are sequences, with labels `lᵢ`, where `𝒳` is the ideal of the
homogenization `ℋ(ℐ, a)`. Then any pushforwards `S₁` of `τ₁` along `H₁` and `S₂` of `τ₂` along
`H₂` are equal as labelled sequences: `(S₂, l₂)` is equal to `(S₁, l₁)` through some morphism
`φ` of their last stages. -/
@[mmp "lem_tzn1_al_contact_independence"]
public theorem exists_isReducedPullback_id_of_isMaximalContact {k : Type u} [Field k] [CharZero k]
    (n : ℤ)
    {F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hF : IsLogOrderReductionFunctor k (n - 1) false F)
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    (h𝔞 : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ 𝔞.HasMaximalLogOrder f DW)
    {H₁ H₂ : W.IdealSheafData}
    (hH₁ : 𝔞.IsMaximalContact sB DB f DW H₁) (hH₂ : 𝔞.IsMaximalContact sB DB f DW H₂)
    -- the value `τ₁ = F(H₁, 𝒞 𝒪_{H₁}, a!)`
    {m₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {actX₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
      (Over.mk (fX₁ ≫ sB))}
    {sX₁ : Fin m₁ → Γ(X₁, ⊤)}
    {τ₁ : CobordantSequence sB DB (H₁.subschemeι ≫ f) (DW.comap H₁.subschemeι).radical m₁ X₁
      fX₁ DX₁ actX₁ sX₁}
    {l₁ : Fin m₁ → Label} {hl₁ : τ₁.IsLabelling l₁}
    (hτ₁ : F sB DB (H₁.subschemeι ≫ f) (DW.comap H₁.subschemeι).radical
      ⟨(coefficientIdeal f DW (homogenization f DW 𝔞)).I.comap H₁.subschemeι, 𝔞.m.factorial⟩ =
      some ⟨m₁, X₁, fX₁, DX₁, actX₁, sX₁, ⟨(τ₁, l₁), hl₁⟩⟩)
    -- the value `τ₂ = F(H₂, 𝒞 𝒪_{H₂}, a!)`
    {m₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {actX₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₂).X
      (Over.mk (fX₂ ≫ sB))}
    {sX₂ : Fin m₂ → Γ(X₂, ⊤)}
    {τ₂ : CobordantSequence sB DB (H₂.subschemeι ≫ f) (DW.comap H₂.subschemeι).radical m₂ X₂
      fX₂ DX₂ actX₂ sX₂}
    {l₂ : Fin m₂ → Label} {hl₂ : τ₂.IsLabelling l₂}
    (hτ₂ : F sB DB (H₂.subschemeι ≫ f) (DW.comap H₂.subschemeι).radical
      ⟨(coefficientIdeal f DW (homogenization f DW 𝔞)).I.comap H₂.subschemeι, 𝔞.m.factorial⟩ =
      some ⟨m₂, X₂, fX₂, DX₂, actX₂, sX₂, ⟨(τ₂, l₂), hl₂⟩⟩)
    -- the pushforwards `S₁ = i¹_*τ₁` and `S₂ = i²_*τ₂`
    {Y₁ : Scheme.{u}} {fY₁ : Y₁ ⟶ B} {DY₁ : Y₁.IdealSheafData}
    {actY₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
      (Over.mk (fY₁ ≫ sB))}
    {sY₁ : Fin m₁ → Γ(Y₁, ⊤)} {S₁ : CobordantSequence sB DB f DW m₁ Y₁ fY₁ DY₁ actY₁ sY₁}
    {H₁' : Y₁.IdealSheafData} {e₁ : H₁'.subscheme ≅ X₁}
    (hS₁ : CobordantSequence.IsPushforward H₁ τ₁ S₁ H₁' e₁)
    {Y₂ : Scheme.{u}} {fY₂ : Y₂ ⟶ B} {DY₂ : Y₂.IdealSheafData}
    {actY₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₂).X
      (Over.mk (fY₂ ≫ sB))}
    {sY₂ : Fin m₂ → Γ(Y₂, ⊤)} {S₂ : CobordantSequence sB DB f DW m₂ Y₂ fY₂ DY₂ actY₂ sY₂}
    {H₂' : Y₂.IdealSheafData} {e₂ : H₂'.subscheme ≅ X₂}
    (hS₂ : CobordantSequence.IsPushforward H₂ τ₂ S₂ H₂' e₂) :
    ∃ φ : Y₂ ⟶ Y₁,
      -- `(S₂, l₂)` is equal to `(S₁, l₁)` through `φ`
      CobordantSequence.rec
        (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
          ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
            (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
              (Over.mk (fX₂ ≫ sB)))
            (t₂ : Fin n₂ → Γ(X₂, ⊤)),
            CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
              (X₂ ⟶ X₁) → Prop)
        (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
          CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ W) → Prop)
            (fun _ φ ↦ φ = 𝟙 W)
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
        S₁ l₁ m₂ Y₂ fY₂ DY₂ actY₂ sY₂ S₂ l₂ φ := by
  classical
  have hlab₁ : S₁.IsLabelling l₁ := CobordantSequence.IsPushforward.isLabelling hS₁ hl₁
  have hlab₂ : S₂.IsLabelling l₂ := CobordantSequence.IsPushforward.isLabelling hS₂ hl₂
  have ha : 1 ≤ 𝔞.m := h𝔞.2.2.2.1
  have hclosed : IsClosed (𝔞.logSupport f DW) := by
    have h := setOf_le_logOrder_eq_support f DW 𝔞.I ha
    show IsClosed {w : W | (𝔞.m : ℕ∞) ≤ logOrder f DW 𝔞.I w}
    rw [h]
    exact (logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I).support.isClosed
  let U : W.Opens := ⟨(𝔞.logSupport f DW)ᶜ, hclosed.isOpen_compl⟩
  have hoff : ∃ (h : U.toScheme ⟶ Y₁) (h' : U.toScheme ⟶ Y₂),
      CobordantSequence.IsReducedPullback U.ι S₁ l₁
        (.nil (h𝔞.2.1.comp_of_smooth U.ι)) Fin.elim0 h ∧
        CobordantSequence.IsReducedPullback U.ι S₂ l₂
          (.nil (h𝔞.2.1.comp_of_smooth U.ι)) Fin.elim0 h' := by
    obtain ⟨-, h₁, hh₁⟩ := isReducedPullback_ι_compl_logSupport n hF h𝔞 hH₁ hτ₁ hS₁ U rfl
    obtain ⟨-, h₂, hh₂⟩ := isReducedPullback_ι_compl_logSupport n hF h𝔞 hH₂ hτ₂ hS₂ U rfl
    exact ⟨h₁, h₂, hh₁, hh₂⟩
  have hnb := fun y : 𝔞.logSupport f DW ↦
    exists_etale_comap_eq_of_isMaximalContact h𝔞.1 h𝔞.2.1 ha hH₁ hH₂ y.2
  choose Yn ψn χn hrest using hnb
  let G : Option (𝔞.logSupport f DW) → Scheme.{u} := fun o ↦ Option.elim o U.toScheme Yn
  let g : ∀ j, G j ⟶ W := fun o ↦
    Option.rec (motive := fun o ↦ G o ⟶ W) U.ι (fun y ↦ ψn y) o
  haveI : ∀ j, Smooth (g j) := fun o ↦ by
    cases o with
    | none => exact (inferInstance : Smooth U.ι)
    | some y =>
      haveI := (hrest y).1
      exact (inferInstance : Smooth (ψn y))
  refine CobordantSequence.IsLabelling.exists_equalThrough_of_cover hlab₁ hlab₂ g ?_ ?_
  · intro w
    by_cases hw : w ∈ 𝔞.logSupport f DW
    · obtain ⟨-, -, -, -, -, ⟨y', hy', -⟩, -⟩ := hrest ⟨w, hw⟩
      exact ⟨some ⟨w, hw⟩, y', hy'⟩
    · exact ⟨none, ⟨w, hw⟩, rfl⟩
  · rintro (_ | y)
    · obtain ⟨h₁, h₂, hh₁, hh₂⟩ := hoff
      exact ⟨0, _, _, _, _, _, .nil (h𝔞.2.1.comp_of_smooth U.ι), Fin.elim0, h₁,
        0, _, _, _, _, _, .nil (h𝔞.2.1.comp_of_smooth U.ι), Fin.elim0, h₂, 𝟙 _, hh₁, hh₂, rfl⟩
    · obtain ⟨hψ, hχ, hf, hD, hWb, -, hX, hH, htower⟩ := hrest y
      obtain ⟨m, Z, fZ, DZ, actZ, t, A₁, lA₁, h₁, m', Z', fZ', DZ', actZ', t', A₂, lA₂, h₂, φ,
        -, -, hp₁, hp₂, hφ⟩ :=
        exists_isReducedPullback_of_comap_eq_of_isMaximalContact n hF h𝔞 hH₁ hH₂ hτ₁ hτ₂ hS₁ hS₂
          hψ hχ hf hD hWb hX hH htower
      exact ⟨m, Z, fZ, DZ, actZ, t, A₁, lA₁, h₁, m', Z', fZ', DZ', actZ', t', A₂, lA₂, h₂, φ,
        hp₁, hp₂, hφ⟩

end MarkedIdeal

end MMP

end
