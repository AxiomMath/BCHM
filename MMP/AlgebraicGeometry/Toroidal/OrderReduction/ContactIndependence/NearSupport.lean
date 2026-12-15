module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.GluingNeighbourhood
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Sequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.RestrictedContact
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.PushforwardPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.PushforwardUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.GluingStep
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothDefined
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.OrderReduction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequenceLabelled
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Compose
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DependsOnlyOnSections
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.PushforwardEqual
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.EqualityEquivalence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Labelling

/-!
# Near the support the two pushforwards have equal reduced pullbacks

Let `𝓕'` be an order reduction functor in relative logarithmic dimension `≤ n - 1`
(`IsLogOrderReductionFunctor`) and `(Y, ℐ, a) ∈ 𝒞_n^max`. Let `𝒳` be the ideal of the
homogenization `ℋ(ℐ, a)` (`MarkedIdeal.homogenization`), `𝒞 = 𝒞(𝒳, a)` its coefficient ideal
(`MarkedIdeal.coefficientIdeal`), `H¹, H²` maximal contacts for `(ℐ, a)`
(`MarkedIdeal.IsMaximalContact`), `τᵏ = 𝓕'(Hᵏ, 𝒞 𝒪_{Hᵏ}, a!)` sequences and `σᵏ` pushforwards
`iᵏ_*τᵏ` (`CobordantSequence.IsPushforward`). Let `ψ, χ : W̄ ⟶ Y` be a gluing neighbourhood of a
point of the support, as produced by `MarkedIdeal.exists_etale_comap_eq_of_isMaximalContact`:
étale, with `f ψ = f χ`, `ψ⁻¹(D_Y) = χ⁻¹(D_Y)`, `ψ^*𝒳 = χ^*𝒳`, `ψ⁻¹(H¹) = χ⁻¹(H²)`, and identifying
the pullbacks of every admissible sequence along `ψ` and along `χ`. Then there are reduced
pullbacks (`CobordantSequence.IsReducedPullback`) `A¹` of `σ¹` and `A²` of `σ²` along `ψ`, labelled
cobordant sequences on `W̄`, such that `A²` is equal to `A¹` through some morphism.

The value `τ̄ = 𝓕'(H̄, 𝒞̄, a!)` on `H̄ = ψ⁻¹(H¹) = χ⁻¹(H²)` is, by the compatibility of `𝓕'` with
test morphisms (`IsLogOrderReductionFunctor`), equal to a reduced pullback `T¹` of `τ¹` along
`ψ|_{H̄}` and to a reduced pullback `T²` of `τ²` along `χ|_{H̄}`, so `T²` is equal to `T¹`; reduced
pullbacks of `σ¹` along `ψ` and of `σ²` along `χ` are pushforwards of `T¹` and `T²`, hence equal
through some morphism, and the reduced pullback of the order reduction `σ²` along `χ` is also one
along `ψ`.

## Main results

* `MarkedIdeal.exists_isReducedPullback_of_comap_eq_of_isMaximalContact`: reduced pullbacks of `σ¹`
  and `σ²` along `ψ` which are equal through some morphism.

## Implementation notes

* The gluing neighbourhood `(W̄, ψ, χ)` enters through the properties that
  `MarkedIdeal.exists_etale_comap_eq_of_isMaximalContact` asserts of it, taken as hypotheses; `W̄`
  is a `B`-scheme by `ψ ≫ f` with boundary `ψ⁻¹(D_Y)_red`. The point of the support and the point
  of `W̄` over it play no role in the argument and are omitted.
* The conclusion is stated as two labelled sequences `(A¹, l¹)`, `(A², l²)` on `W̄`, reduced
  pullbacks along `ψ` with last morphisms `h₁, h₂`, and a morphism `φ` of their last stages through
  which `(A², l²)` is equal to `(A¹, l¹)`, the form of the hypothesis of
  `CobordantSequence.IsLabelling.exists_equalThrough_of_cover`. The relation "equal through" is
  written out by the recursor of `CobordantSequence`, verbatim as in
  `CobordantSequence.IsReducedPullback.exists_equalThrough`. By the compatibility of `𝓕'` with test
  morphisms the value on `H̄` is only equal (up to the ideals of sections of the centres) to the
  reduced pullbacks of `τ¹` and `τ²`, so no common literal reduced pullback exists in general.
* Włodarczyk works over `ℂ`; here the base field is any field of characteristic zero.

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

/-- Every centre `(K, d)` of a pushforward `S = i_*τ` is of the form `K = J_d(K, d)`. -/
private theorem centre_eq_weightedSectionIdeal_of_isPushforward {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {H : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData}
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
    CobordantSequence.rec (motive := fun _ _ _ _ _ _ _ ↦ Prop) (fun _ ↦ True)
      (fun {_ _ _ _ _ _} _ K d _ _ _ {_} _ _ _ _ _ _ _ _ ih ↦
        ih ∧ K = weightedSectionIdeal K d d) S := by
  induction h with
  | nil hH hW => trivial
  | @snoc n X fX DX actX sX τ Y fY DY actY sY S H' e h KH d hKH comapKH comapJH X' σH sH actX'
      hcbH smulσH smulsH hX' hactX' K' hK' hK comapK comapJ Y' σW sW actY' hcbW smulσW smulsW
      hY' hactY' restrict e' g hg he' hs ih =>
    exact ⟨ih, ((weightedSectionIdeal_weightedSectionIdeal_and_isCobordantBlowup_iff sB DB fY DY
      K' hK'.isToroidalCentre.pos).1 d).symm⟩

/-- Along a smooth `g : W ⟶ Y`, some reduced pullback of a pushforward `S = i_*τ` is a pushforward
of a given reduced pullback `τ'` of `τ` along `g_H`; the structure `(f_W, D_W)` of `W` and the
closed subscheme `H_W` are only required to be equal to `g ≫ f`, `g⁻¹(D_Y)_red` and `g⁻¹(H)`. -/
private theorem exists_isReducedPullback_isPushforward_of_smooth {k : Type u} [Field k]
    [CharZero k] {B Y W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : Y ⟶ B} {DY H : Y.IdealSheafData} (hH : IsSubmanifoldOverBase sB DB f DY H 1)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {sX : Fin n → Γ(X, ⊤)}
    {τ : CobordantSequence sB DB (H.subschemeι ≫ f) (DY.comap H.subschemeι).radical n X fX DX
      actX sX}
    {l : Fin n → Label} (hl : τ.IsLabelling l)
    {Y₀ : Scheme.{u}} {fY₀ : Y₀ ⟶ B} {DY₀ : Y₀.IdealSheafData}
    {actY₀ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fY₀ ≫ sB))}
    {sY₀ : Fin n → Γ(Y₀, ⊤)} {S : CobordantSequence sB DB f DY n Y₀ fY₀ DY₀ actY₀ sY₀}
    {H' : Y₀.IdealSheafData} {e : H'.subscheme ≅ X}
    (hS : CobordantSequence.IsPushforward H τ S H' e)
    (g : W ⟶ Y) [Smooth g] {fW : W ⟶ B} (hfW : g ≫ f = fW) {DW : W.IdealSheafData}
    (hDW : (DY.comap g).radical = DW) {HW : W.IdealSheafData} (hHW : H.comap g = HW)
    (hle : H ≤ HW.map g)
    {m : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {actX₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX₁ ≫ sB))}
    {sX₁ : Fin m → Γ(X₁, ⊤)}
    {τ' : CobordantSequence sB DB (HW.subschemeι ≫ fW) (DW.comap HW.subschemeι).radical m X₁
      fX₁ DX₁ actX₁ sX₁}
    {l' : Fin m → Label} {hτ : X₁ ⟶ X}
    (hτ' : CobordantSequence.IsReducedPullback (HW.subschemeMap H g hle) τ l τ' l' hτ) :
    ∃ (Z : Scheme.{u}) (fZ : Z ⟶ B) (DZ : Z.IdealSheafData)
      (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fZ ≫ sB)))
      (t : Fin m → Γ(Z, ⊤)) (A : CobordantSequence sB DB fW DW m Z fZ DZ actZ t)
      (h : Z ⟶ Y₀) (HZ : Z.IdealSheafData) (e'' : HZ.subscheme ≅ X₁),
      CobordantSequence.IsReducedPullback g S l A l' h ∧
        CobordantSequence.IsPushforward HW τ' A HZ e'' := by
  subst hfW hDW hHW
  obtain ⟨m₁, Z, fZ, DZ, actZ, t, A, lA, h, hA⟩ :=
    CobordantSequence.exists_isReducedPullback_of_smooth S l g
  obtain ⟨rfl, hlab, act₂, t₂, S₂, HY, e'', hact, ht, hSA, hpf⟩ :=
    hS.exists_isPushforward_of_isReducedPullback_of_smooth hH hl g hτ' hA
  cases hlab
  cases hact
  cases ht
  cases hSA
  exact ⟨Z, fZ, DZ, _, _, A, h, HY, e'', hA, hpf⟩

/-- **Near the support the pushforwards have equal reduced pullbacks.** Let `F` be an order
reduction functor in relative logarithmic dimension `≤ n - 1` over a field of characteristic zero,
`(Y, 𝔞) ∈ 𝒞_n^max`, `H₁, H₂` maximal contacts for `𝔞`, `τᵢ` the values of `F` at
`(Hᵢ, 𝒞(𝒳, a) 𝒪_{Hᵢ}, a!)` and `Sᵢ` pushforwards of `τᵢ` along `Hᵢ`. Let `ψ, χ : W ⟶ Y` be étale
with `f ψ = f χ`, `ψ⁻¹(D_Y) = χ⁻¹(D_Y)`, `ψ^*𝒳 = χ^*𝒳`, `ψ⁻¹(H₁) = χ⁻¹(H₂)`, and identifying the
pullbacks along `ψ` and `χ` of every `𝔞`-admissible sequence, as in
`exists_etale_comap_eq_of_isMaximalContact`. Then there are reduced pullbacks `(A₁, lA₁)` of
`(S₁, l₁)` and `(A₂, lA₂)` of `(S₂, l₂)` along `ψ`, labelled cobordant sequences on `W`, such that
`(A₂, lA₂)` is equal to `(A₁, lA₁)` through some morphism `φ`. -/
@[mmp "lem_tzn1_al_contact_independence_near_support"]
public theorem exists_isReducedPullback_of_comap_eq_of_isMaximalContact {k : Type u} [Field k]
    [CharZero k] (n : ℤ)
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
    {B Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : Y ⟶ B}
    {DY : Y.IdealSheafData} {𝔞 : MarkedIdeal Y}
    (h𝔞 : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DY ∧
      (∀ (y : Y) (c : ToroidalChartOverBase sB DB f DY y), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ 𝔞.HasMaximalLogOrder f DY)
    {H₁ H₂ : Y.IdealSheafData}
    (hH₁ : 𝔞.IsMaximalContact sB DB f DY H₁) (hH₂ : 𝔞.IsMaximalContact sB DB f DY H₂)
    -- the value `τ₁ = F(H₁, 𝒞 𝒪_{H₁}, a!)`
    {m₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {actX₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
      (Over.mk (fX₁ ≫ sB))}
    {sX₁ : Fin m₁ → Γ(X₁, ⊤)}
    {τ₁ : CobordantSequence sB DB (H₁.subschemeι ≫ f) (DY.comap H₁.subschemeι).radical m₁ X₁
      fX₁ DX₁ actX₁ sX₁}
    {l₁ : Fin m₁ → Label} {hl₁ : τ₁.IsLabelling l₁}
    (hτ₁ : F sB DB (H₁.subschemeι ≫ f) (DY.comap H₁.subschemeι).radical
      ⟨(coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H₁.subschemeι, 𝔞.m.factorial⟩ =
      some ⟨m₁, X₁, fX₁, DX₁, actX₁, sX₁, ⟨(τ₁, l₁), hl₁⟩⟩)
    -- the value `τ₂ = F(H₂, 𝒞 𝒪_{H₂}, a!)`
    {m₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {actX₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₂).X
      (Over.mk (fX₂ ≫ sB))}
    {sX₂ : Fin m₂ → Γ(X₂, ⊤)}
    {τ₂ : CobordantSequence sB DB (H₂.subschemeι ≫ f) (DY.comap H₂.subschemeι).radical m₂ X₂
      fX₂ DX₂ actX₂ sX₂}
    {l₂ : Fin m₂ → Label} {hl₂ : τ₂.IsLabelling l₂}
    (hτ₂ : F sB DB (H₂.subschemeι ≫ f) (DY.comap H₂.subschemeι).radical
      ⟨(coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H₂.subschemeι, 𝔞.m.factorial⟩ =
      some ⟨m₂, X₂, fX₂, DX₂, actX₂, sX₂, ⟨(τ₂, l₂), hl₂⟩⟩)
    -- the pushforwards `S₁ = i¹_*τ₁` and `S₂ = i²_*τ₂`
    {Y₁ : Scheme.{u}} {fY₁ : Y₁ ⟶ B} {DY₁ : Y₁.IdealSheafData}
    {actY₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
      (Over.mk (fY₁ ≫ sB))}
    {sY₁ : Fin m₁ → Γ(Y₁, ⊤)} {S₁ : CobordantSequence sB DB f DY m₁ Y₁ fY₁ DY₁ actY₁ sY₁}
    {H₁' : Y₁.IdealSheafData} {e₁ : H₁'.subscheme ≅ X₁}
    (hS₁ : CobordantSequence.IsPushforward H₁ τ₁ S₁ H₁' e₁)
    {Y₂ : Scheme.{u}} {fY₂ : Y₂ ⟶ B} {DY₂ : Y₂.IdealSheafData}
    {actY₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₂).X
      (Over.mk (fY₂ ≫ sB))}
    {sY₂ : Fin m₂ → Γ(Y₂, ⊤)} {S₂ : CobordantSequence sB DB f DY m₂ Y₂ fY₂ DY₂ actY₂ sY₂}
    {H₂' : Y₂.IdealSheafData} {e₂ : H₂'.subscheme ≅ X₂}
    (hS₂ : CobordantSequence.IsPushforward H₂ τ₂ S₂ H₂' e₂)
    -- the gluing neighbourhood `(W̄, ψ, χ)` of `exists_etale_comap_eq_of_isMaximalContact`
    {W : Scheme.{u}} {ψ χ : W ⟶ Y} (hψ : Etale ψ) (hχ : Etale χ) (hf : ψ ≫ f = χ ≫ f)
    (hD : DY.comap ψ = DY.comap χ) (hW : IsLogSmoothOver sB DB (ψ ≫ f) (DY.comap ψ).radical)
    (hX : (homogenization f DY 𝔞).I.comap ψ = (homogenization f DY 𝔞).I.comap χ)
    (hH : H₁.comap ψ = H₂.comap χ)
    (htower : ∀ {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
      {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        (Over.mk (fX ≫ sB))}
      {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DY n X fX DX act s),
      𝔞.IsAdmissible S →
      ∃ (Z : Scheme.{u}) (ψZ χZ : Z ⟶ X) (πZ : Z ⟶ W)
        (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
          (Over.mk ((ψZ ≫ fX) ≫ sB))),
        CobordantSequence.rec
          (motive := fun n X fX _ _ _ _ ↦ (Z : Scheme.{u}) → (ψZ χZ : Z ⟶ X) → (Z ⟶ W) →
            ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
              (Over.mk ((ψZ ≫ fX) ≫ sB)) → Prop)
          (fun _ _ ψ₀ χ₀ π₀ _ ↦ IsIso π₀ ∧ ψ₀ = π₀ ≫ ψ ∧ χ₀ = π₀ ≫ χ)
          (fun {n₀ X₀ fX₀ _ _ _} _ K₀ d₀ _ _ _ {_} σ s₁ act₁ _ _ _ _ _ ih Z₁ ψ₁ χ₁ π₁ a₁ ↦
            ∃ (Z₀ : Scheme.{u}) (ψ₀ χ₀ : Z₀ ⟶ X₀) (π₀ : Z₀ ⟶ W)
              (a₀ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₀).X
                (Over.mk ((ψ₀ ≫ fX₀) ≫ sB)))
              (σ' : Z₁ ⟶ Z₀) (s' : Γ(Z₁, ⊤))
              (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
                (Over.mk (σ' ≫ (ψ₀ ≫ fX₀) ≫ sB))),
              ih Z₀ ψ₀ χ₀ π₀ a₀ ∧
              (∀ e : ℤ, weightedSectionIdeal (K₀.comap χ₀) d₀ e =
                weightedSectionIdeal (K₀.comap ψ₀) d₀ e) ∧
              IsCobordantBlowup ((ψ₀ ≫ fX₀) ≫ sB) (K₀.comap ψ₀) d₀ σ' s' ∧
              π₁ = σ' ≫ π₀ ∧ IsPullback ψ₁ σ' σ ψ₀ ∧ IsPullback χ₁ σ' σ χ₀ ∧
              ψ₁.appTop s₁ = s' ∧ χ₁.appTop s₁ = s' ∧
              a₁.smul.left ≫ ψ₁ = (_ ◁ Over.homMk ψ₁ ≫ act₁.smul).left ∧
              (∃ h : χ₁ ≫ σ ≫ fX₀ = ψ₁ ≫ σ ≫ fX₀,
                a₁.smul.left ≫ χ₁ = (_ ◁ Over.homMk (V := Over.mk ((σ ≫ fX₀) ≫ sB)) χ₁
                  (by simp [reassoc_of% h]) ≫ act₁.smul).left) ∧
              a₁.smul.left ≫ π₁ = (snd _ (Over.mk ((ψ₁ ≫ σ ≫ fX₀) ≫ sB))).left ≫ π₁)
          S Z ψZ χZ πZ actZ) :
    ∃ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B) (DZ : Z.IdealSheafData)
      (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fZ ≫ sB)))
      (t : Fin m → Γ(Z, ⊤))
      (A₁ : CobordantSequence sB DB (ψ ≫ f) (DY.comap ψ).radical m Z fZ DZ actZ t)
      (lA₁ : Fin m → Label) (h₁ : Z ⟶ Y₁)
      (m' : ℕ) (Z' : Scheme.{u}) (fZ' : Z' ⟶ B) (DZ' : Z'.IdealSheafData)
      (actZ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m').X
        (Over.mk (fZ' ≫ sB)))
      (t' : Fin m' → Γ(Z', ⊤))
      (A₂ : CobordantSequence sB DB (ψ ≫ f) (DY.comap ψ).radical m' Z' fZ' DZ' actZ' t')
      (lA₂ : Fin m' → Label) (h₂ : Z' ⟶ Y₂) (φ : Z' ⟶ Z),
      A₁.IsLabelling lA₁ ∧ A₂.IsLabelling lA₂ ∧
      CobordantSequence.IsReducedPullback ψ S₁ l₁ A₁ lA₁ h₁ ∧
      CobordantSequence.IsReducedPullback ψ S₂ l₂ A₂ lA₂ h₂ ∧
      -- `(A₂, lA₂)` is equal to `(A₁, lA₁)` through `φ`
      CobordantSequence.rec
        (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
          ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
            (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
              (Over.mk (fX₂ ≫ sB)))
            (t₂ : Fin n₂ → Γ(X₂, ⊤)),
            CobordantSequence sB DB (ψ ≫ f) (DY.comap ψ).radical n₂ X₂ fX₂ DX₂ act₂ t₂ →
              (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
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
        A₁ lA₁ m' Z' fZ' DZ' actZ' t' A₂ lA₂ φ := by
  haveI := hψ
  haveI := hχ
  obtain ⟨hB, hY, hdim, ha, hmax⟩ := h𝔞
  -- the restricted contact `H̄ = ψ⁻¹(H₁) = χ⁻¹(H₂)` and its coefficient ideal
  obtain ⟨hsub, -, -, htψ, htχ, hceq, hcl⟩ :=
    hH₁.logOrderReductionClass_comap_subschemeMap_of_etale hB hY hdim hf hD hX hH
  have hC₁ := hH₁.logOrderReductionClass_coefficientIdeal_comap hB hY hdim
  have hC₂ := hH₂.logOrderReductionClass_coefficientIdeal_comap hB hY hdim
  -- (OR2) at `τ₁` along `ψ_H` and at `τ₂` along `χ_H`: one value `τ̄` on `H̄`, equal to reduced
  -- pullbacks `T₁` of `τ₁` and `T₂` of `τ₂`
  obtain ⟨mT₁, ZT₁, fZT₁, DZT₁, actT₁, tT₁, T₁, lT₁, kT₁, hRb₁, mb, Zb, fZb, DZb, actZb, tb, τb,
      lb, hlb, ψ₁, hFb, hE₁⟩ :=
    hF.2.2.1 _ _ _ _ _ hC₁ sB DB _ _ _ htψ hcl τ₁ l₁ hl₁ hτ₁
  obtain ⟨mT₂, ZT₂, fZT₂, DZT₂, actT₂, tT₂, T₂, lT₂, kT₂, hRb₂, mb', Zb', fZb', DZb', actZb', tb',
      τb', lb', hlb', ψ₂, hFb', hE₂⟩ :=
    hF.2.2.1 _ _ _ _ _ hC₂ sB DB _ _ _ htχ
      ⟨hcl.1, hcl.2.1, hcl.2.2.1, hcl.2.2.2.1, fun h ↦ nomatch h⟩ τ₂ l₂ hl₂ hτ₂
  dsimp only at hFb hFb'
  rw [← hceq, hFb] at hFb'
  cases hFb'
  -- `T₂` is equal to `T₁`
  obtain ⟨hiso₂, hE₂'⟩ := CobordantSequence.equalThrough_refl_symm_trans.2.1 T₂ lT₂ τb lb ψ₂ hE₂
  have hE₁₂ := CobordantSequence.equalThrough_refl_symm_trans.2.2 T₁ lT₁ τb lb T₂ lT₂ ψ₁
    (inv ψ₂) hE₁ hE₂'
  -- the reduced pullbacks of `S₁` along `ψ` and of `S₂` along `χ` are pushforwards of `T₁`, `T₂`
  obtain ⟨Z₁, fZ₁, DZ₁, actZ₁, t₁, A₁, k₁, HZ₁, e₁', hA₁, hpf₁⟩ :=
    exists_isReducedPullback_isPushforward_of_smooth hH₁.1 hl₁ hS₁ ψ rfl rfl rfl
      (H₁.le_map_comap ψ) hRb₁
  obtain ⟨Z₂, fZ₂, DZ₂, actZ₂, t₂, A₂, k₂, HZ₂, e₂', hA₂, hpf₂⟩ :=
    exists_isReducedPullback_isPushforward_of_smooth hH₂.1 hl₂ hS₂ χ hf.symm (by rw [hD])
      hH.symm (by rw [hH]; exact H₂.le_map_comap χ) hRb₂
  -- the two pushforwards are equal
  obtain ⟨φ, hφ, -, -⟩ :=
    CobordantSequence.IsPushforward.exists_equalThrough hsub hE₁₂ hpf₁ hpf₂
  -- the reduced pullback of `S₂` along `χ` is one along `ψ`
  have hadm := (hF.isOrderReduction_of_isPushforward hB hY hdim ha hmax hH₂ hτ₂ hS₂).1
  obtain ⟨Zt, ψZ, χZ, πZ, actZt, hT⟩ := htower S₂ hadm
  obtain ⟨ε, -, hfin⟩ :=
    CobordantSequence.IsReducedPullback.exists_isReducedPullback_of_gluingNeighbourhood
      (centre_eq_weightedSectionIdeal_of_isPushforward hS₂) hT hA₂
  exact ⟨mT₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, A₁, lT₁, k₁, mT₂, Z₂, fZ₂, DZ₂, actZ₂, t₂, A₂, lT₂,
    ε ≫ ψZ, φ, hRb₁.isLabelling hl₁ |> hpf₁.isLabelling,
    hRb₂.isLabelling hl₂ |> hpf₂.isLabelling, hA₁, hfin, hφ⟩

end MarkedIdeal

end MMP

end
