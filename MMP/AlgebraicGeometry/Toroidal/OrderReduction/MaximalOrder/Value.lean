module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.Construction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.ContactValueIndependence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.CoproductContact
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.CoproductCover
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.DescendedPushforward
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.DatumIndependence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequenceExists
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.DescendedUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequenceLabelled
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.SmoothDefined

/-!
# The value of the maximal order construction

Let `n ≥ 0`, let `𝓕'` be an order reduction functor in relative logarithmic dimension `≤ n - 1`
(`IsLogOrderReductionFunctor`) over an algebraically closed field of characteristic zero, and let
`(W, ℐ, a) ∈ 𝒞_n^max`. Let `𝔡₀ = (U_α, H_α)` be a maximal contact datum of `(ℐ, a)`
(`MarkedIdeal.MaximalContactDatum`), with `p₀ : W̃₀ = ∐_α U_α → W`, inclusion
`i : H̃₀ = ∐_α H_α → W̃₀` and restricted coefficient ideal `𝒞̃₀ = 𝒞(𝒳₀, a) 𝒪_{H̃₀}`, `𝒳₀` the ideal
of the homogenization `ℋ(p₀^*ℐ, a)`. If `τ₀ = 𝓕'(H̃₀, 𝒞̃₀, a!)` is a sequence, then the maximal
order construction `𝓜(𝓕')(W, ℐ, a)` (`maximalOrderConstruction`) is a labelled cobordant sequence
`σ` with `p₀^*σ = i_*τ₀`.

## Main results

* `maximalOrderConstruction_eq_some_of_maximalContactDatum`: for an order reduction functor `𝓕'`,
  `(W, ℐ, a) ∈ 𝒞_n^max` and a maximal contact datum `𝔡₀` of `(ℐ, a)` with `𝓕'(H̃₀, 𝒞̃₀, a!)` a
  labelled sequence `(τ₀, l₀)`, the value of `maximalOrderConstruction k n F'` at `(W, ℐ, a)` is a
  labelled sequence `(S, l)`, and some reduced pullback of `(S, l)` along `p₀` equals some
  pushforward of `(τ₀, l₀)` along `H̃₀`.

## Implementation notes

* The objects `p₀`, the boundary `D_{W̃₀} = p₀⁻¹(D_W)_red` and the ideal of `H̃₀ ⊆ W̃₀` (the kernel
  of `∐_α H_α ⟶ ∐_α U_α`) are variables with defining equations, those of
  `maximalOrderConstruction`. The marked ideal on `H̃₀` is `(𝒞(𝒳₀, a).comap i, a!)`, with the
  structure morphism `i ≫ p₀ ≫ f` and the boundary `(D_{W̃₀} ∩ H̃₀)_red`.
* "`τ₀` is a sequence" is the equation `F' … = some ⟨…, ⟨(τ₀, l₀), _⟩⟩`.
* `p₀^*σ = i_*τ₀` is the relation of `maximalOrderConstruction`: a reduced pullback `(S₁, l₁)` of
  `(S, l)` along `p₀` (`CobordantSequence.IsReducedPullback`) and a pushforward `S₂` of `τ₀`
  (`CobordantSequence.IsPushforward`), labelled by `l₀`, are equal as labelled sequences: same
  length and labels and, recursively, the same ideals of sections `J_e(K_i, d_i)`
  (`weightedSectionIdeal`) on stages identified by isomorphisms over the previous ones matching the
  exceptional coordinates. This equality is written out by the recursor of `CobordantSequence`.
* The references work over `ℂ`, with all schemes of finite type. Here the field is any
  algebraically closed field of characteristic zero, and no finiteness of `W` is assumed: maximal
  contact data have arbitrary index sets, and the comparison of two maximal contacts
  (`MarkedIdeal.restrictedCoefficient_ne_none_of_isMaximalContact`) needs no quasi-compactness of
  the support.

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

/-- Every element of the type of labelled cobordant sequences, as in the value of
`maximalOrderConstruction`, is a tuple `⟨m, X, f_X, D_X, act, s, ⟨(S, l), hl⟩⟩`. -/
private theorem sigma_exists_aux {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (σ : (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})) :
    ∃ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)) (S : CobordantSequence sB DB f DW m X fX DX act s)
      (l : Fin m → Label) (hl : S.IsLabelling l),
      σ = ⟨m, X, fX, DX, act, s, ⟨(S, l), hl⟩⟩ := by
  obtain ⟨m, X, fX, DX, act, s, ⟨⟨S, l⟩, hl⟩⟩ := σ
  exact ⟨m, X, fX, DX, act, s, S, l, hl, rfl⟩

/-- The chosen witness of an existential statement satisfies the predicate, whatever it is equal
to. -/
private theorem choose_spec_eq_aux {α : Sort*} {p : α → Prop} (h : ∃ x, p x) {y : α}
    (hy : Classical.choose h = y) : p y := hy ▸ Classical.choose_spec h

/-- Eliminate an existential hypothesis `h : ∃ x, p x` into a variable `x` and the proof `h : p x`,
without generalising the (large) goal. -/
local macro "exel " h:ident x:ident : tactic =>
  `(tactic| refine Exists.elim $h (fun $x $h => ?_))

/-- **The value of the maximal order construction.** Let `F'` be an order reduction functor in
relative logarithmic dimension `≤ n - 1` over an algebraically closed field of characteristic
zero, `n ≥ 0`, `(W, 𝔞) ∈ 𝒞_n^max`, and `𝔡₀` a maximal contact datum of `𝔞 = (ℐ, a)`, with
`p₀ : ∐ U_α ⟶ W`, boundary `D₀ = p₀⁻¹(D_W)_red` and `H̃₀ = ∐ H_α` cut out by `H₀`. If the value
`τ₀` of `F'` at `(H̃₀, 𝒞(𝒳₀, a) 𝒪_{H̃₀}, a!)` is a sequence with labels `l₀`, where `𝒳₀` is the
ideal of `ℋ(p₀^*ℐ, a)`, then `maximalOrderConstruction k n F'` takes at `(W, 𝔞)` the value of a
labelled sequence `(S, l)`, some reduced pullback of which along `p₀` equals some pushforward of
`(τ₀, l₀)` along `H₀`. -/
@[mmp "lem_tzn1_al_maximal_order_value"]
public theorem maximalOrderConstruction_eq_some_of_maximalContactDatum {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {n : ℤ} (hn : 0 ≤ n)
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
    (h𝔞 : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ 𝔞.HasMaximalLogOrder f DW)
    (𝔡₀ : MarkedIdeal.MaximalContactDatum sB DB f DW 𝔞)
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
      ⟨(MarkedIdeal.coefficientIdeal (p₀ ≫ f) D₀
        (MarkedIdeal.homogenization (p₀ ≫ f) D₀ ⟨𝔞.I.comap p₀, 𝔞.m⟩)).I.comap H₀.subschemeι,
        𝔞.m.factorial⟩ =
      some ⟨m₀, X₀, fX₀, DX₀, act₀, s₀, ⟨(τ₀, l₀), hl₀⟩⟩) :
    ∃ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
      (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        (Over.mk (fX ≫ sB)))
      (s : Fin m → Γ(X, ⊤)) (S : CobordantSequence sB DB f DW m X fX DX act s)
      (l : Fin m → Label) (hl : S.IsLabelling l),
      maximalOrderConstruction k n F' sB DB f DW 𝔞 = some ⟨m, X, fX, DX, act, s, ⟨(S, l), hl⟩⟩ ∧
      -- `p₀^*σ = i_*τ₀`
      ∃ (m₁ : ℕ) (Z₁ : Scheme.{u}) (fZ₁ : Z₁ ⟶ B) (DZ₁ : Z₁.IdealSheafData)
        (actZ₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₁).X
          (Over.mk (fZ₁ ≫ sB)))
        (t₁ : Fin m₁ → Γ(Z₁, ⊤)) (S₁ : CobordantSequence sB DB (p₀ ≫ f) D₀ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁)
        (l₁ : Fin m₁ → Label) (h : Z₁ ⟶ X)
        (Z₂ : Scheme.{u}) (fZ₂ : Z₂ ⟶ B) (DZ₂ : Z₂.IdealSheafData)
        (actZ₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m₀).X
          (Over.mk (fZ₂ ≫ sB)))
        (t₂ : Fin m₀ → Γ(Z₂, ⊤)) (S₂ : CobordantSequence sB DB (p₀ ≫ f) D₀ m₀ Z₂ fZ₂ DZ₂ actZ₂ t₂)
        (H' : Z₂.IdealSheafData) (e : H'.subscheme ≅ X₀) (φ : Z₂ ⟶ Z₁),
        S.IsReducedPullback p₀ l S₁ l₁ h ∧ CobordantSequence.IsPushforward H₀ τ₀ S₂ H' e ∧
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
          S₁ l₁ m₀ Z₂ fZ₂ DZ₂ actZ₂ t₂ S₂ l₀ φ := by
  subst hp₀ hD₀ hH₀
  have hcov := MarkedIdeal.MaximalContactDatum.coproduct_cover h𝔞.2.1 𝔡₀
  have hcon := MarkedIdeal.MaximalContactDatum.coproduct_contact h𝔞.2.1 𝔡₀
  haveI := hcov.2.2.2.1
  haveI := hcov.2.2.2.2.1
  have ep := CobordantSequence.exists_isPushforward hcov.2.2.2.2.2.1 hcon.1.1 τ₀
  exel ep Zp
  exel ep fZp
  exel ep DZp
  exel ep actZp
  exel ep tp
  exel ep Sp
  exel ep Hp
  exel ep eHp
  have hSp := ep.1
  have ed := MarkedIdeal.MaximalContactDatum.exists_isReducedPullback_equalThrough_of_isPushforward
    hF h𝔞 𝔡₀ rfl rfl rfl h₀ hSp
  exel ed m
  exel ed X
  exel ed fX
  exel ed DX
  exel ed act
  exel ed s
  exel ed σ
  exel ed l
  have hl := ed.1
  have ed2 := ed.2
  exel ed2 m₁
  exel ed2 Z₁
  exel ed2 fZ₁
  exel ed2 DZ₁
  exel ed2 actZ₁
  exel ed2 t₁
  exel ed2 A
  exel ed2 lA
  exel ed2 h
  exel ed2 φ
  have hσA := ed2.1
  have hφ := ed2.2
  unfold maximalOrderConstruction
  dsimp only
  split
  · rename_i hM
    have hs := sigma_exists_aux (Classical.choose hM.2.2)
    exel hs mc
    exel hs Xc
    exel hs fXc
    exel hs DXc
    exel hs actc
    exel hs sc
    exel hs Sc
    exel hs lc
    exel hs hlc
    have hQ := choose_spec_eq_aux hM.2.2 hs
    have hP := hQ.1 𝔡₀ τ₀ l₀ hl₀ h₀
    exel hP n₁c
    exel hP Y₁c
    exel hP fY₁c
    exel hP DY₁c
    exel hP actY₁c
    exel hP tY₁c
    exel hP S₁c
    exel hP l₁c
    exel hP h₁c
    exel hP Y₂c
    exel hP fY₂c
    exel hP DY₂c
    exel hP actY₂c
    exel hP tY₂c
    exel hP S₂c
    exel hP H₂c
    exel hP e₂c
    exact Exists.elim hP.2.2 fun φc hφc =>
      ⟨mc, Xc, fXc, DXc, actc, sc, Sc, lc, hlc, congrArg some hs, n₁c, Y₁c, fY₁c, DY₁c, actY₁c,
        tY₁c, S₁c, l₁c, h₁c, Y₂c, fY₂c, DY₂c, actY₂c, tY₂c, S₂c, H₂c, e₂c, φc, hP.1, hP.2.1, hφc⟩
  · rename_i hM
    exfalso
    apply hM
    refine ⟨⟨h𝔞.1, h𝔞.2.1, h𝔞.2.2.1, h𝔞.2.2.2.1, fun _ ↦ h𝔞.2.2.2.2⟩, ?_,
      ⟨m, X, fX, DX, act, s, ⟨(σ, l), hl⟩⟩, ?_, ?_⟩
    · intro 𝔡
      exact MarkedIdeal.MaximalContactDatum.coproduct_class_and_value_ne_none hF
        ⟨h𝔞.1, h𝔞.2.1, h𝔞.2.2.1, h𝔞.2.2.2.1, fun _ ↦ h𝔞.2.2.2.2⟩ 𝔡₀
        (fun h ↦ Option.some_ne_none _ (h₀.symm.trans h)) 𝔡
    · intro 𝔡 m' Xτ fXτ DXτ actτ sτ τ lτ hlτ hτ
      have hcov𝔡 := MarkedIdeal.MaximalContactDatum.coproduct_cover h𝔞.2.1 𝔡
      have hcon𝔡 := MarkedIdeal.MaximalContactDatum.coproduct_contact h𝔞.2.1 𝔡
      haveI := hcov𝔡.2.2.2.1
      have e1 := CobordantSequence.exists_isPushforward hcov𝔡.2.2.2.2.2.1 hcon𝔡.1.1 τ
      have e2 := σ.exists_isReducedPullback_of_smooth l (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι)
      exel e1 Y₂
      exel e1 fY₂
      exel e1 DY₂
      exel e1 actY₂
      exel e1 tY₂
      exel e1 S₂
      exel e1 H₂
      exel e1 e₂
      exel e2 n₁
      exel e2 Y₁
      exel e2 fY₁
      exel e2 DY₁
      exel e2 actY₁
      exel e2 tY₁
      exel e2 S₁
      exel e2 l₁
      exel e2 h₁
      have e3 :=
        MarkedIdeal.MaximalContactDatum.exists_equalThrough_of_isReducedPullback_of_isPushforward
          hF h𝔞 𝔡₀ rfl rfl rfl h₀ hSp hl hσA hφ 𝔡 rfl rfl rfl hτ e1.1 e2
      exact Exists.elim e3 fun ψ hψ =>
        ⟨n₁, Y₁, fY₁, DY₁, actY₁, tY₁, S₁, l₁, h₁, Y₂, fY₂, DY₂, actY₂, tY₂, S₂, H₂, e₂, e2, e1.1,
        ψ, hψ⟩
    · intro σ' hP'
      have hu := hP' 𝔡₀ τ₀ l₀ hl₀ h₀
      exel hu n₁'
      exel hu Z₁'
      exel hu fZ₁'
      exel hu DZ₁'
      exel hu actZ₁'
      exel hu t₁'
      exel hu A'
      exel hu lA'
      exel hu h'
      exel hu Z₂'
      exel hu fZ₂'
      exel hu DZ₂'
      exel hu actZ₂'
      exel hu t₂'
      exel hu S₂'
      exel hu H''
      exel hu e'
      exact Exists.elim hu.2.2 fun φ' hφ' =>
        CobordantSequence.IsReducedPullback.exists_equalThrough_of_isPushforward
          (Limits.Sigma.desc fun α ↦ (𝔡₀.U α).ι) rfl rfl hcon.1.1 hl₀ hSp hu.2.1 hl
          σ'.2.2.2.2.2.2.2 hσA hu.1 hφ hφ'

end MMP

end
