module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.Construction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.DatumExists
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.Value
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.OrderReduction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.OrderReduction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.TwoContacts
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.ValuePushforwardEtale
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.SmoothPullbackCommute
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.SequencePullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackDescent
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.PullbackTwoRoutes
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.StageSequence
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.OrderReduction
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.Failure
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.OrderReduction
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.StageSequence
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.PullbackTwoRoutes

/-!
# The maximal order case of order reduction

Let `n ≥ 0` and let `𝓕'` be an order reduction functor in relative logarithmic dimension
`≤ n - 1`, that is, on the class `𝒞_{n-1}` (`IsLogOrderReductionFunctor k (n - 1) false`). Then
the maximal order construction `𝓜(𝓕')` (`maximalOrderConstruction`), which reduces a marked ideal
of maximal order to its restricted coefficient ideal on a maximal contact hypersurface, is an
order reduction functor on the class `𝒞_n^max` of triples of maximal order
(`IsLogOrderReductionFunctor k n true`).

## Main results

* `IsLogOrderReductionFunctor.maximalOrderConstruction`: if `𝓕'` is an order reduction functor
  on `𝒞_{n-1}` and `n ≥ 0`, then `𝓜(𝓕')` is an order reduction functor on `𝒞_n^max`.

## Implementation notes

Abramovich, Temkin and Włodarczyk work over `ℂ`; here the base field `k` is an arbitrary
algebraically closed field of characteristic zero. In positive characteristic maximal contact
hypersurfaces need not exist, so `𝓜(𝓕')` generally fails, and the non-failure axiom of an order
reduction functor does not hold.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §2.9, Case A
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.3
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

private theorem moc_dite_choose {A B : Prop} {β : Type _} {Q : β → Prop}
    {inst : Decidable (A ∧ B ∧ ∃ y, Q y)} {x : β}
    (h : @dite _ (A ∧ B ∧ ∃ y, Q y) inst (fun hM => some (Classical.choose hM.2.2))
      (fun _ => none) = some x) :
    A ∧ B ∧ Q x := by
  by_cases hM : A ∧ B ∧ ∃ y, Q y
  · rw [dif_pos hM] at h
    obtain rfl := Option.some.inj h
    exact ⟨hM.1, hM.2.1, Classical.choose_spec hM.2.2⟩
  · rw [dif_neg hM] at h
    cases h

section Aux

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ}
    {F' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}

/-- (OR1) for the maximal order construction. -/
private theorem moc_or1
    (hF' : IsLogOrderReductionFunctor k (n - 1) false F')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (𝔞 : MarkedIdeal W)
    (hC : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ (true = true → 𝔞.HasMaximalLogOrder f DW))
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))}
    {s : Fin m → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW m X fX DX act s) (l : Fin m → Label)
    (hl : S.IsLabelling l)
    (h : maximalOrderConstruction k n F' sB DB f DW 𝔞 = some ⟨m, X, fX, DX, act, s, ⟨(S, l), hl⟩⟩) :
    𝔞.IsOrderReduction S := by
  unfold maximalOrderConstruction at h
  dsimp only at h
  obtain ⟨-, hB, hQ⟩ := moc_dite_choose h
  obtain ⟨𝔡⟩ := MarkedIdeal.HasMaximalLogOrder.nonempty_maximalContactDatum hC.2.1
    (hC.2.2.2.2 rfl) hC.2.2.2.1
  obtain ⟨-, hne⟩ := hB 𝔡
  obtain ⟨⟨m', Xτ, fXτ, DXτ, actτ, sτ, ⟨⟨τ, lτ⟩, hτ⟩⟩, hFeq⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, S₁, l₁, h₁, Z₂, fZ₂, DZ₂, actZ₂, t₂, S₂, H', e, hRP, hPF,
    φ, hφ⟩ := hQ.1 𝔡 τ lτ hτ hFeq
  have hcov := MarkedIdeal.MaximalContactDatum.coproduct_cover hC.2.1 𝔡
  have hcon := MarkedIdeal.MaximalContactDatum.coproduct_contact hC.2.1 𝔡
  haveI := hcov.2.2.2.1
  haveI := hcov.2.2.2.2.1
  have hW' := (hcon.2 n hC).1
  have hOR2 := IsLogOrderReductionFunctor.isOrderReduction_of_isPushforward hF'
    (𝔞 := ⟨𝔞.I.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι), 𝔞.m⟩) hW'.1 hW'.2.1 hW'.2.2.1
    hW'.2.2.2.1 (hW'.2.2.2.2 rfl) hcon.1 hFeq hPF
  have hOR3 := eqor_transfer S₁ l₁ S₂ lτ φ hφ _ hOR2
  exact CobordantSequence.IsLabelling.isOrderReduction_of_isReducedPullback_of_etale _ rfl rfl hl
    hRP 𝔞 hOR3

private theorem moc_radical_comap_radical {X Y : Scheme.{u}} (J : Y.IdealSheafData) (g : X ⟶ Y) :
    (J.radical.comap g).radical = (J.comap g).radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, ← Scheme.IdealSheafData.vanishingIdeal_support
    (I := J.comap g), Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap,
    Scheme.IdealSheafData.support_radical]

open MarkedIdeal MarkedIdeal.MaximalContactDatum in
/-- One member of the cover in (OR3): an étale `e : T ⟶ W` with a maximal contact `H₀` on which
`F'` has a value gives a value of `F'` on the pullback of `H̃` along `e`, for any datum. -/
private theorem moc_cover_step
    (hF' : IsLogOrderReductionFunctor k (n - 1) false F')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    (hC : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ (true = true → 𝔞.HasMaximalLogOrder f DW))
    (𝔡 : MaximalContactDatum sB DB f DW 𝔞)
    {T : Scheme.{u}} (e : T ⟶ W) [Etale e] {fT : T ⟶ B} {DT : T.IdealSheafData}
    {𝔞T : MarkedIdeal T} (hfT : e ≫ f = fT) (hDT : (DW.comap e).radical = DT)
    (h𝔞T : (⟨𝔞.I.comap e, 𝔞.m⟩ : MarkedIdeal T) = 𝔞T) {H₀ : T.IdealSheafData}
    (hH₀ : IsMaximalContact sB DB fT DT 𝔞T H₀)
    (h₀ : F' sB DB (H₀.subschemeι ≫ fT) (DT.comap H₀.subschemeι).radical
      ⟨(coefficientIdeal fT DT (homogenization fT DT 𝔞T)).I.comap H₀.subschemeι,
        𝔞T.m.factorial⟩ ≠ none) :
    let p : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W := Limits.Sigma.desc fun α ↦ (𝔡.U α).ι
    let D := (DW.comap p).radical
    let H := (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker
    let q := Limits.pullback.snd e p
    let qH : (H.comap q).subscheme ⟶ H.subscheme :=
      Scheme.IdealSheafData.subschemeMap (H.comap q) H q (H.le_map_comap q)
    Etale qH ∧
    (∀ (w : H.subscheme) (t : T), e.base t = p.base (H.subschemeι.base w) →
      ∃ z, qH.base z = w) ∧
    F' sB DB (qH ≫ H.subschemeι ≫ p ≫ f)
      (((D.comap H.subschemeι).radical).comap qH).radical
      ⟨((coefficientIdeal (p ≫ f) D (homogenization (p ≫ f) D ⟨𝔞.I.comap p, 𝔞.m⟩)).I.comap
          H.subschemeι).comap qH, 𝔞.m.factorial⟩ ≠ none := by
  subst hfT hDT h𝔞T
  intro p D H q qH
  have hW := hC.2.1
  have hcov := coproduct_cover hW 𝔡
  haveI : Etale p := hcov.2.2.2.1
  have hc := coproduct_contact hW 𝔡
  have hHc : IsMaximalContact sB DB (p ≫ f) D ⟨𝔞.I.comap p, 𝔞.m⟩ H := hc.1
  have hcl₀ : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB (e ≫ f) (DW.comap e).radical ∧
      (∀ (y : T) (c : ToroidalChartOverBase sB DB (e ≫ f) (DW.comap e).radical y),
        (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ (⟨𝔞.I.comap e, 𝔞.m⟩ : MarkedIdeal T).m ∧
      HasMaximalLogOrder (e ≫ f) (DW.comap e).radical ⟨𝔞.I.comap e, 𝔞.m⟩ := by
    obtain ⟨a, b, c, d, e'⟩ := logOrderReductionClass_comap_of_etale n true hC e
    exact ⟨a, b, c, d, e' rfl⟩
  have hclW : IsLogSmoothOver sB DB (p ≫ f) D := hcov.2.2.2.2.2.1
  let q₀ := Limits.pullback.fst e p
  haveI : Etale q₀ := by dsimp [q₀]; infer_instance
  haveI : Etale q := by dsimp [q]; infer_instance
  have hcond : q₀ ≫ e = q ≫ p := Limits.pullback.condition
  have e1 : q ≫ p ≫ f = q₀ ≫ e ≫ f := by
    rw [← Category.assoc, ← hcond, Category.assoc]
  have e2 : (D.comap q).radical = ((DW.comap e).radical.comap q₀).radical := by
    show ((DW.comap p).radical.comap q).radical = ((DW.comap e).radical.comap q₀).radical
    rw [moc_radical_comap_radical, moc_radical_comap_radical,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcond]
  have e3 : (𝔞.I.comap p).comap q = (𝔞.I.comap e).comap q₀ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcond]
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 h₀
  obtain ⟨m, X, fX, DX, act, s, ⟨⟨τ, l⟩, hl⟩⟩ := σ
  obtain ⟨hY, -, -, -, -, -, -, -, -, -, -, -,
      ⟨mY, XY, fXY, DXY, actXY, sXY, τY, lY, hlY, -, hFY, -⟩, -⟩ :=
    hH₀.exists_value_isReducedPullback_isPushforward_of_etale hF' hcl₀ hσ q₀
  have h1 := fun h ↦ Option.some_ne_none _ (hFY.symm.trans h)
  have hH₁ := (hH₀.coefficientIdeal_comap_subschemeMap_of_etale hcl₀.2.1 q₀).1
  obtain ⟨hHq, hEtqH, hsurjqH, ef, eD, -, hC'⟩ :=
    hHc.coefficientIdeal_comap_subschemeMap_of_etale hclW q
  have hH₂ : IsMaximalContact sB DB (q₀ ≫ e ≫ f) ((DW.comap e).radical.comap q₀).radical
      ⟨(𝔞.I.comap e).comap q₀, 𝔞.m⟩ (H.comap q) := by
    rw [← e1, ← e2, ← e3]; exact hHq
  have hfail := restrictedCoefficient_ne_none_of_isMaximalContact hF' hY.1 hY.2.1 hY.2.2.1
    hY.2.2.2.1 hY.2.2.2.2 hH₁ hH₂ h1
  have hfail' : F' sB DB ((H.comap q).subschemeι ≫ q ≫ p ≫ f)
      ((D.comap q).radical.comap (H.comap q).subschemeι).radical
      ⟨(coefficientIdeal (q ≫ p ≫ f) (D.comap q).radical
        (homogenization (q ≫ p ≫ f) (D.comap q).radical ⟨(𝔞.I.comap p).comap q, 𝔞.m⟩)).I.comap
          (H.comap q).subschemeι, 𝔞.m.factorial⟩ ≠ none := by
    rw [e1, e2, e3]; exact hfail
  refine ⟨hEtqH, ?_, ?_⟩
  · intro w t ht
    obtain ⟨y, -, hy2⟩ := Scheme.Pullback.exists_preimage_pullback (f := e) (g := p) t
      (H.subschemeι.base w) ht
    have hy : y ∈ Set.range (H.comap q).subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι, SetLike.mem_coe,
        Scheme.IdealSheafData.support_comap]
      show q y ∈ H.support
      rw [hy2, ← SetLike.mem_coe, ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨w, rfl⟩
    obtain ⟨z, hz⟩ := hy
    refine ⟨z, ?_⟩
    have hι : qH ≫ H.subschemeι = (H.comap q).subschemeι ≫ q :=
      Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
    apply Scheme.Hom.injective H.subschemeι
    have h1 : H.subschemeι (qH z) = q ((H.comap q).subschemeι z) := by
      rw [← Scheme.Hom.comp_apply, hι, Scheme.Hom.comp_apply]
    rw [h1, hz]
    exact hy2
  · rw [ef, eD, ← hC'] 
    exact hfail'

open MarkedIdeal MarkedIdeal.MaximalContactDatum in
/-- One member of the cover in (OR3), from a datum on the étale `Y₁ ⟶ W`. -/
private theorem moc_cover_step'
    (hF' : IsLogOrderReductionFunctor k (n - 1) false F')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    (hC : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ (true = true → 𝔞.HasMaximalLogOrder f DW))
    (𝔡 : MaximalContactDatum sB DB f DW 𝔞)
    {Y₁ : Scheme.{u}} (g : Y₁ ⟶ W) [Etale g]
    (𝔡₁ : MaximalContactDatum sB DB (g ≫ f) (DW.comap g).radical ⟨𝔞.I.comap g, 𝔞.m⟩)
    (h₁ : let p₁ : (∐ fun α ↦ (𝔡₁.U α).toScheme) ⟶ Y₁ := Limits.Sigma.desc fun α ↦ (𝔡₁.U α).ι
      let D₁ := ((DW.comap g).radical.comap p₁).radical
      let H₁ := (Limits.Sigma.map fun α ↦ (𝔡₁.H α).subschemeι).ker
      F' sB DB (H₁.subschemeι ≫ p₁ ≫ g ≫ f) (D₁.comap H₁.subschemeι).radical
        ⟨(coefficientIdeal (p₁ ≫ g ≫ f) D₁
          (homogenization (p₁ ≫ g ≫ f) D₁ ⟨(𝔞.I.comap g).comap p₁, 𝔞.m⟩)).I.comap H₁.subschemeι,
          𝔞.m.factorial⟩ ≠ none) :
    let p₁ : (∐ fun α ↦ (𝔡₁.U α).toScheme) ⟶ Y₁ := Limits.Sigma.desc fun α ↦ (𝔡₁.U α).ι
    let p : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W := Limits.Sigma.desc fun α ↦ (𝔡.U α).ι
    let D := (DW.comap p).radical
    let H := (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker
    let q := Limits.pullback.snd (p₁ ≫ g) p
    let qH : (H.comap q).subscheme ⟶ H.subscheme :=
      Scheme.IdealSheafData.subschemeMap (H.comap q) H q (H.le_map_comap q)
    Etale qH ∧
    (∀ (w : H.subscheme) (y : Y₁), g.base y = p.base (H.subschemeι.base w) →
      ∃ z, qH.base z = w) ∧
    F' sB DB (qH ≫ H.subschemeι ≫ p ≫ f)
      (((D.comap H.subschemeι).radical).comap qH).radical
      ⟨((coefficientIdeal (p ≫ f) D (homogenization (p ≫ f) D ⟨𝔞.I.comap p, 𝔞.m⟩)).I.comap
          H.subschemeι).comap qH, 𝔞.m.factorial⟩ ≠ none := by
  intro p₁ p D H q qH
  have hWY := (logOrderReductionClass_comap_of_etale n true hC g).2.1
  have hcov₁ := coproduct_cover hWY 𝔡₁
  haveI : Etale p₁ := hcov₁.2.2.2.1
  haveI : Surjective p₁ := hcov₁.2.2.2.2.1
  have hc₁ := coproduct_contact hWY 𝔡₁
  have hD : (DW.comap (p₁ ≫ g)).radical = ((DW.comap g).radical.comap p₁).radical := by
    rw [moc_radical_comap_radical, ← Scheme.IdealSheafData.comap_comp]
  have h𝔞 : (⟨𝔞.I.comap (p₁ ≫ g), 𝔞.m⟩ : MarkedIdeal _) = ⟨(𝔞.I.comap g).comap p₁, 𝔞.m⟩ := by
    rw [Scheme.IdealSheafData.comap_comp]
  have hres := moc_cover_step hF' hC 𝔡 (p₁ ≫ g) (Category.assoc _ _ _) hD h𝔞 hc₁.1 h₁
  refine ⟨hres.1, fun w y hy => ?_, hres.2.2⟩
  obtain ⟨t, ht⟩ := (inferInstance : Surjective p₁).surj y
  refine hres.2.1 w t ?_
  rw [← hy, ← ht]
  rfl

private theorem moc_dite_ne_none {P : Prop} {inst : Decidable P} {β : Type _} {g : P → β}
    (h : @dite _ P inst (fun hM => some (g hM)) (fun _ => none) ≠ none) : P := by
  by_contra hP
  rw [dif_neg hP] at h
  exact h rfl

open MarkedIdeal MarkedIdeal.MaximalContactDatum in
/-- One member of the cover in (OR3), from a value of `𝓜(F')` on the étale `Y₁ ⟶ W`. -/
private theorem moc_cover_step''
    (hF' : IsLogOrderReductionFunctor k (n - 1) false F')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    (hC : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ (true = true → 𝔞.HasMaximalLogOrder f DW))
    (𝔡 : MaximalContactDatum sB DB f DW 𝔞)
    {Y₁ : Scheme.{u}} (g : Y₁ ⟶ W) [Etale g]
    (hM : maximalOrderConstruction k n F' sB DB (g ≫ f) (DW.comap g).radical
      ⟨𝔞.I.comap g, 𝔞.m⟩ ≠ none) :
    let p : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W := Limits.Sigma.desc fun α ↦ (𝔡.U α).ι
    let D := (DW.comap p).radical
    let H := (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker
    ∃ (Z : Scheme.{u}) (qH : Z ⟶ H.subscheme),
    Etale qH ∧
    (∀ (w : H.subscheme) (y : Y₁), g.base y = p.base (H.subschemeι.base w) →
      ∃ z, qH.base z = w) ∧
    F' sB DB (qH ≫ H.subschemeι ≫ p ≫ f)
      (((D.comap H.subschemeι).radical).comap qH).radical
      ⟨((coefficientIdeal (p ≫ f) D (homogenization (p ≫ f) D ⟨𝔞.I.comap p, 𝔞.m⟩)).I.comap
          H.subschemeι).comap qH, 𝔞.m.factorial⟩ ≠ none := by
  intro p D H
  have hCj := logOrderReductionClass_comap_of_etale n true hC g
  obtain ⟨𝔡₁⟩ := HasMaximalLogOrder.nonempty_maximalContactDatum hCj.2.1
    (hCj.2.2.2.2 rfl) hCj.2.2.2.1
  unfold maximalOrderConstruction at hM
  dsimp only at hM
  have hM' := moc_dite_ne_none hM
  have h₁ := (hM'.2.1 𝔡₁).2
  have := moc_cover_step' hF' hC 𝔡 g 𝔡₁ h₁
  exact ⟨_, _, this⟩

open MarkedIdeal MarkedIdeal.MaximalContactDatum in
/-- (OR3) for the maximal order construction. -/
private theorem moc_or3 (hn : 0 ≤ n)
    (hF' : IsLogOrderReductionFunctor k (n - 1) false F')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    (hC : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ (true = true → 𝔞.HasMaximalLogOrder f DW))
    (r : ℕ) (Y : Fin r → Scheme.{u}) (g : ∀ j, Y j ⟶ W) (hg : ∀ j, Etale (g j))
    (hsurj : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w)
    (hne : ∀ j, maximalOrderConstruction k n F' sB DB (g j ≫ f) (DW.comap (g j)).radical
      ⟨𝔞.I.comap (g j), 𝔞.m⟩ ≠ none) :
    maximalOrderConstruction k n F' sB DB f DW 𝔞 ≠ none := by
  obtain ⟨𝔡⟩ := HasMaximalLogOrder.nonempty_maximalContactDatum hC.2.1
    (hC.2.2.2.2 rfl) hC.2.2.2.1
  let p : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W := Limits.Sigma.desc fun α ↦ (𝔡.U α).ι
  let D := (DW.comap p).radical
  let H := (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker
  let Ct : MarkedIdeal H.subscheme :=
    ⟨(coefficientIdeal (p ≫ f) D (homogenization (p ≫ f) D ⟨𝔞.I.comap p, 𝔞.m⟩)).I.comap
      H.subschemeι, 𝔞.m.factorial⟩
  have key : ∀ j, ∃ (Z : Scheme.{u}) (qH : Z ⟶ H.subscheme), Etale qH ∧
      (∀ (w : H.subscheme) (y : Y j), (g j).base y = p.base (H.subschemeι.base w) →
        ∃ z, qH.base z = w) ∧
      F' sB DB (qH ≫ H.subschemeι ≫ p ≫ f)
        (((D.comap H.subschemeι).radical).comap qH).radical
        ⟨Ct.I.comap qH, 𝔞.m.factorial⟩ ≠ none := fun j ↦ by
    haveI := hg j
    exact moc_cover_step'' hF' hC 𝔡 (g j) (hne j)
  choose Z qH hEt hsj hval using key
  have hcov := coproduct_cover hC.2.1 𝔡
  have hcon := coproduct_contact hC.2.1 𝔡
  haveI : Etale p := hcov.2.2.2.1
  haveI : Surjective p := hcov.2.2.2.2.1
  have hclass := (hcon.2 n hC).2
  have hval₀ : F' sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical Ct ≠ none :=
    hF'.2.2.2 sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical Ct hclass r Z qH hEt
      (fun w ↦ by
        obtain ⟨j, y, hy⟩ := hsurj (p.base (H.subschemeι.base w))
        obtain ⟨z, hz⟩ := hsj j w y hy
        exact ⟨j, z, hz⟩)
      (fun j ↦ logOrderReductionClass_comap_of_etale (n - 1) false hclass (qH j)) hval
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 hval₀
  obtain ⟨m, X, fX, DX, act, s, ⟨⟨τ, l⟩, hl⟩⟩ := σ
  have hex := maximalOrderConstruction_eq_some_of_maximalContactDatum hn hF'
    ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2 rfl⟩ 𝔡 rfl rfl rfl hσ
  obtain ⟨m₂, X₂, fX₂, DX₂, act₂, s₂, S₂, l₂, hl₂, hMeq, -⟩ := hex
  rw [hMeq]
  exact Option.some_ne_none _

open MarkedIdeal MarkedIdeal.MaximalContactDatum in
/-- The restricted coefficient ideal of a marked ideal with empty support has empty support. -/
private theorem moc_logSupport_ct
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    (hC : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ (true = true → 𝔞.HasMaximalLogOrder f DW))
    (hsupp : 𝔞.logSupport f DW = ∅) (𝔡 : MaximalContactDatum sB DB f DW 𝔞) :
    let p : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W := Limits.Sigma.desc fun α ↦ (𝔡.U α).ι
    let D := (DW.comap p).radical
    let H := (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker
    let Ct : MarkedIdeal H.subscheme :=
      ⟨(coefficientIdeal (p ≫ f) D (homogenization (p ≫ f) D ⟨𝔞.I.comap p, 𝔞.m⟩)).I.comap
        H.subschemeι, 𝔞.m.factorial⟩
    Ct.logSupport (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical = ∅ := by
  intro p D H Ct
  have hW := hC.2.1
  have hcov := coproduct_cover hW 𝔡
  haveI : Etale p := hcov.2.2.2.1
  have hcon := coproduct_contact hW 𝔡
  have hclass := (hcon.2 n hC).2
  have hWt : IsLogSmoothOver sB DB (p ≫ f) D := hcov.2.2.2.2.2.1
  have hsupp' : MarkedIdeal.logSupport (p ≫ f) D
      (⟨𝔞.I.comap p, 𝔞.m⟩ : MarkedIdeal (∐ fun α ↦ (𝔡.U α).toScheme)) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have h1 := hW.logOrder_comap_of_smooth p 𝔞.I x
    have hmem : p.base x ∈ 𝔞.logSupport f DW := by
      show (𝔞.m : ℕ∞) ≤ logOrder f DW 𝔞.I (p.base x)
      rw [← h1]
      exact hx
    rw [hsupp] at hmem
    exact hmem
  refine logSupport_eq_empty_cf hclass.2.1 Ct hclass.2.2.2.1 ?_
  intro w hw
  have hw' : H.subschemeι.base w ∈ (coefficientIdeal (p ≫ f) D
      (homogenization (p ≫ f) D ⟨𝔞.I.comap p, 𝔞.m⟩)).I.support := by
    have : w ∈ (((coefficientIdeal (p ≫ f) D
      (homogenization (p ≫ f) D ⟨𝔞.I.comap p, 𝔞.m⟩)).I.comap H.subschemeι).support :
        Set H.subscheme) := hw
    rw [SetLike.mem_coe, Scheme.IdealSheafData.support_comap] at this
    exact this
  have hsub := support_coefficientIdeal_subset_cf hWt (𝔞 := ⟨𝔞.I.comap p, 𝔞.m⟩) hC.2.2.2.1
  have := hsub hw'
  rw [hsupp'] at this
  exact this

open MarkedIdeal MarkedIdeal.MaximalContactDatum in
/-- If the support is empty, the value of `F'` on any restricted coefficient ideal is empty. -/
private theorem moc_val_nil
    (hF' : IsLogOrderReductionFunctor k (n - 1) false F')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    (hC : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ (true = true → 𝔞.HasMaximalLogOrder f DW))
    (hsupp : 𝔞.logSupport f DW = ∅) (𝔡 : MaximalContactDatum sB DB f DW 𝔞) :
    let p : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W := Limits.Sigma.desc fun α ↦ (𝔡.U α).ι
    let D := (DW.comap p).radical
    let H := (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker
    let Ct : MarkedIdeal H.subscheme :=
      ⟨(coefficientIdeal (p ≫ f) D (homogenization (p ≫ f) D ⟨𝔞.I.comap p, 𝔞.m⟩)).I.comap
        H.subschemeι, 𝔞.m.factorial⟩
    ∃ h : IsLogSmoothOver sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical,
      F' sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical Ct =
        some ⟨0, H.subscheme, H.subschemeι ≫ p ≫ f, (D.comap H.subschemeι).radical,
          ModObj.instTensorUnit _, Fin.elim0, ⟨(.nil h, Fin.elim0), .nil h⟩⟩ := by
  intro p D H Ct
  have hcon := coproduct_contact hC.2.1 𝔡
  have hclass := (hcon.2 n hC).2
  exact ⟨hclass.2.1, hF'.1 sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical Ct hclass
    (moc_logSupport_ct hC hsupp 𝔡)⟩

open MarkedIdeal MarkedIdeal.MaximalContactDatum in
/-- (OR0) for the maximal order construction. -/
private theorem moc_or0 (hn : 0 ≤ n)
    (hF' : IsLogOrderReductionFunctor k (n - 1) false F')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    (hC : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ (true = true → 𝔞.HasMaximalLogOrder f DW))
    (hsupp : 𝔞.logSupport f DW = ∅) :
    maximalOrderConstruction k n F' sB DB f DW 𝔞 = some ⟨0, W, f, DW, ModObj.instTensorUnit _,
      Fin.elim0, ⟨(.nil hC.2.1, Fin.elim0), .nil hC.2.1⟩⟩ := by
  obtain ⟨𝔡⟩ := HasMaximalLogOrder.nonempty_maximalContactDatum hC.2.1
    (hC.2.2.2.2 rfl) hC.2.2.2.1
  obtain ⟨hcl0, hv⟩ := moc_val_nil hF' hC hsupp 𝔡
  have hex := maximalOrderConstruction_eq_some_of_maximalContactDatum hn hF'
    ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2 rfl⟩ 𝔡 rfl rfl rfl hv
  have hcov := coproduct_cover hC.2.1 𝔡
  haveI := hcov.2.2.2.1
  haveI := hcov.2.2.2.2.1
  obtain ⟨m, X, fX, DX, act, s, S, l, hl, hMeq, m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, S₁, l₁, h, Z₂, fZ₂,
    DZ₂, actZ₂, t₂, S₂, H', e, φ, hRP, hPF, hLEq⟩ := hex
  cases hPF
  cases S₁ with
  | snoc => exact False.elim hLEq
  | nil hY =>
    have hm := m_eq_n hRP (noTopCentres_of_isLabelling hl)
    subst hm
    cases S
    have hl0 : l = Fin.elim0 := funext fun i ↦ i.elim0
    subst hl0
    exact hMeq

end Aux

/-- A test morphism `g : Y ⟶ W` and an étale surjective cover `p : P ⟶ W` have a common cover `E`
with `E ⟶ Y` étale surjective and `E ⟶ P` a test morphism. -/
private theorem moc_cover_pkg {k : Type u} [Field k]
    {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W}
    (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    {P : Scheme.{u}} (p : P ⟶ W) [Etale p] [Surjective p] :
    ∃ (E : Scheme.{u}) (e₁ : E ⟶ P) (e₂ : E ⟶ Y), Etale e₂ ∧ Surjective e₂ ∧
      e₁ ≫ p = e₂ ≫ g ∧
      IsTestMorphism sB DB (p ≫ f) (DW.comap p).radical sB' DB' (e₂ ≫ fY)
        (DY.comap e₂).radical e₁ := by
  cases hg with
  | of_smooth g =>
    refine ⟨Limits.pullback p g, Limits.pullback.fst p g, Limits.pullback.snd p g, inferInstance,
      inferInstance, Limits.pullback.condition, ?_⟩
    have t := IsTestMorphism.of_smooth (sB := sB) (DB := DB) (f := p ≫ f)
      (DW := (DW.comap p).radical) (Limits.pullback.fst p g)
    have e1 : Limits.pullback.fst p g ≫ p ≫ f = Limits.pullback.snd p g ≫ g ≫ f := by
      rw [← Category.assoc, Limits.pullback.condition, Category.assoc]
    have e2 : (((DW.comap p).radical).comap (Limits.pullback.fst p g)).radical =
        ((DW.comap g).radical.comap (Limits.pullback.snd p g)).radical := by
      rw [moc_radical_comap_radical, moc_radical_comap_radical,
        ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Limits.pullback.condition]
    rw [e1, e2] at t
    exact t
  | of_isNormalizedBaseChange hβ h =>
    exact ⟨Limits.pullback p _, Limits.pullback.fst p _, Limits.pullback.snd p _, inferInstance,
      inferInstance, Limits.pullback.condition,
      IsTestMorphism.of_isNormalizedBaseChange hβ (IsNormalizedBaseChange.pullback_of_smooth h p)⟩

open MarkedIdeal in
/-- Restriction of a maximal contact along a test morphism: the pullback is a maximal contact, the
restriction of the test morphism is a test morphism, the restricted coefficient ideal pulls back,
and the class `𝒞_{n-1}` is preserved. -/
private theorem moc_K {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ}
    {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f₀ : W ⟶ B}
    {D₀ : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {q : Y ⟶ W} {𝔞 : MarkedIdeal W} {H : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f₀ D₀)
    (hH : 𝔞.IsMaximalContact sB DB f₀ D₀ H)
    (hq : IsTestMorphism sB DB f₀ D₀ sB' DB' fY DY q)
    (hB' : IsSNCBase sB' DB') (hY : IsLogSmoothOver sB' DB' fY DY)
    (hdim' : ∀ (y : Y) (c : ToroidalChartOverBase sB' DB' fY DY y),
      (c.relativeLogDimension : ℤ) ≤ n) :
    let qH : (H.comap q).subscheme ⟶ H.subscheme :=
      Scheme.IdealSheafData.subschemeMap (H.comap q) H q (H.le_map_comap q)
    let DH : H.subscheme.IdealSheafData := (D₀.comap H.subschemeι).radical
    let DHY : (H.comap q).subscheme.IdealSheafData := (DY.comap (H.comap q).subschemeι).radical
    let 𝔞Y : MarkedIdeal Y := ⟨𝔞.I.comap q, 𝔞.m⟩
    let 𝔠Y : MarkedIdeal (H.comap q).subscheme :=
      ⟨(coefficientIdeal fY DY (homogenization fY DY 𝔞Y)).I.comap (H.comap q).subschemeι,
        𝔞.m.factorial⟩
    IsMaximalContact sB' DB' fY DY 𝔞Y (H.comap q) ∧
    IsTestMorphism sB DB (H.subschemeι ≫ f₀) DH sB' DB' ((H.comap q).subschemeι ≫ fY) DHY qH ∧
    (IsSNCBase sB' DB' ∧ IsLogSmoothOver sB' DB' ((H.comap q).subschemeι ≫ fY) DHY ∧
      (∀ (y : (H.comap q).subscheme)
        (c : ToroidalChartOverBase sB' DB' ((H.comap q).subschemeι ≫ fY) DHY y),
        (c.relativeLogDimension : ℤ) ≤ n - 1) ∧
      1 ≤ 𝔠Y.m ∧
      (false = true → 𝔠Y.HasMaximalLogOrder ((H.comap q).subschemeι ≫ fY) DHY)) ∧
    𝔠Y.I = ((coefficientIdeal f₀ D₀ (homogenization f₀ D₀ 𝔞)).I.comap H.subschemeι).comap qH := by
  intro qH DH DHY 𝔞Y 𝔠Y
  have hHY : IsMaximalContact sB' DB' fY DY 𝔞Y (H.comap q) := hH.comap hW hq
  have hι : qH ≫ H.subschemeι = (H.comap q).subschemeι ≫ q :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  refine ⟨hHY, ?_, hHY.logOrderReductionClass_coefficientIdeal_comap hB' hY hdim', ?_⟩
  · cases hq with
    | of_smooth q =>
      haveI hqH : Smooth qH := by
        show Smooth (Scheme.IdealSheafData.subschemeMap _ _ _ _)
        rw [← Scheme.IdealSheafData.comapIso_hom_snd]
        infer_instance
      have t := IsTestMorphism.of_smooth (sB := sB) (DB := DB) (f := H.subschemeι ≫ f₀)
        (DW := DH) qH
      have ef : qH ≫ H.subschemeι ≫ f₀ = (H.comap q).subschemeι ≫ q ≫ f₀ := by
        rw [← Category.assoc, hι, Category.assoc]
      have eD : (DH.comap qH).radical = DHY := by
        show ((D₀.comap H.subschemeι).radical.comap qH).radical =
          ((D₀.comap q).radical.comap (H.comap q).subschemeι).radical
        rw [moc_radical_comap_radical, ← Scheme.IdealSheafData.comap_comp, hι,
          Scheme.IdealSheafData.comap_comp, moc_radical_comap_radical]
      rw [ef, eD] at t
      exact t
    | of_isNormalizedBaseChange hβ h =>
      exact IsTestMorphism.of_isNormalizedBaseChange hβ
        (hH.1.isNormalizedBaseChange_comap hW hβ h)
  · have hhom := IsTestMorphism.homogenization_comap hq hW 𝔞
    have hcoef := IsTestMorphism.coefficientIdeal_comap hq hW (homogenization f₀ D₀ 𝔞)
    show (coefficientIdeal fY DY (homogenization fY DY ⟨𝔞.I.comap q, 𝔞.m⟩)).I.comap
      (H.comap q).subschemeι = _
    have hcoef' : (coefficientIdeal fY DY ⟨(homogenization f₀ D₀ 𝔞).I.comap q, 𝔞.m⟩).I =
        (coefficientIdeal f₀ D₀ (homogenization f₀ D₀ 𝔞)).I.comap q := congrArg (·.I) hcoef
    rw [hhom, hcoef']
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hι]

open MarkedIdeal EvIso in
/-- Values of `F'` along a test morphism at the restricted maximal contact. -/
private theorem moc_K_value {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ}
    {F' : FT k} (hF : IsLogOrderReductionFunctor k (n - 1) false F')
    {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f₀ : W ⟶ B}
    {D₀ : W.IdealSheafData} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {q : Y ⟶ W} {𝔞 : MarkedIdeal W} {H : W.IdealSheafData}
    (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f₀ D₀)
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f₀ D₀ w), (c.relativeLogDimension : ℤ) ≤ n)
    (hH : 𝔞.IsMaximalContact sB DB f₀ D₀ H)
    (hq : IsTestMorphism sB DB f₀ D₀ sB' DB' fY DY q)
    (hB' : IsSNCBase sB' DB') (hY : IsLogSmoothOver sB' DB' fY DY)
    (hdim' : ∀ (y : Y) (c : ToroidalChartOverBase sB' DB' fY DY y),
      (c.relativeLogDimension : ℤ) ≤ n)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actX : ModObj (TorK k m).X (Over.mk (fX ≫ sB))} {sX : Fin m → Γ(X, ⊤)}
    {τ : CobordantSequence sB DB (H.subschemeι ≫ f₀) (D₀.comap H.subschemeι).radical m X fX DX
      actX sX}
    {l : Fin m → Label} {hl : τ.IsLabelling l}
    (hτ : F' sB DB (H.subschemeι ≫ f₀) (D₀.comap H.subschemeι).radical
      ⟨(coefficientIdeal f₀ D₀ (homogenization f₀ D₀ 𝔞)).I.comap H.subschemeι, 𝔞.m.factorial⟩ =
      some ⟨m, X, fX, DX, actX, sX, ⟨(τ, l), hl⟩⟩) :
    let qH : (H.comap q).subscheme ⟶ H.subscheme :=
      Scheme.IdealSheafData.subschemeMap (H.comap q) H q (H.le_map_comap q)
    let DHY : (H.comap q).subscheme.IdealSheafData := (DY.comap (H.comap q).subschemeι).radical
    let 𝔞Y : MarkedIdeal Y := ⟨𝔞.I.comap q, 𝔞.m⟩
    let 𝔠Y : MarkedIdeal (H.comap q).subscheme :=
      ⟨(coefficientIdeal fY DY (homogenization fY DY 𝔞Y)).I.comap (H.comap q).subschemeι,
        𝔞.m.factorial⟩
    ∃ (mT : ℕ) (ZT : Scheme.{u}) (fZT : ZT ⟶ B') (DZT : ZT.IdealSheafData)
      (actT : ModObj (TorK k mT).X (Over.mk (fZT ≫ sB')))
      (tT : Fin mT → Γ(ZT, ⊤))
      (T : CobordantSequence sB' DB' ((H.comap q).subschemeι ≫ fY) DHY mT ZT fZT DZT actT tT)
      (lT : Fin mT → Label) (hT : ZT ⟶ X),
      CobordantSequence.IsReducedPullback qH τ l T lT hT ∧
      ∃ (mY : ℕ) (XY : Scheme.{u}) (fXY : XY ⟶ B') (DXY : XY.IdealSheafData)
        (actXY : ModObj (TorK k mY).X (Over.mk (fXY ≫ sB')))
        (sXY : Fin mY → Γ(XY, ⊤))
        (τY : CobordantSequence sB' DB' ((H.comap q).subschemeι ≫ fY) DHY mY XY fXY DXY actXY sXY)
        (lY : Fin mY → Label) (hlY : τY.IsLabelling lY) (ψ : XY ⟶ ZT),
        F' sB' DB' ((H.comap q).subschemeι ≫ fY) DHY 𝔠Y =
            some ⟨mY, XY, fXY, DXY, actXY, sXY, ⟨(τY, lY), hlY⟩⟩ ∧
          EqPay T lT τY lY ψ := by
  intro qH DHY 𝔞Y 𝔠Y
  obtain ⟨hHY, htest, hclassY, hC⟩ := moc_K (n := n) hW hH hq hB' hY hdim'
  have hclass := hH.logOrderReductionClass_coefficientIdeal_comap hB hW hdim
  have h𝔠 : (⟨((coefficientIdeal f₀ D₀ (homogenization f₀ D₀ 𝔞)).I.comap H.subschemeι).comap qH,
      𝔞.m.factorial⟩ : MarkedIdeal (H.comap q).subscheme) = 𝔠Y := by
    show _ = (⟨_, _⟩ : MarkedIdeal _)
    rw [← hC]
  obtain ⟨mT, ZT, fZT, DZT, actT, tT, T, lT, hT, hred, mY, XY, fXY, DXY, actXY, sXY, τY, lY,
      hlY, ψ, hFY, hEq⟩ :=
    hF.2.2.1 sB DB (H.subschemeι ≫ f₀) (D₀.comap H.subschemeι).radical _ hclass sB' DB'
      ((H.comap q).subschemeι ≫ fY) DHY qH htest (by rw [h𝔠]; exact hclassY) τ l hl hτ
  rw [h𝔠] at hFY
  exact ⟨mT, ZT, fZT, DZT, actT, tT, T, lT, hT, hred, mY, XY, fXY, DXY, actXY, sXY, τY, lY,
    hlY, ψ, hFY, hEq⟩

section Aux2

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ}

open MarkedIdeal MarkedIdeal.MaximalContactDatum in
/-- (OR3) for `F'` along a family of étale pieces covering `H̃`. -/
private theorem moc_ne_none_of_cover {F' : EvIso.FT k}
    (hF' : IsLogOrderReductionFunctor k (n - 1) false F')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    (hC : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ (true = true → 𝔞.HasMaximalLogOrder f DW))
    (𝔡 : MaximalContactDatum sB DB f DW 𝔞)
    (r : ℕ) (Y : Fin r → Scheme.{u}) (g : ∀ j, Y j ⟶ W)
    (hsurj : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w) :
    let p : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W := Limits.Sigma.desc fun α ↦ (𝔡.U α).ι
    let D := (DW.comap p).radical
    let H := (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker
    let Ct : MarkedIdeal H.subscheme :=
      ⟨(coefficientIdeal (p ≫ f) D (homogenization (p ≫ f) D ⟨𝔞.I.comap p, 𝔞.m⟩)).I.comap
        H.subschemeι, 𝔞.m.factorial⟩
    (∀ j, ∃ (Z : Scheme.{u}) (qH : Z ⟶ H.subscheme), Etale qH ∧
      (∀ (w : H.subscheme) (y : Y j), (g j).base y = p.base (H.subschemeι.base w) →
        ∃ z, qH.base z = w) ∧
      F' sB DB (qH ≫ H.subschemeι ≫ p ≫ f)
        (((D.comap H.subschemeι).radical).comap qH).radical
        ⟨Ct.I.comap qH, 𝔞.m.factorial⟩ ≠ none) →
    F' sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical Ct ≠ none := by
  intro p D H Ct key
  choose Z qH hEt hsj hval using key
  have hcov := coproduct_cover hC.2.1 𝔡
  have hcon := coproduct_contact hC.2.1 𝔡
  haveI : Etale p := hcov.2.2.2.1
  haveI : Surjective p := hcov.2.2.2.2.1
  have hclass := (hcon.2 n hC).2
  exact hF'.2.2.2 sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical Ct hclass r Z qH hEt
      (fun w ↦ by
        obtain ⟨j, y, hy⟩ := hsurj (p.base (H.subschemeι.base w))
        obtain ⟨z, hz⟩ := hsj j w y hy
        exact ⟨j, z, hz⟩)
      (fun j ↦ logOrderReductionClass_comap_of_etale (n - 1) false hclass (qH j)) hval

open MarkedIdeal MarkedIdeal.MaximalContactDatum in
/-- Non-failure of `F'` at the restricted coefficient ideal of a datum on `Y`, from a value of `F'`
at a datum on `W`, along a test morphism `g : Y ⟶ W`. -/
private theorem moc_A {F' : EvIso.FT k}
    (hF' : IsLogOrderReductionFunctor k (n - 1) false F')
    {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    (hC : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ (true = true → 𝔞.HasMaximalLogOrder f DW))
    (𝔡 : MaximalContactDatum sB DB f DW 𝔞)
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    (hC' : IsSNCBase sB' DB' ∧ IsLogSmoothOver sB' DB' fY DY ∧
      (∀ (y : Y) (c : ToroidalChartOverBase sB' DB' fY DY y), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal Y).m ∧
      (true = true → MarkedIdeal.HasMaximalLogOrder fY DY ⟨𝔞.I.comap g, 𝔞.m⟩))
    (𝔡Y : MaximalContactDatum sB' DB' fY DY ⟨𝔞.I.comap g, 𝔞.m⟩) :
    let p : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W := Limits.Sigma.desc fun α ↦ (𝔡.U α).ι
    let D := (DW.comap p).radical
    let H := (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker
    let Ct : MarkedIdeal H.subscheme :=
      ⟨(coefficientIdeal (p ≫ f) D (homogenization (p ≫ f) D ⟨𝔞.I.comap p, 𝔞.m⟩)).I.comap
        H.subschemeι, 𝔞.m.factorial⟩
    let pY : (∐ fun α ↦ (𝔡Y.U α).toScheme) ⟶ Y := Limits.Sigma.desc fun α ↦ (𝔡Y.U α).ι
    let DY' := (DY.comap pY).radical
    let HY := (Limits.Sigma.map fun α ↦ (𝔡Y.H α).subschemeι).ker
    let CtY : MarkedIdeal HY.subscheme :=
      ⟨(coefficientIdeal (pY ≫ fY) DY'
        (homogenization (pY ≫ fY) DY' ⟨(𝔞.I.comap g).comap pY, 𝔞.m⟩)).I.comap HY.subschemeι,
        𝔞.m.factorial⟩
    F' sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical Ct ≠ none →
    F' sB' DB' (HY.subschemeι ≫ pY ≫ fY) (DY'.comap HY.subschemeι).radical CtY ≠ none := by
  intro p D H Ct pY DY' HY CtY hτ
  have hcov := coproduct_cover hC.2.1 𝔡
  have hcon := coproduct_contact hC.2.1 𝔡
  haveI : Etale p := hcov.2.2.2.1
  haveI : Surjective p := hcov.2.2.2.2.1
  obtain ⟨E, e₁, e₂, hE₂, hS₂, hcomm, htest⟩ := moc_cover_pkg hg p
  haveI := hE₂
  haveI := hS₂
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 hτ
  obtain ⟨m, X, fX, DX, act, s, ⟨⟨τ, l⟩, hl⟩⟩ := σ
  have hW' := (hcon.2 n hC).1
  have hHc := hcon.1
  have hCE := logOrderReductionClass_comap_of_etale n true hC' e₂
  obtain ⟨hHE, -, -, -⟩ := moc_K (n := n) hW'.2.1 hHc htest hCE.1 hCE.2.1 hCE.2.2.1
  obtain ⟨mT, ZT, fZT, DZT, actT, tT, T, lT, hT, hred, mY, XY, fXY, DXY, actXY, sXY, τY, lY,
      hlY, ψ, hFY, hEq⟩ :=
    moc_K_value (n := n) hF' hW'.1 hW'.2.1 hW'.2.2.1 hHc htest hCE.1 hCE.2.1 hCE.2.2.1 hσ
  have h𝔞T : (⟨(𝔞.I.comap g).comap e₂, 𝔞.m⟩ : MarkedIdeal E) =
      ⟨(𝔞.I.comap p).comap e₁, 𝔞.m⟩ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcomm]
  have h₀ := fun h ↦ Option.some_ne_none _ (hFY.symm.trans h)
  have hstep := moc_cover_step hF' hC' 𝔡Y e₂ (fT := e₂ ≫ fY) (DT := (DY.comap e₂).radical)
    rfl rfl h𝔞T hHE h₀
  exact moc_ne_none_of_cover hF' hC' 𝔡Y 1 (fun _ ↦ E) (fun _ ↦ e₂)
    (fun w ↦ by obtain ⟨y, hy⟩ := (Surjective.surj (f := e₂)) w; exact ⟨0, y, hy⟩)
    (fun j ↦ ⟨_, _, hstep⟩)

open MarkedIdeal EvIso in
/-- The comparison step of (OR2): given covers `p : P ⟶ W` and `pY : PY ⟶ Y` with maximal contacts
`H`, `HY` whose values `τ`, `τY` of `F'` are sequences, with `p^*S = i_*τ`, the reduced pullback
`pY^*(g^*S)` is equal to the pushforward of `τY`. Both are pulled back to the common étale cover
`R = E ×_Y PY`, where `E = P ×_W Y`, and compared by `(OR2)` for `F'`, by the pullback of
pushforwards and by independence of the maximal contact. -/
private theorem moc_chain {F' : FT k} (hF' : IsLogOrderReductionFunctor k (n - 1) false F')
    {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    (hC' : IsSNCBase sB' DB' ∧ IsLogSmoothOver sB' DB' fY DY ∧
      (∀ (y : Y) (c : ToroidalChartOverBase sB' DB' fY DY y), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal Y).m ∧
      (true = true → MarkedIdeal.HasMaximalLogOrder fY DY ⟨𝔞.I.comap g, 𝔞.m⟩))
    -- the cover `p : P ⟶ W` with the maximal contact `H`
    {P : Scheme.{u}} (p : P ⟶ W) [Etale p] [Surjective p]
    (hP : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB (p ≫ f) (DW.comap p).radical ∧
      (∀ (w : P) (c : ToroidalChartOverBase sB DB (p ≫ f) (DW.comap p).radical w),
        (c.relativeLogDimension : ℤ) ≤ n))
    {H : P.IdealSheafData}
    (hH : IsMaximalContact sB DB (p ≫ f) (DW.comap p).radical ⟨𝔞.I.comap p, 𝔞.m⟩ H)
    {mτ : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
    {actτ : ModObj (TorK k mτ).X (Over.mk (fXτ ≫ sB))} {sτ : Fin mτ → Γ(Xτ, ⊤)}
    {τ : CobordantSequence sB DB (H.subschemeι ≫ p ≫ f)
      ((DW.comap p).radical.comap H.subschemeι).radical mτ Xτ fXτ DXτ actτ sτ}
    {lτ : Fin mτ → Label} {hτ : τ.IsLabelling lτ}
    (hFeq : F' sB DB (H.subschemeι ≫ p ≫ f) ((DW.comap p).radical.comap H.subschemeι).radical
      ⟨(coefficientIdeal (p ≫ f) (DW.comap p).radical
        (homogenization (p ≫ f) (DW.comap p).radical ⟨𝔞.I.comap p, 𝔞.m⟩)).I.comap H.subschemeι,
        𝔞.m.factorial⟩ = some ⟨mτ, Xτ, fXτ, DXτ, actτ, sτ, ⟨(τ, lτ), hτ⟩⟩)
    -- the labelled sequence `S` with `p^*S = i_*τ`
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k m).X (Over.mk (fX ≫ sB))} {s : Fin m → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW m X fX DX act s} {l : Fin m → Label}
    (hl : S.IsLabelling l)
    {m₁ : ℕ} {Z₁ : Scheme.{u}} {fZ₁ : Z₁ ⟶ B} {DZ₁ : Z₁.IdealSheafData}
    {actZ₁ : ModObj (TorK k m₁).X (Over.mk (fZ₁ ≫ sB))} {t₁ : Fin m₁ → Γ(Z₁, ⊤)}
    {S₁ : CobordantSequence sB DB (p ≫ f) (DW.comap p).radical m₁ Z₁ fZ₁ DZ₁ actZ₁ t₁}
    {l₁ : Fin m₁ → Label} {h₁ : Z₁ ⟶ X}
    (hRP : CobordantSequence.IsReducedPullback p S l S₁ l₁ h₁)
    {Z₂ : Scheme.{u}} {fZ₂ : Z₂ ⟶ B} {DZ₂ : Z₂.IdealSheafData}
    {actZ₂ : ModObj (TorK k mτ).X (Over.mk (fZ₂ ≫ sB))} {t₂ : Fin mτ → Γ(Z₂, ⊤)}
    {S₂ : CobordantSequence sB DB (p ≫ f) (DW.comap p).radical mτ Z₂ fZ₂ DZ₂ actZ₂ t₂}
    {H' : Z₂.IdealSheafData} {e : H'.subscheme ≅ Xτ}
    (hPF : CobordantSequence.IsPushforward H τ S₂ H' e)
    {φ : Z₂ ⟶ Z₁} (hφ : EqPay S₁ l₁ S₂ lτ φ)
    -- the reduced pullback `T = g^*S`
    {mT : ℕ} {ZT : Scheme.{u}} {fZT : ZT ⟶ B'} {DZT : ZT.IdealSheafData}
    {actT : ModObj (TorK k mT).X (Over.mk (fZT ≫ sB'))} {tT : Fin mT → Γ(ZT, ⊤)}
    {T : CobordantSequence sB' DB' fY DY mT ZT fZT DZT actT tT} {lT : Fin mT → Label}
    {hT : ZT ⟶ X} (hRPT : CobordantSequence.IsReducedPullback g S l T lT hT)
    -- the cover `pY : PY ⟶ Y` with the maximal contact `HY`
    {PY : Scheme.{u}} (pY : PY ⟶ Y) [Etale pY] [Surjective pY]
    (hPY : IsSNCBase sB' DB' ∧ IsLogSmoothOver sB' DB' (pY ≫ fY) (DY.comap pY).radical ∧
      (∀ (w : PY) (c : ToroidalChartOverBase sB' DB' (pY ≫ fY) (DY.comap pY).radical w),
        (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ (⟨(𝔞.I.comap g).comap pY, 𝔞.m⟩ : MarkedIdeal PY).m ∧
      (true = true → MarkedIdeal.HasMaximalLogOrder (pY ≫ fY) (DY.comap pY).radical
        ⟨(𝔞.I.comap g).comap pY, 𝔞.m⟩))
    {HY : PY.IdealSheafData}
    (hHY : IsMaximalContact sB' DB' (pY ≫ fY) (DY.comap pY).radical
      ⟨(𝔞.I.comap g).comap pY, 𝔞.m⟩ HY)
    {mτY : ℕ} {XτY : Scheme.{u}} {fXτY : XτY ⟶ B'} {DXτY : XτY.IdealSheafData}
    {actτY : ModObj (TorK k mτY).X (Over.mk (fXτY ≫ sB'))} {sτY : Fin mτY → Γ(XτY, ⊤)}
    {τY : CobordantSequence sB' DB' (HY.subschemeι ≫ pY ≫ fY)
      ((DY.comap pY).radical.comap HY.subschemeι).radical mτY XτY fXτY DXτY actτY sτY}
    {lτY : Fin mτY → Label} {hτY : τY.IsLabelling lτY}
    (hFeqY : F' sB' DB' (HY.subschemeι ≫ pY ≫ fY)
      ((DY.comap pY).radical.comap HY.subschemeι).radical
      ⟨(coefficientIdeal (pY ≫ fY) (DY.comap pY).radical
        (homogenization (pY ≫ fY) (DY.comap pY).radical
          ⟨(𝔞.I.comap g).comap pY, 𝔞.m⟩)).I.comap HY.subschemeι, 𝔞.m.factorial⟩ =
        some ⟨mτY, XτY, fXτY, DXτY, actτY, sτY, ⟨(τY, lτY), hτY⟩⟩)
    {ZY₂ : Scheme.{u}} {fZY₂ : ZY₂ ⟶ B'} {DZY₂ : ZY₂.IdealSheafData}
    {actZY₂ : ModObj (TorK k mτY).X (Over.mk (fZY₂ ≫ sB'))} {tY₂ : Fin mτY → Γ(ZY₂, ⊤)}
    {SY₂ : CobordantSequence sB' DB' (pY ≫ fY) (DY.comap pY).radical mτY ZY₂ fZY₂ DZY₂ actZY₂ tY₂}
    {HY' : ZY₂.IdealSheafData} {eY : HY'.subscheme ≅ XτY}
    (hPFY : CobordantSequence.IsPushforward HY τY SY₂ HY' eY) :
    ∃ (mT' : ℕ) (ZT' : Scheme.{u}) (fZT' : ZT' ⟶ B') (DZT' : ZT'.IdealSheafData)
      (actT' : ModObj (TorK k mT').X (Over.mk (fZT' ≫ sB'))) (tT' : Fin mT' → Γ(ZT', ⊤))
      (T' : CobordantSequence sB' DB' (pY ≫ fY) (DY.comap pY).radical mT' ZT' fZT' DZT' actT' tT')
      (lT' : Fin mT' → Label) (hT' : ZT' ⟶ ZT),
      CobordantSequence.IsReducedPullback pY T lT T' lT' hT' ∧
      ∃ ψ : ZY₂ ⟶ ZT', EqPay T' lT' SY₂ lτY ψ := by
  obtain ⟨E, e₁, e₂, hE₂, hS₂E, hcomm, htest⟩ := moc_cover_pkg hg p
  haveI := hE₂
  haveI := hS₂E
  have hl₁ : S₁.IsLabelling l₁ := hRP.isLabelling hl
  have hlT : T.IsLabelling lT := hRPT.isLabelling hl
  obtain ⟨mT', ZT', fZT', DZT', actT', tT', T', lT', hT', hRPT'⟩ :=
    exists_rp_cast pY rfl rfl T lT
  obtain ⟨R, r₁, r₂, hr₁, hr₂, hr₂s, hsq⟩ : ∃ (R : Scheme.{u}) (r₁ : R ⟶ E) (r₂ : R ⟶ PY),
      Etale r₁ ∧ Etale r₂ ∧ Surjective r₂ ∧ r₁ ≫ e₂ = r₂ ≫ pY :=
    ⟨_, Limits.pullback.fst e₂ pY, Limits.pullback.snd e₂ pY, inferInstance, inferInstance,
      inferInstance, Limits.pullback.condition⟩
  haveI := hr₁
  haveI := hr₂
  haveI := hr₂s
  have hf₁ : r₁ ≫ e₂ ≫ fY = r₂ ≫ pY ≫ fY := by rw [← Category.assoc, hsq, Category.assoc]
  have hD₁ : (((DY.comap e₂).radical).comap r₁).radical =
      ((DY.comap pY).radical.comap r₂).radical := by
    rw [moc_radical_comap_radical, moc_radical_comap_radical, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, hsq]
  have hcomm' : r₂ ≫ pY ≫ g = r₁ ≫ e₁ ≫ p := by
    rw [hcomm, ← Category.assoc r₁ e₂ g, hsq, Category.assoc]
  obtain ⟨mQT, ZQT, fZQT, DZQT, actQT, tQT, QT, lQT, hQT, hRPQT⟩ :=
    exists_rp_cast r₂ rfl rfl T' lT'
  obtain ⟨mN, ZN, fZN, DZN, actN, tN, N₁, lN₁, hN, hRPN⟩ := exists_rp_of_test htest hl₁
  obtain ⟨mQN, ZQN, fZQN, DZQN, actQN, tQN, QN, lQN, hQN, hRPQN⟩ :=
    exists_rp_cast r₁ hf₁ hD₁ N₁ lN₁
  have c1 := CobordantSequence.IsReducedPullback.comp
    (CobordantSequence.IsReducedPullback.comp hRPT hRPT') hRPQT
  have c2 := CobordantSequence.IsReducedPullback.comp
    (CobordantSequence.IsReducedPullback.comp hRP hRPN) hRPQN
  rw [hcomm'] at c1
  obtain ⟨ψ₁, -, hψ₁, -⟩ := rpEq _ c1 (EqPay.refl S l) c2
  -- the class of `E`
  have hCE := logOrderReductionClass_comap_of_etale n true hC' e₂
  obtain ⟨hHE, htestH, -, -⟩ := moc_K (n := n) hP.2.1 hH htest hCE.1 hCE.2.1 hCE.2.2.1
  obtain ⟨mTE, ZTE, fZTE, DZTE, actTE, tTE, TE, lTE, hTE, hredE, mτE, XτE, fXτE, DXτE, actτE, sτE,
      τE, lτE, hlτE, ψE, hFE, hEqE⟩ :=
    moc_K_value (n := n) hF' hP.1 hP.2.1 hP.2.2 hH htest hCE.1 hCE.2.1 hCE.2.2.1 hFeq
  have hlTE : TE.IsLabelling lTE := hredE.isLabelling hτ
  obtain ⟨Za, fZa, DZa, actZa, sZa, S₁', hh', Zb, fZb, DZb, actZb, sZb, S₂'', H'', e'', φ', hRP',
      hPF', hLEq'⟩ :=
    CobordantSequence.IsPushforward.exists_isReducedPullback_isPushforward hH.1 htest hPF lτ hτ
      hredE
  obtain ⟨ψ₂, -, hψ₂, -⟩ := rpEq e₁ hRPN hφ hRP'
  obtain ⟨YE, fYE, DYE, actYE, sYE, SE, HE, eE, hPFE, -⟩ :=
    CobordantSequence.exists_isPushforward hCE.2.1 hHE.1 τE
  obtain ⟨φ₃, hφ₃, -⟩ := CobordantSequence.IsPushforward.exists_equalThrough hHE.1 hEqE hPF' hPFE
  have hEqN := EqPay.trans N₁ hψ₂ (EqPay.trans S₁' hLEq' hφ₃)
  obtain ⟨mA₁, ZA₁, fZA₁, DZA₁, actA₁, tA₁, A₁, lA₁, hA₁, hRPA₁⟩ :=
    exists_rp_cast r₁ hf₁ hD₁ SE lτE
  obtain ⟨ψ₃, -, hψ₃, -⟩ := rpEq r₁ hRPQN hEqN hRPA₁
  obtain ⟨mA₂, ZA₂, fZA₂, DZA₂, actA₂, tA₂, A₂, lA₂, hA₂, hRPA₂⟩ :=
    exists_rp_cast r₂ rfl rfl SY₂ lτY
  have h𝔞T : (⟨(𝔞.I.comap g).comap e₂, 𝔞.m⟩ : MarkedIdeal E) =
      ⟨(𝔞.I.comap p).comap e₁, 𝔞.m⟩ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcomm]
  have h𝔞₁ : IsSNCBase sB' DB' ∧ IsLogSmoothOver sB' DB' (e₂ ≫ fY) (DY.comap e₂).radical ∧
      (∀ (w : E) (c : ToroidalChartOverBase sB' DB' (e₂ ≫ fY) (DY.comap e₂).radical w),
        (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ (⟨(𝔞.I.comap p).comap e₁, 𝔞.m⟩ : MarkedIdeal E).m ∧
      MarkedIdeal.HasMaximalLogOrder (e₂ ≫ fY) (DY.comap e₂).radical
        ⟨(𝔞.I.comap p).comap e₁, 𝔞.m⟩ := by
    rw [← h𝔞T]
    exact ⟨hCE.1, hCE.2.1, hCE.2.2.1, hCE.2.2.2.1, hCE.2.2.2.2 rfl⟩
  have hI : ((𝔞.I.comap p).comap e₁).comap r₁ = ((𝔞.I.comap g).comap pY).comap r₂ := by
    simp only [← Scheme.IdealSheafData.comap_comp]
    rw [hcomm']
  obtain ⟨ψ₄, hψ₄⟩ := MarkedIdeal.exists_equalThrough_of_etale_of_isMaximalContact n hF' h𝔞₁ hHE
    ⟨hPY.1, hPY.2.1, hPY.2.2.1, hPY.2.2.2.1, hPY.2.2.2.2 rfl⟩ hHY hFE hFeqY hPFE hPFY r₁ r₂ hf₁
    rfl hD₁ rfl rfl hI hRPA₁ hRPA₂
  have hQA := EqPay.trans QT (EqPay.trans QT hψ₁ hψ₃) hψ₄
  have hlT' : T'.IsLabelling lT' := hRPT'.isLabelling hlT
  have hlSY₂ : SY₂.IsLabelling lτY := hPFY.isLabelling hτY
  obtain ⟨ψ', hψ', -⟩ :=
    CobordantSequence.IsReducedPullback.exists_equalThrough_of_smooth_of_surjective r₂ rfl rfl
      hlT' hlSY₂ hRPQT hRPA₂ hQA
  exact ⟨mT', ZT', fZT', DZT', actT', tT', T', lT', hT', hRPT', ψ', hψ'⟩

open MarkedIdeal MarkedIdeal.MaximalContactDatum EvIso in
/-- (OR2) for the maximal order construction. -/
private theorem moc_or2 {F' : FT k} (hn : 0 ≤ n)
    (hF' : IsLogOrderReductionFunctor k (n - 1) false F')
    {B W B' Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    (hC : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ (true = true → 𝔞.HasMaximalLogOrder f DW))
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    (hC' : IsSNCBase sB' DB' ∧ IsLogSmoothOver sB' DB' fY DY ∧
      (∀ (y : Y) (c : ToroidalChartOverBase sB' DB' fY DY y), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal Y).m ∧
      (true = true → MarkedIdeal.HasMaximalLogOrder fY DY ⟨𝔞.I.comap g, 𝔞.m⟩))
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k m).X (Over.mk (fX ≫ sB))} {s : Fin m → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW m X fX DX act s} {l : Fin m → Label}
    {hl : S.IsLabelling l}
    (h : maximalOrderConstruction k n F' sB DB f DW 𝔞 = some ⟨m, X, fX, DX, act, s, ⟨(S, l), hl⟩⟩) :
    ∃ (mT : ℕ) (ZT : Scheme.{u}) (fZT : ZT ⟶ B') (DZT : ZT.IdealSheafData)
      (actT : ModObj (TorK k mT).X (Over.mk (fZT ≫ sB'))) (tT : Fin mT → Γ(ZT, ⊤))
      (T : CobordantSequence sB' DB' fY DY mT ZT fZT DZT actT tT) (lT : Fin mT → Label)
      (hT : ZT ⟶ X),
      CobordantSequence.IsReducedPullback g S l T lT hT ∧
      ∃ (m' : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B') (DZ : Z.IdealSheafData)
        (actZ : ModObj (TorK k m').X (Over.mk (fZ ≫ sB'))) (t : Fin m' → Γ(Z, ⊤))
        (S' : CobordantSequence sB' DB' fY DY m' Z fZ DZ actZ t)
        (l' : Fin m' → Label) (hl' : S'.IsLabelling l') (ψ : Z ⟶ ZT),
        maximalOrderConstruction k n F' sB' DB' fY DY ⟨𝔞.I.comap g, 𝔞.m⟩ =
          some ⟨m', Z, fZ, DZ, actZ, t, ⟨(S', l'), hl'⟩⟩ ∧
        EqPay T lT S' l' ψ := by
  unfold maximalOrderConstruction at h
  dsimp only at h
  obtain ⟨-, hB, hQ⟩ := moc_dite_choose h
  obtain ⟨𝔡⟩ := HasMaximalLogOrder.nonempty_maximalContactDatum hC.2.1
    (hC.2.2.2.2 rfl) hC.2.2.2.1
  obtain ⟨𝔡Y⟩ := HasMaximalLogOrder.nonempty_maximalContactDatum hC'.2.1
    (hC'.2.2.2.2 rfl) hC'.2.2.2.1
  obtain ⟨-, hne⟩ := hB 𝔡
  have hneY := moc_A hF' hC 𝔡 hg hC' 𝔡Y hne
  obtain ⟨⟨m', Xτ, fXτ, DXτ, actτ, sτ, ⟨⟨τ, lτ⟩, hτ⟩⟩, hFeq⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨⟨mY, XτY, fXτY, DXτY, actτY, sτY, ⟨⟨τY, lτY⟩, hτY⟩⟩, hFeqY⟩ :=
    Option.ne_none_iff_exists'.1 hneY
  obtain ⟨m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, S₁, l₁, h₁, Z₂, fZ₂, DZ₂, actZ₂, t₂, S₂, H', e, hRP, hPF,
    φ, hφ⟩ := hQ.1 𝔡 τ lτ hτ hFeq
  obtain ⟨mS, XS, fXS, DXS, actS, sS, S', l', hl', hMeq, mY₁, ZY₁, fZY₁, DZY₁, actZY₁, tY₁, SY₁,
    lY₁, hY₁, ZY₂, fZY₂, DZY₂, actZY₂, tY₂, SY₂, HY', eY, φY, hRPY, hPFY, hφY⟩ :=
    maximalOrderConstruction_eq_some_of_maximalContactDatum hn hF'
      ⟨hC'.1, hC'.2.1, hC'.2.2.1, hC'.2.2.2.1, hC'.2.2.2.2 rfl⟩ 𝔡Y rfl rfl rfl hFeqY
  obtain ⟨mT, ZT, fZT, DZT, actT, tT, T, lT, hT, hRPT⟩ := exists_rp_of_test hg hl
  clear h hB hne hneY
  have hcov := coproduct_cover hC.2.1 𝔡
  have hcon := coproduct_contact hC.2.1 𝔡
  have hcovY := coproduct_cover hC'.2.1 𝔡Y
  have hconY := coproduct_contact hC'.2.1 𝔡Y
  haveI : Etale (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W) :=
    hcov.2.2.2.1
  haveI : Surjective (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W) :=
    hcov.2.2.2.2.1
  haveI : Etale (Limits.Sigma.desc fun α ↦ (𝔡Y.U α).ι : (∐ fun α ↦ (𝔡Y.U α).toScheme) ⟶ Y) :=
    hcovY.2.2.2.1
  haveI : Surjective
      (Limits.Sigma.desc fun α ↦ (𝔡Y.U α).ι : (∐ fun α ↦ (𝔡Y.U α).toScheme) ⟶ Y) :=
    hcovY.2.2.2.2.1
  have hW' := (hcon.2 n hC).1
  have hW'' := (hconY.2 n hC').1
  obtain ⟨mT', ZT', fZT', DZT', actT', tT', T', lT', hT', hRPT', ψ', hψ'⟩ :=
    moc_chain (n := n) hF' hg hC' (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι)
      ⟨hW'.1, hW'.2.1, hW'.2.2.1⟩ hcon.1 hFeq hl hRP hPF hφ hRPT
      (Limits.Sigma.desc fun α ↦ (𝔡Y.U α).ι) hW'' hconY.1 hFeqY hPFY
  have hlT : T.IsLabelling lT := hRPT.isLabelling hl
  obtain ⟨φf, hφf⟩ := CobordantSequence.IsReducedPullback.exists_equalThrough_of_isPushforward
    (Limits.Sigma.desc fun α ↦ (𝔡Y.U α).ι) rfl rfl hconY.1.1 hτY hPFY hPFY hl' hlT hRPY hRPT'
    hφY hψ'
  haveI : IsIso φf := EqPay.isIso S' T hφf
  exact ⟨mT, ZT, fZT, DZT, actT, tT, T, lT, hT, hRPT, mS, XS, fXS, DXS, actS, sS, S', l', hl',
    inv φf, hMeq, EqvVal.EqPay_symm S' hφf⟩

end Aux2

/-- **The maximal order case.** If `n ≥ 0` and `F'` is an order reduction functor in relative
logarithmic dimension `≤ n - 1` (on `𝒞_{n-1}`), then the maximal order construction `𝓜(F')` is
an order reduction functor on `𝒞_n^max`. -/
@[mmp "prop_tzn1_al_maximal_order_case"]
public theorem IsLogOrderReductionFunctor.maximalOrderConstruction {k : Type u} [Field k]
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
    (hF' : IsLogOrderReductionFunctor k (n - 1) false F') :
    IsLogOrderReductionFunctor k n true (MMP.maximalOrderConstruction k n F') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B W sB DB f DW 𝔞 h𝔞 hsupp
    exact moc_or0 hn hF' h𝔞 hsupp
  · intro B W sB DB f DW 𝔞 h𝔞 m X fX DX act s S l hl h
    exact moc_or1 hF' 𝔞 h𝔞 S l hl h
  · intro B W sB DB f DW 𝔞 h𝔞 B' Y sB' DB' fY DY g hg hC' m X fX DX act s S l hl h
    exact moc_or2 hn hF' h𝔞 hg hC' h
  · intro B W sB DB f DW 𝔞 h𝔞 r Y g hg hsurj hCj hne
    exact moc_or3 hn hF' h𝔞 r Y g hg hsurj hne

end MMP

end
