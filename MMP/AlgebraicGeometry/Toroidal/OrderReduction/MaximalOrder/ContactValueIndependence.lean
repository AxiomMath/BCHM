module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.CoproductContact
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.CoproductCover
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.CoefficientEtalePullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.ValuePushforwardEtale
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.Failure

/-!
# Order reduction on maximal contact hypersurfaces does not depend on the maximal contact datum

Let `n` be an integer and let `𝓕'` be an order reduction functor in relative logarithmic dimension
`≤ n - 1` (`MMP.IsLogOrderReductionFunctor`) over a field of characteristic zero, whose value at a
triple is either `none` or a sequence: a labelled cobordant sequence (`MMP.CobordantSequence`).
Write `𝒞_n^max` for the class of triples `(W, ℐ, a)` of a scheme `W`, an ideal sheaf `ℐ` on `W` and
a natural number `a`, with `W` and its boundary `D_W` log smooth along `f : W ⟶ B` over an SNC base
`B`, of relative logarithmic dimension `≤ n`, with `1 ≤ a` and `(ℐ, a)` of maximal logarithmic
order, and `𝒞_{n-1}` for the class of such triples of relative logarithmic dimension `≤ n - 1`,
with `1 ≤ a` but no condition on the order. Let `(W, ℐ, a) ∈ 𝒞_n^max`. For a maximal contact datum
`𝔡 = (U_α, H_α)` of `(ℐ, a)` (`MMP.MarkedIdeal.MaximalContactDatum`), consisting of an open cover
`U_α` of `W` and hypersurfaces `H_α ⊆ U_α` of maximal contact, let `p_𝔡 : W̃_𝔡 = ∐ U_α ⟶ W`,
`H̃_𝔡 = ∐ H_α ⊆ W̃_𝔡`, and let `𝒞̃_𝔡 = 𝒞(𝒳_𝔡, a) 𝒪_{H̃_𝔡}` be the restriction to `H̃_𝔡` of the
coefficient ideal of the ideal `𝒳_𝔡` of the homogenization `ℋ(p_𝔡^*ℐ, a)`. If
`𝓕'(H̃_{𝔡₀}, 𝒞̃_{𝔡₀}, a!)` is a sequence for one datum `𝔡₀`, then for every datum `𝔡` the triple
`(H̃_𝔡, 𝒞̃_𝔡, a!)` lies in `𝒞_{n-1}` and `𝓕'(H̃_𝔡, 𝒞̃_𝔡, a!)` is a sequence.

The membership in `𝒞_{n-1}` is `MMP.MarkedIdeal.MaximalContactDatum.coproduct_contact`. For
`𝓕'(H̃_𝔡, 𝒞̃_𝔡, a!)` one passes to the fibre product `Y'` of `p_{𝔡₀}` and `p_𝔡`; the preimages
of `H̃_{𝔡₀}` and `H̃_𝔡` are maximal contacts on `Y'`, so the value of `𝓕'` along the preimage
of `H̃_𝔡` is a sequence because the value along the preimage of `H̃_{𝔡₀}` is, and this descends
along the surjective étale projection `Y' ⟶ W̃_𝔡`.

## Main results

* `MMP.MarkedIdeal.MaximalContactDatum.coproduct_class_and_value_ne_none`: for every maximal
  contact datum `𝔡`, the triple `(H̃_𝔡, 𝒞̃_𝔡, a!)` lies in `𝒞_{n-1}` and `𝓕'(H̃_𝔡, 𝒞̃_𝔡, a!)` is a
  sequence, provided `𝓕'(H̃_{𝔡₀}, 𝒞̃_{𝔡₀}, a!)` is a sequence for some maximal contact datum `𝔡₀`.

## Implementation notes

* `p_𝔡 = Limits.Sigma.desc fun α ↦ (𝔡.U α).ι`, the boundary of `W̃_𝔡` is `(D_W.comap p_𝔡).radical`,
  the ideal of `H̃_𝔡` is `(Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker`, and `𝒞̃_𝔡` is the
  marked ideal `⟨𝒞.I.comap H̃_𝔡.subschemeι, a!⟩`, where `𝒞` is the coefficient ideal of the
  homogenization of `⟨ℐ.comap p_𝔡, a⟩` relative to `p_𝔡 ≫ f` and the boundary of `W̃_𝔡`.
* Membership in `𝒞_n^max` and in `𝒞_{n-1}` is stated as the explicit conjunction of conditions
  (SNC base, log smoothness, bounded relative logarithmic dimension, `1 ≤ a` and, for
  `𝒞_n^max`, maximal logarithmic order), and "a sequence" is a value different from `none`.
* Abramovich–Temkin–Włodarczyk work over `ℂ`; only characteristic zero of the base field is
  assumed, and no hypothesis `n ≥ 0` is imposed.
* No finiteness of `W` is assumed: data have arbitrary index sets, so `Y'` need not be
  noetherian, and `MMP.MarkedIdeal.restrictedCoefficient_ne_none_of_isMaximalContact` needs no
  quasi-compactness of the support.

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

namespace MarkedIdeal

namespace MaximalContactDatum

/-- The reduced preimage of the reduction of an ideal sheaf is the reduced preimage of the ideal
sheaf itself. -/
private theorem radical_comap_radical_c1 {X Y : Scheme.{u}} (J : Y.IdealSheafData) (g : X ⟶ Y) :
    (J.radical.comap g).radical = (J.comap g).radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, ← Scheme.IdealSheafData.vanishingIdeal_support
    (I := J.comap g), Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap,
    Scheme.IdealSheafData.support_radical]

/-- Let `F'` be an order reduction functor in relative logarithmic dimension `≤ n - 1` over a
field of characteristic zero, and `(W, 𝔞) ∈ 𝒞_n^max`. For a maximal contact datum `𝔡` of
`𝔞 = (ℐ, a)` let `p : W̃ = ∐ U_α ⟶ W`, `D_{W̃} = p⁻¹(D_W)_red`, `H̃ = ∐ H_α ⊆ W̃` and
`𝒞̃ = 𝒞(ℋ(p^*ℐ, a)) 𝒪_{H̃}`. If the value of `F'` at `(H̃, 𝒞̃, a!)` is a sequence for one datum
`𝔡₀`, then for every datum `𝔡` the triple `(H̃, 𝒞̃, a!)` lies in `𝒞_{n-1}` and the value of `F'`
at it is a sequence. -/
@[mmp "lem_tzn1_al_maximal_order_value_clause_one"]
public theorem coproduct_class_and_value_ne_none {k : Type u} [Field k] [CharZero k] {n : ℤ}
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
    -- `(W, ℐ, a) ∈ 𝒞_n^max`
    (h𝔞 : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ (true = true → 𝔞.HasMaximalLogOrder f DW))
    -- the value at the datum `𝔡₀` is a sequence
    (𝔡₀ : MaximalContactDatum sB DB f DW 𝔞)
    (h₀ :
      let p : (∐ fun α ↦ (𝔡₀.U α).toScheme) ⟶ W := Limits.Sigma.desc fun α ↦ (𝔡₀.U α).ι
      let D := (DW.comap p).radical
      let H := (Limits.Sigma.map fun α ↦ (𝔡₀.H α).subschemeι).ker
      F' sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical
        ⟨(coefficientIdeal (p ≫ f) D (homogenization (p ≫ f) D ⟨𝔞.I.comap p, 𝔞.m⟩)).I.comap
          H.subschemeι, 𝔞.m.factorial⟩ ≠ none)
    (𝔡 : MaximalContactDatum sB DB f DW 𝔞) :
    let p : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W := Limits.Sigma.desc fun α ↦ (𝔡.U α).ι
    let D := (DW.comap p).radical
    let H := (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker
    let Ct : MarkedIdeal H.subscheme :=
      ⟨(coefficientIdeal (p ≫ f) D (homogenization (p ≫ f) D ⟨𝔞.I.comap p, 𝔞.m⟩)).I.comap
        H.subschemeι, 𝔞.m.factorial⟩
    -- `(H̃, 𝒞̃, a!) ∈ 𝒞_{n-1}`
    (IsSNCBase sB DB ∧ IsLogSmoothOver sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical ∧
      (∀ (h : H.subscheme)
        (c : ToroidalChartOverBase sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical h),
        (c.relativeLogDimension : ℤ) ≤ n - 1) ∧
      1 ≤ Ct.m ∧
      (false = true → Ct.HasMaximalLogOrder (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical)) ∧
    -- `F'(H̃, 𝒞̃, a!)` is a sequence
    F' sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical Ct ≠ none := by
  intro p D H Ct
  have hW := h𝔞.2.1
  let p₀ : (∐ fun α ↦ (𝔡₀.U α).toScheme) ⟶ W := Limits.Sigma.desc fun α ↦ (𝔡₀.U α).ι
  let D₀ := (DW.comap p₀).radical
  let H₀ := (Limits.Sigma.map fun α ↦ (𝔡₀.H α).subschemeι).ker
  have hcov₀ := coproduct_cover hW 𝔡₀
  have hcov := coproduct_cover hW 𝔡
  haveI : Etale p₀ := hcov₀.2.2.2.1
  haveI : Surjective p₀ := hcov₀.2.2.2.2.1
  haveI : Etale p := hcov.2.2.2.1
  have hc₀ := coproduct_contact hW 𝔡₀
  have hc := coproduct_contact hW 𝔡
  have hH₀ : IsMaximalContact sB DB (p₀ ≫ f) D₀ ⟨𝔞.I.comap p₀, 𝔞.m⟩ H₀ := hc₀.1
  have hHc : IsMaximalContact sB DB (p ≫ f) D ⟨𝔞.I.comap p, 𝔞.m⟩ H := hc.1
  have hcl := hc.2 n h𝔞
  have hclass : IsSNCBase sB DB ∧
      IsLogSmoothOver sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical ∧
      (∀ (h : H.subscheme)
        (c : ToroidalChartOverBase sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical h),
        (c.relativeLogDimension : ℤ) ≤ n - 1) ∧
      1 ≤ Ct.m ∧
      (false = true →
        Ct.HasMaximalLogOrder (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical) := hcl.2
  refine ⟨hclass, ?_⟩
  have hcl₀ : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB (p₀ ≫ f) D₀ ∧
      (∀ (y : (∐ fun α ↦ (𝔡₀.U α).toScheme : Scheme.{u}))
        (c : ToroidalChartOverBase sB DB (p₀ ≫ f) D₀ y), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ (⟨𝔞.I.comap p₀, 𝔞.m⟩ : MarkedIdeal _).m ∧
      HasMaximalLogOrder (p₀ ≫ f) D₀ ⟨𝔞.I.comap p₀, 𝔞.m⟩ := by
    obtain ⟨a, b, c, d, e⟩ := (hc₀.2 n h𝔞).1
    exact ⟨a, b, c, d, e rfl⟩
  have hclW : IsLogSmoothOver sB DB (p ≫ f) D := hcl.1.2.1
  let q₀ := Limits.pullback.fst p₀ p
  let q := Limits.pullback.snd p₀ p
  haveI : Etale q₀ := by dsimp [q₀]; infer_instance
  haveI : Etale q := by dsimp [q]; infer_instance
  haveI : Surjective q := by dsimp [q]; infer_instance
  have hcond : q₀ ≫ p₀ = q ≫ p := Limits.pullback.condition
  have e1 : q ≫ p ≫ f = q₀ ≫ p₀ ≫ f := by
    rw [← Category.assoc, ← hcond, Category.assoc]
  have e2 : (D.comap q).radical = (D₀.comap q₀).radical := by
    show ((DW.comap p).radical.comap q).radical = ((DW.comap p₀).radical.comap q₀).radical
    rw [radical_comap_radical_c1, radical_comap_radical_c1, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, hcond]
  have e3 : (𝔞.I.comap p).comap q = (𝔞.I.comap p₀).comap q₀ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcond]
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 h₀
  obtain ⟨m, X, fX, DX, act, s, ⟨⟨τ, l⟩, hl⟩⟩ := σ
  obtain ⟨hY, -, -, -, -, -, -, -, -, -, -, -,
      ⟨mY, XY, fXY, DXY, actXY, sXY, τY, lY, hlY, -, hFY, -⟩, -⟩ :=
    hH₀.exists_value_isReducedPullback_isPushforward_of_etale hF hcl₀ hσ q₀
  have h1 := fun h ↦ Option.some_ne_none _ (hFY.symm.trans h)
  have hH₁ := (hH₀.coefficientIdeal_comap_subschemeMap_of_etale hcl₀.2.1 q₀).1
  obtain ⟨hHq, hEtqH, hsurjqH, ef, eD, -, hC⟩ :=
    hHc.coefficientIdeal_comap_subschemeMap_of_etale hclW q
  have hH₂ : IsMaximalContact sB DB (q₀ ≫ p₀ ≫ f) (D₀.comap q₀).radical
      ⟨(𝔞.I.comap p₀).comap q₀, 𝔞.m⟩ (H.comap q) := by
    rw [← e1, ← e2, ← e3]; exact hHq
  have hfail := restrictedCoefficient_ne_none_of_isMaximalContact hF hY.1 hY.2.1 hY.2.2.1
    hY.2.2.2.1 hY.2.2.2.2 hH₁ hH₂ h1
  have hfail' : F' sB DB ((H.comap q).subschemeι ≫ q ≫ p ≫ f)
      ((D.comap q).radical.comap (H.comap q).subschemeι).radical
      ⟨(coefficientIdeal (q ≫ p ≫ f) (D.comap q).radical
        (homogenization (q ≫ p ≫ f) (D.comap q).radical ⟨(𝔞.I.comap p).comap q, 𝔞.m⟩)).I.comap
          (H.comap q).subschemeι, 𝔞.m.factorial⟩ ≠ none := by
    rw [e1, e2, e3]; exact hfail
  have hfin : F' sB DB
      (Scheme.IdealSheafData.subschemeMap (H.comap q) H q (H.le_map_comap q) ≫
        H.subschemeι ≫ p ≫ f)
      ((D.comap H.subschemeι).radical.comap
        (Scheme.IdealSheafData.subschemeMap (H.comap q) H q (H.le_map_comap q))).radical
      ⟨((coefficientIdeal (p ≫ f) D (homogenization (p ≫ f) D ⟨𝔞.I.comap p, 𝔞.m⟩)).I.comap
          H.subschemeι).comap
          (Scheme.IdealSheafData.subschemeMap (H.comap q) H q (H.le_map_comap q)),
        𝔞.m.factorial⟩ ≠ none := by
    rw [ef, eD, ← hC]; exact hfail'
  haveI := hEtqH
  exact hF.2.2.2 sB DB (H.subschemeι ≫ p ≫ f) (D.comap H.subschemeι).radical Ct hclass 1
    (fun _ ↦ (H.comap q).subscheme)
    (fun _ ↦ Scheme.IdealSheafData.subschemeMap (H.comap q) H q (H.le_map_comap q))
    (fun _ ↦ hEtqH) (fun w ↦ ⟨0, (hsurjqH inferInstance).surj w⟩)
    (fun _ ↦ logOrderReductionClass_comap_of_etale (n - 1) false hclass _) (fun _ ↦ hfin)

end MaximalContactDatum

end MarkedIdeal

end MMP

end
