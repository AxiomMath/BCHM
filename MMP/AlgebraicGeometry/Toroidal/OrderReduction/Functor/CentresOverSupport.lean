module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Support
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.EqualThrough
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderUpperSemicontinuous
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
# The centres of a value of an order reduction functor lie over the support

Let `𝓕` be an order reduction functor on the class `𝒞 = 𝒞_n` or `𝒞_n^max`
(`IsLogOrderReductionFunctor`), and let `(W, ℐ, a) ∈ 𝒞` be such that
`𝓕(W, ℐ, a) = σ = (W_i, T_i, K_i^{1/d_i}, λ_i)` is a labelled cobordant sequence. Write
`π_i : W_i ⟶ W` for the composite of the blow-ups `σ_1 ∘ ⋯ ∘ σ_i`. Then every centre lies over the
support of the marked ideal: `π_i(V(K_i)) ⊆ supp(ℐ, a)` (`MarkedIdeal.logSupport`) for every `i`.

Over the open complement `U` of `supp(ℐ, a)` the value of `𝓕` is the empty sequence, by condition
(OR0) of `IsLogOrderReductionFunctor`, and it is the reduced pullback of `σ` along the open
immersion `U ⟶ W`, by condition (OR2), so every step of `σ` is deleted over `U`.

## Main results

* `IsLogOrderReductionFunctor.image_support_subset_logSupport`: the centres of a value of an order
  reduction functor lie over the support of the marked ideal.

## Implementation notes

* A cobordant sequence is an inductive family (`CobordantSequence`), so the family of conditions
  `π_i(V(K_i)) ⊆ supp(ℐ, a)`, `0 ≤ i < m`, is computed by recursion on the sequence, together with
  the composites `π_i`: the sequence of length `0` gives `π_0 = 𝟙_W` and no condition; extending a
  sequence ending at `W_i` by the blow-up `σ_{i+1} : W_{i+1} ⟶ W_i` along `K_i^{1/d_i}` gives
  `π_{i+1} = π_i ∘ σ_{i+1}` and adds the condition `π_i(V(K_i)) ⊆ supp(ℐ, a)`. The composite is the
  one of `CobordantSequence.exists_pullback_of_smooth`.
* `V(K_i)` is the support `Scheme.IdealSheafData.support` of the ideal sheaf `K_i`.
* The membership `(W, ℐ, a) ∈ 𝒞` is spelled out as the five conditions of the class in
  `IsLogOrderReductionFunctor`. The field `k` has characteristic zero (Abramovich, Temkin and
  Włodarczyk work over `k = ℂ`); this is used to pull supports back along test morphisms.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Limits

universe u

namespace MMP

private theorem rec_fst_eq {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (L : Set W)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ (X ⟶ W) × Prop)
      (fun _ ↦ (𝟙 W, True))
      (fun {_ _ _ _ _ _} _ K _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
        (σ ≫ ih.1, ih.2 ∧ ih.1.base '' (K.support : Set _) ⊆ L)) S).1 =
    CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S := by
  induction S with
  | nil => rfl
  | snoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    show _ ≫ _ = _ ≫ _
    rw [ih]

private theorem comap_comap_top {X Z P : Scheme.{u}} {K : X.IdealSheafData} {h : Z ⟶ X}
    (hK : K.comap h = ⊤) (φ : P ⟶ Z) : (K.comap h).comap φ = ⊤ := by
  rw [hK, Scheme.IdealSheafData.comap_top]

private theorem support_pullback_aux {X Y W P : Scheme.{u}} (π : X ⟶ W) (g : Y ⟶ W)
    {K : X.IdealSheafData} (α : P ≅ pullback π g)
    (h1 : (K.comap (pullback.fst π g)).comap α.hom = ⊤) (x : X) (y : Y)
    (hxK : x ∈ K.support) (hy : π x = g y) : False := by
  obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hy
  have h2 : α.inv.base z ∈ ((K.comap (pullback.fst π g)).comap α.hom).support := by
    rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    show (pullback.fst π g).base (α.hom.base (α.inv.base z)) ∈ K.support
    have : α.hom.base (α.inv.base z) = z := by
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
    rw [this, hz1]; exact hxK
  rw [h1, Scheme.IdealSheafData.support_top] at h2
  exact h2

/-- If every point of `W ∖ L` is hit by the smooth morphism `g`, and the reduced pullback of `S`
along `g` has length `0`, then every centre of `S` lies over `L`. -/
private theorem centres_aux {k : Type u} [Field k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (g : Y ⟶ W) [Smooth g]
    (L : Set W) (hU : Lᶜ ⊆ Set.range g.base)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X}
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) (hm : m = 0) :
    (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ (X ⟶ W) × Prop)
      (fun _ ↦ (𝟙 W, True))
      (fun {_ _ _ _ _ _} _ K _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
        (σ ≫ ih.1, ih.2 ∧ ih.1.base '' (K.support : Set _) ⊆ L)) S).2 := by
  induction H with
  | nil hW hY => trivial
  | keep => omega
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K
      comap_wsi X' σ s act' icb smul_comp_σ smul_s hX' hact' H comap_eq_top μ h' comp_σ
      appTop_s ih =>
    refine ⟨ih hm, ?_⟩
    rintro _ ⟨x, hxK, rfl⟩
    by_contra hnot
    obtain ⟨y, hy⟩ := hU hnot
    have hP := IsPullback.of_hasPullback
      (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g
    rw [rec_fst_eq] at hnot hy
    obtain ⟨hfZ, e, hme, κ, δ, α, -, -, -, -, -, -, -, -, hKs⟩ :=
      H.exists_iso_pullback_of_smooth _ _ hP
    have h1 := (hKs K comap_K).trans (comap_comap_top comap_eq_top _)
    exact support_pullback_aux _ g α h1 x y hxK hy.symm

/-- For a smooth `g` and a reduced boundary `D`, the pullback `g⁻¹(D)` is again reduced. -/
private theorem radical_comap_eq_self {X Y : Scheme.{u}} (g : Y ⟶ X) [Smooth g]
    (D : X.IdealSheafData) (hD : IsReduced D.subscheme) :
    (D.comap g).radical = D.comap g := by
  have h1 : D = Scheme.IdealSheafData.vanishingIdeal D.support :=
    Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl
  have h2 : D.comap g = Scheme.IdealSheafData.vanishingIdeal
      (⟨g.base ⁻¹' (D.support : Set X), D.support.isClosed.preimage g.continuous⟩ :
        TopologicalSpace.Closeds Y) := by
    conv_lhs => rw [h1]
    exact Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth g _ _ rfl
  rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := D.comap g), Scheme.IdealSheafData.support_comap]
  rw [h2]
  congr 1

/-- A toroidal chart of an étale `Y'`-scheme is a chart of the target. -/
private theorem exists_chart_of_comp_etale {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {Y Y' : Scheme.{u}} {f : Y ⟶ B}
    {D : Y.IdealSheafData} (ρ : Y' ⟶ Y) [Etale ρ] {f' : Y' ⟶ B} (hf : ρ ≫ f = f')
    {D' : Y'.IdealSheafData} (hD : D.comap ρ = D') {y' : Y'} {w : Y} (hw : ρ.base y' = w)
    (c : ToroidalChartOverBase sB DB f' D' y') :
    ∃ c' : ToroidalChartOverBase sB DB f D w,
      c'.relativeLogDimension = c.relativeLogDimension := by
  subst hf hD hw
  haveI := c.etale_φ
  refine ⟨@ToroidalChartOverBase.mk _ _ _ _ sB DB f D (ρ.base y') c.V c.r c.u c.isBaseChart
    c.Q _ _ c.θ c.injective_gp c.not_isAddUnit c.m c.U (c.φ ≫ ρ) inferInstance ?_ ?_ c.ψ
    c.etale_ψ ?_ ?_, rfl⟩
  · obtain ⟨z, hz⟩ := c.mem_range
    exact ⟨z, by simp [hz]⟩
  · rw [Category.assoc]; exact c.range_subset
  · rw [Category.assoc]; exact c.pr_comp_ψ
  · rw [Scheme.IdealSheafData.comap_comp D c.φ ρ]; exact c.comap_eq

/-- **The centres of a value lie over the support.** Let `F` be an order reduction functor on
`𝒞 = 𝒞_n` (resp. `𝒞_n^max`), and let `(W, ℐ, a) ∈ 𝒞`, i.e. `(B, D_B)` is an SNC base, `W` is a log
smooth `B`-scheme all of whose charts have relative logarithmic dimension `≤ n`, `a ≥ 1` (and
`(ℐ, a)` has maximal order if `maxOrder = true`). If `F(W, ℐ, a) = (S, λ)` is a labelled
cobordant sequence `W_m → ⋯ → W_0 = W` with centres `K_i^{1/d_i}`, and `π_i : W_i ⟶ W` is the
composite of its blow-ups, then `π_i(V(K_i)) ⊆ supp(ℐ, a)` for every `i < m`. -/
@[mmp "lem_tzn1_al_centres_over_support"]
public theorem IsLogOrderReductionFunctor.image_support_subset_logSupport {k : Type u} [Field k]
    [CharZero k] {n : ℤ} {maxOrder : Bool}
    {F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hF : IsLogOrderReductionFunctor k n maxOrder F)
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f DW)
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    (ha : 1 ≤ 𝔞.m) (hmax : maxOrder = true → 𝔞.HasMaximalLogOrder f DW)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))}
    {s : Fin m → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW m X fX DX act s)
    (l : Fin m → Label) (hl : S.IsLabelling l)
    (hS : F sB DB f DW 𝔞 = some ⟨m, X, fX, DX, act, s, ⟨(S, l), hl⟩⟩) :
    (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ (X ⟶ W) × Prop)
      (fun _ ↦ (𝟙 W, True))
      (fun {_ _ _ _ _ _} _ K _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
        (σ ≫ ih.1, ih.2 ∧ ih.1.base '' (K.support : Set _) ⊆ 𝔞.logSupport f DW)) S).2 := by
  classical
  have hC0 : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
      (∀ (w : _) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ 𝔞.m ∧ (maxOrder = true → 𝔞.HasMaximalLogOrder f DW) := ⟨hB, hW, hdim, ha, hmax⟩
  obtain ⟨hOR0, -, hOR2, -⟩ := hF
  have hclosed : IsClosed (𝔞.logSupport f DW) := by
    show IsClosed {w : W | (𝔞.m : ℕ∞) ≤ logOrder f DW 𝔞.I w}
    rw [setOf_le_logOrder_eq_support f DW 𝔞.I ha]
    exact TopologicalSpace.Closeds.isClosed _
  let U : W.Opens := ⟨(𝔞.logSupport f DW)ᶜ, hclosed.isOpen_compl⟩
  let g : U.toScheme ⟶ W := U.ι
  haveI : Smooth g := inferInstance
  haveI : Etale g := inferInstance
  have hWU : IsLogSmoothOver sB DB (g ≫ f) (DW.comap g).radical := hW.comp_of_smooth g
  have hrad := radical_comap_eq_self g DW hW.isReduced
  have hord : ∀ w' : U.toScheme, logOrder (g ≫ f) (DW.comap g).radical (𝔞.I.comap g) w' =
      logOrder f DW 𝔞.I (g.base w') := fun w' => hW.logOrder_comap_of_smooth g 𝔞.I w'
  have hC : IsSNCBase sB DB ∧ IsLogSmoothOver sB DB (g ≫ f) (DW.comap g).radical ∧
      (∀ (w : _) (c : ToroidalChartOverBase sB DB (g ≫ f) (DW.comap g).radical w),
        (c.relativeLogDimension : ℤ) ≤ n) ∧
      1 ≤ (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal U.toScheme).m ∧
      (maxOrder = true → MarkedIdeal.HasMaximalLogOrder (g ≫ f) (DW.comap g).radical
        (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal U.toScheme)) := by
    refine ⟨hB, hWU, fun w c => ?_, ha, fun hm w' => ?_⟩
    · obtain ⟨c', hc'⟩ := exists_chart_of_comp_etale (sB := sB) (DB := DB) (f := f) (D := DW) g
        rfl hrad.symm rfl c
      rw [← hc']
      exact hdim _ c'
    · show logOrder (g ≫ f) (DW.comap g).radical (𝔞.I.comap g) w' ≤ (𝔞.m : ℕ∞)
      rw [hord]
      exact hmax hm _
  have hsupp : MarkedIdeal.logSupport (g ≫ f) (DW.comap g).radical
      (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal U.toScheme) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun w' hw' => ?_
    have hw'' : (𝔞.m : ℕ∞) ≤ logOrder (g ≫ f) (DW.comap g).radical (𝔞.I.comap g) w' := hw'
    rw [hord] at hw''
    exact w'.2 hw''
  have hF0 := hOR0 sB DB (g ≫ f) (DW.comap g).radical ⟨𝔞.I.comap g, 𝔞.m⟩ hC hsupp
  obtain ⟨mT, ZT, fZT, DZT, actT, tT, T, lT, h', hRP, m', Z, fZ, DZ, actZ, t, S', l', hl', ψ, hF2,
      hE⟩ :=
    hOR2 sB DB f DW 𝔞 hC0 sB DB (g ≫ f) (DW.comap g).radical g (IsTestMorphism.of_smooth g) hC
      S l hl hS
  have hm' : m' = 0 := by
    have := Option.some.inj (hF2.symm.trans hF0)
    exact congrArg Sigma.fst this
  have hmT : mT = 0 := (CobordantSequence.comp_eq_of_equalThrough T lT S' l' ψ hE).1.trans hm'
  refine centres_aux g (𝔞.logSupport f DW) (fun x hx => ⟨⟨x, hx⟩, rfl⟩) hRP hmT

end MMP

end
