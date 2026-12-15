module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.SubmanifoldAdaptedChart
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.LocalDesingularization.Parameters
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.SmoothPullback
import all MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
import all MMP.AlgebraicGeometry.Toroidal.RelativeParameters
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TransformPullback
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LogSmooth

/-!
# The strict transform of a submanifold is a submanifold

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`), `J = K^{1/d}` a centre on `W`
(`IsToroidalCentre`), and `σ : W' → W` its cobordant blow-up with exceptional coordinate `s`
(`IsCobordantBlowup`). By `IsCobordantBlowup.isLogSmoothOver`, `W'` with boundary
`D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red` and structure morphism `f ∘ σ` is a log smooth `B`-scheme. Let
`H ⊆ W` be a `B`-submanifold of codimension `l` (`IsSubmanifoldOverBase`) with `𝓘_H ⊆ J_1`
(`IsAdmissibleFor K d 𝓘_H 1`). Then the strict transform `H' = V(s^{-1} 𝓘_H 𝒪_{W'})`
(`cobordantStrictTransform`) is a `B`-submanifold of `W'` of codimension `l`.

If `h_1, …, h_l` are relative parameters at `w = σ(w')` generating `𝓘_H` near `w`, then
`h_1 s^{-1}, …, h_l s^{-1}` generate `𝓘_{H'}` near `w'`, and they are relative parameters at
`w'`: off `V(K)`, `s` is a unit and `σ` is the smooth projection `W° × 𝔾ₘ → W°`; over `V(K)`,
the `h_i s^{-1}` are the first coordinates of the toroidal chart of `W'` built from a chart of
`W` adapted to `(K, d)` whose first parameters are the `h_i`.

## Main results

* `IsSubmanifoldOverBase.cobordantStrictTransform`: the strict transform of a `B`-submanifold of
  codimension `l` under an admissible cobordant blow-up is a `B`-submanifold of codimension `l` of
  `(W', (σ⁻¹(D_W) ∪ V(s))_red, f ∘ σ)`.

## Implementation notes

* The boundary `(σ⁻¹(D_W) ∪ V(s))_red` of `W'` is the radical of the ideal sheaf
  `D_W.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})`, as in
  `IsCobordantBlowup.isLogSmoothOver`. Log smoothness of `W'` is that result and is not repeated
  in the conclusion.
* The source works over `ℂ`. Here the base field is any field of characteristic zero, which is
  what the construction of charts adapted both to the centre and to the submanifold
  (`IsToroidalCentre.exists_adapted_of_isRelativeParameters`) requires.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace StrictTransformAux

private theorem comap_ofIdealTop_span_set {X Z : Scheme.{u}} (h : Z ⟶ X) (S : Set Γ(X, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span S)).comap h =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span (h.appTop.hom '' S)) := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := {V : Z.affineOpens // ∃ U : X.affineOpens, V.1 ≤ h ⁻¹ᵁ U.1}) (fun V => V.1) ?_ ?_
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
      (x := h x) (U := (⊤ : X.Opens)) trivial
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset
      (x := x) (U := h ⁻¹ᵁ U) hxU
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨⟨V, hV⟩, ⟨U, hU⟩, hVU⟩, hxV⟩
  · rintro ⟨V, U, hVU⟩
    rw [Stacks.IdealSheaf.ideal_comap_appLE _ h U V hVU, Scheme.IdealSheafData.ofIdealTop_ideal,
      Scheme.IdealSheafData.ofIdealTop_ideal]
    rw [Ideal.map_map, Ideal.map_span, Ideal.map_span, Set.image_image]
    congr 1
    refine Set.image_congr fun b _ => ?_
    have e1 := congrArg (fun φ => φ.hom b)
      (Scheme.Hom.map_appLE h hVU (homOfLE (le_top : U.1 ≤ ⊤)).op)
    refine Eq.trans e1 ?_
    simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, CommRingCat.comp_apply]
    rfl

private theorem ofIdealTop_mul {X : Scheme.{u}} (I J : Ideal Γ(X, ⊤)) :
    Scheme.IdealSheafData.ofIdealTop I * Scheme.IdealSheafData.ofIdealTop J =
      Scheme.IdealSheafData.ofIdealTop (I * J) := by
  apply Scheme.IdealSheafData.ext
  funext V
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Scheme.IdealSheafData.ofIdealTop_ideal,
    Scheme.IdealSheafData.ofIdealTop_ideal, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_mul]

private theorem strict_comap_eq {W W' Y : Scheme.{u}} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    (H : W.IdealSheafData)
    (hE : Stacks.Divisors.IsEffectiveCartierDivisor
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})))
    (hle : H.comap σ ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1}))
    (g : Y ⟶ W')
    (hEg : Stacks.Divisors.IsEffectiveCartierDivisor
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap g))
    (G : Y.IdealSheafData)
    (hG : H.comap (g ≫ σ) =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap g * G) :
    (cobordantStrictTransform σ s H).comap g = G := by
  have h1 := MarkedIdeal.idealColon_comap g hE hEg hle
  have h2 : (cobordantStrictTransform σ s H).comap g =
      Resolution.idealColon ((H.comap σ).comap g)
        ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap g) := h1.symm
  rw [h2, ← Scheme.IdealSheafData.comap_comp, hG, MarkedIdeal.idealColon_mul_cancel_left _ _ hEg]

/-- The strict transform is cut out, on a chart, by the quotients of the coordinates by `s`. -/
private theorem strict_comap_chart {W W' C Y : Scheme.{u}} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    (H : W.IdealSheafData)
    (hE : Stacks.Divisors.IsEffectiveCartierDivisor
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})))
    (hle : H.comap σ ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1}))
    (g : Y ⟶ W')
    (hEg : Stacks.Divisors.IsEffectiveCartierDivisor
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap g))
    (σU : Y ⟶ C) (φ : C ⟶ W) (hcomm : g ≫ σ = σU ≫ φ) {l : ℕ} (z : Fin l → Γ(C, ⊤))
    (hHc : H.comap φ = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range z)))
    (z' : Fin l → Γ(Y, ⊤)) (hz : ∀ i, g.appTop.hom s * z' i = σU.appTop.hom (z i)) :
    (cobordantStrictTransform σ s H).comap g =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range z')) := by
  refine strict_comap_eq σ s H hE hle g hEg _ ?_
  rw [hcomm, Scheme.IdealSheafData.comap_comp, hHc, comap_ofIdealTop_span_set,
    MarkedIdeal.comap_ofIdealTop_span_pow, ofIdealTop_mul]
  congr 2
  rw [Ideal.span_mul_span, Set.singleton_mul, ← Set.range_comp, ← Set.range_comp]
  congr 2
  funext i
  rw [pow_one]
  exact (hz i).symm

open Stacks.Divisors in
private theorem cartier_comap_flat {k : Type u} [Field k] {W W' Y : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) (g : Y ⟶ W') [Flat g] :
    IsEffectiveCartierDivisor ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap g) := by
  rw [MarkedIdeal.comap_ofIdealTop_span_pow]
  refine isEffectiveCartierDivisor_of_forall_mem_support _ fun y _ => ?_
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := y) (U := (⊤ : Y.Opens)) trivial
  refine ⟨⟨U, hU⟩, Y.presheaf.map (homOfLE le_top).op (g.appTop s) ^ 1, hyU, ?_, ?_⟩
  · rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton, map_pow]
  · exact pow_mem (hσ.appLE_mem_nonZeroDivisors g U) 1

/-- Local criterion: chart coordinates cutting out `I` give local generators which are relative
parameters. -/
private theorem exists_data_of_chart {k : Type u} [Field k] {B X : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f' : X ⟶ B} {DX : X.IdealSheafData}
    {I : X.IdealSheafData} {x0 : X} (hx0 : x0 ∈ I.support)
    (c : ToroidalChartOverBase sB DB f' DX x0) (z : c.U) (hz : c.φ.base z = x0) {l : ℕ}
    (hl : l ≤ c.m)
    (hI : I.comap c.φ = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun i : Fin l ↦
      c.ψ.appTop.hom (AffineSpace.coord _ ⟨Fin.castLE hl i⟩)))) :
    ∃ (U : X.affineOpens) (hw : x0 ∈ U.1) (s : Fin l → Γ(X, U.1)),
      IsRelativeParameters sB DB f' DX (fun i ↦ X.presheaf.germ U.1 x0 hw (s i)) ∧
        I.ideal U = Ideal.span (Set.range s) := by
  have hz0 : ∀ i : Fin l, Scheme.evaluation _ ⊤ (c.ψ.base z) trivial
      (AffineSpace.coord _ ⟨Fin.castLE hl i⟩) = 0 := by
    intro i
    have hzs : z ∈ (I.comap c.φ).support := by
      rw [Scheme.IdealSheafData.support_comap]
      show c.φ.base z ∈ I.support
      rw [hz]
      exact hx0
    rw [hI] at hzs
    obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := (⊤ : c.U.Opens))
      trivial
    have hmem : (c.U.presheaf.map (homOfLE le_top).op).hom
        (c.ψ.appTop.hom (AffineSpace.coord _ ⟨Fin.castLE hl i⟩)) ∈
        (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun i : Fin l ↦
          c.ψ.appTop.hom (AffineSpace.coord _ ⟨Fin.castLE hl i⟩)))).ideal ⟨V, hV⟩ := by
      rw [Scheme.IdealSheafData.ofIdealTop_ideal]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    have h1 := Helpers_lem_tzn1_al_local_desingularization_parameters.germ_mem_maximalIdeal_of_mem_support
      _ ⟨V, hV⟩ z hzV hzs _ hmem
    have h2 : c.U.presheaf.germ V z hzV ((c.U.presheaf.map (homOfLE le_top).op).hom
        (c.ψ.appTop.hom (AffineSpace.coord _ ⟨Fin.castLE hl i⟩))) =
        c.U.presheaf.germ ⊤ z trivial (c.ψ.appTop.hom (AffineSpace.coord _ ⟨Fin.castLE hl i⟩)) :=
      TopCat.Presheaf.germ_res_apply c.U.presheaf (homOfLE le_top) z hzV _
    rw [h2] at h1
    exact (Helpers_lem_tzn1_al_local_desingularization_parameters.evaluation_eq_zero_iff_germ_mem
      c.ψ z _).2 h1
  obtain ⟨Ww, hw, t, hgen, hrel⟩ := c.exists_isRelativeParameters_of_comap_eq I z hz hl hz0 hI
  obtain ⟨U, hU, hx0U, hUW⟩ := exists_isAffineOpen_mem_and_subset (x := x0) (U := Ww) hw
  refine ⟨⟨U, hU⟩, hx0U, fun i ↦ X.presheaf.map (homOfLE hUW).op (t i), ?_, hgen ⟨U, hU⟩ hUW⟩
  have e : (fun i ↦ X.presheaf.germ U x0 hx0U ((X.presheaf.map (homOfLE hUW).op).hom (t i))) =
      fun i ↦ X.presheaf.germ Ww x0 hw (t i) :=
    funext fun i ↦ TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hUW) x0 hx0U (t i)
  show IsRelativeParameters sB DB f' DX
    (fun i ↦ X.presheaf.germ U x0 hx0U ((X.presheaf.map (homOfLE hUW).op).hom (t i)))
  rw [e]
  exact hrel x0 hw hx0

private theorem stalkMap_comp_congr {A Y X : Scheme.{u}} (g : A ⟶ Y) (ι : Y ⟶ X) (z : A) (y : Y)
    (hz : g.base z = y) (a : X.presheaf.stalk (ι.base y)) :
    ((g ≫ ι).stalkMap z).hom ((X.presheaf.stalkCongr (.of_eq (congrArg ι.base hz))).inv.hom a) =
      (g.stalkMap z).hom ((Y.presheaf.stalkCongr (.of_eq hz)).inv.hom ((ι.stalkMap y).hom a)) := by
  subst hz
  simp [Scheme.Hom.stalkMap_comp]
  rfl

/-- Transport of the local data of a submanifold along an open immersion. -/
private theorem exists_data_of_openImmersion {k : Type u} [Field k] {B X Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f' : X ⟶ B} (ι : Y ⟶ X) [IsOpenImmersion ι]
    (D' : X.IdealSheafData) (DY : Y.IdealSheafData) (hD : D'.comap ι = DY)
    (H' : X.IdealSheafData) (HY : Y.IdealSheafData) (hH : H'.comap ι = HY) {l : ℕ}
    (hY : IsSubmanifoldOverBase sB DB (ι ≫ f') DY HY l) (y : Y) (hy : ι.base y ∈ H'.support) :
    ∃ (U : X.affineOpens) (hw : ι.base y ∈ U.1) (s : Fin l → Γ(X, U.1)),
      IsRelativeParameters sB DB f' D' (fun i ↦ X.presheaf.germ U.1 (ι.base y) hw (s i)) ∧
        H'.ideal U = Ideal.span (Set.range s) := by
  subst hD
  subst hH
  have hyH : y ∈ (H'.comap ι).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hy
  obtain ⟨UY, hyU, s, hrel, hI⟩ := hY y hyH
  obtain ⟨c, z, hz, hn, hc⟩ := hrel
  have hU : IsAffineOpen (ι ''ᵁ UY.1) := UY.2.image_of_isOpenImmersion ι
  have hle : UY.1 ≤ ι ⁻¹ᵁ (ι ''ᵁ UY.1) := (Scheme.Hom.preimage_image_eq ι UY.1).ge
  let e : Γ(X, ι ''ᵁ UY.1) ≃+* Γ(Y, UY.1) := (Scheme.Hom.appIso ι UY.1).commRingCatIsoToRingEquiv
  have he : ∀ a, e a = (ι.appLE (ι ''ᵁ UY.1) UY.1 hle).hom a := fun a => by
    show (Scheme.Hom.appIso ι UY.1).hom a = _
    rw [Scheme.Hom.appIso_hom']
  have hmem : ι.base y ∈ (ι ''ᵁ UY.1) := ⟨_, hyU, rfl⟩
  refine ⟨⟨_, hU⟩, hmem, fun i ↦ e.symm (s i), ?_, ?_⟩
  · haveI := c.etale_φ
    let c' : ToroidalChartOverBase sB DB f' D' (ι.base y) :=
      { c with
        isBaseChart := c.isBaseChart
        φ := c.φ ≫ ι
        etale_φ := inferInstance
        mem_range := by
          obtain ⟨z', hz'⟩ := c.mem_range
          exact ⟨z', by simp [hz']⟩
        range_subset := by rw [Category.assoc]; exact c.range_subset
        pr_comp_ψ := by rw [Category.assoc]; exact c.pr_comp_ψ
        comap_eq := by rw [Scheme.IdealSheafData.comap_comp]; exact c.comap_eq }
    have key : ∀ i : Fin l, ((c.φ ≫ ι).stalkMap z).hom
        ((X.presheaf.stalkCongr (.of_eq (congrArg ι.base hz))).inv.hom
          (X.presheaf.germ (ι ''ᵁ UY.1) (ι.base y) hmem (e.symm (s i)))) =
        c.U.presheaf.germ ⊤ z trivial
          (c.ψ.appTop.hom (AffineSpace.coord _ ⟨Fin.castLE hn i⟩)) := by
      intro i
      have hgerm : (ι.stalkMap y).hom (X.presheaf.germ (ι ''ᵁ UY.1) (ι.base y) hmem
          (e.symm (s i))) = Y.presheaf.germ UY.1 y hyU (s i) := by
        rw [Scheme.Hom.germ_stalkMap_apply]
        refine (MMP.germ_appLE ι hle (e.symm (s i)) hyU).symm.trans ?_
        rw [← he, e.apply_symm_apply]
      refine (stalkMap_comp_congr c.φ ι z y hz _).trans (Eq.trans ?_ (hc i).1)
      exact congrArg (fun a ↦ (c.φ.stalkMap z).hom ((Y.presheaf.stalkCongr (.of_eq hz)).inv.hom a))
        hgerm
    exact ⟨c', z, congrArg ι.base hz, hn, fun i => ⟨key i, (hc i).2⟩⟩
  · have h1 := Stacks.IdealSheaf.ideal_comap_appLE H' ι ⟨_, hU⟩ UY hle
    rw [hI] at h1
    let ef : Γ(X, ι ''ᵁ UY.1) →+* Γ(Y, UY.1) := (ι.appLE (ι ''ᵁ UY.1) UY.1 hle).hom
    have hb : Function.Bijective ef := by
      have : (ef : _ → _) = e := funext fun a => (he a).symm
      rw [this]
      exact e.bijective
    have h2 : H'.ideal ⟨_, hU⟩ = Ideal.comap ef (Ideal.span (Set.range s)) := by
      rw [h1]
      exact (Ideal.comap_map_of_bijective ef hb).symm
    have h3 : Ideal.span (Set.range s) =
        Ideal.map ef (Ideal.span (Set.range fun i ↦ e.symm (s i))) := by
      rw [Ideal.map_span, ← Set.range_comp]
      congr 2
      funext i
      exact ((he _).symm.trans (e.apply_symm_apply _)).symm
    rw [h2, h3, Ideal.comap_map_of_bijective ef hb]

/-- The points of the strict transform lie over the points of `H`. -/
private theorem mem_support_of_mem_support_strict {W W' : Scheme.{u}} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    (H : W.IdealSheafData) (w' : W') (hw' : w' ∈ (cobordantStrictTransform σ s H).support) :
    σ.base w' ∈ H.support := by
  have h1 : w' ∈ (H.comap σ).support :=
    Scheme.IdealSheafData.support_antitone (Resolution.le_idealColon (H.comap σ) _) hw'
  rwa [Scheme.IdealSheafData.support_comap] at h1

/-- Off the centre, the strict transform is the pullback of `H` along the smooth projection. -/
private theorem exists_data_off_center {k : Type u} [Field k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {H : W.IdealSheafData} {l : ℕ}
    (hH : IsSubmanifoldOverBase sB DB f DW H l)
    {K : W.IdealSheafData} {d : ℕ} (hd : 0 < d) {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (hHJ : IsAdmissibleFor K d H 1)
    (w' : W') (hw' : w' ∈ (cobordantStrictTransform σ s H).support)
    (hwK : σ.base w' ∉ K.support) :
    ∃ (U : W'.affineOpens) (hw : w' ∈ U.1) (s' : Fin l → Γ(W', U.1)),
      IsRelativeParameters sB DB (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical
        (fun i ↦ W'.presheaf.germ U.1 w' hw (s' i)) ∧
        (cobordantStrictTransform σ s H).ideal U = Ideal.span (Set.range s') := by
  have hle := hσ.comap_le_ofIdealTop_span_pow hHJ
  have hE := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ 1
  obtain ⟨e, he1, he2, -, hb⟩ := hσ.exists_iso_pullback_off_support hd DW
  set Wo : W.Opens := K.support.compl with hWo
  have hwo : w' ∈ σ ⁻¹ᵁ Wo := hwK
  haveI : Smooth (pullback.fst (Wo.ι ≫ f ≫ sB)
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
      (smooth_spec_laurent k)
  haveI : Smooth ((σ ⁻¹ᵁ Wo).ι ≫ σ) := by
    rw [← morphismRestrict_ι, ← he1]
    infer_instance
  have hY := hH.comap_of_smooth ((σ ⁻¹ᵁ Wo).ι ≫ σ)
  rw [Category.assoc] at hY
  have hunit : IsUnit ((σ ⁻¹ᵁ Wo).ι.appTop s) :=
    isUnit_iff_exists_inv.2 ⟨_, he2⟩
  have hEg : Stacks.Divisors.IsEffectiveCartierDivisor
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap (σ ⁻¹ᵁ Wo).ι) :=
    Stacks.Blowup.isEffectiveCartierDivisor_comap_of_isOpenImmersion _ hE _
  have hE1 : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap (σ ⁻¹ᵁ Wo).ι = 1 := by
    rw [MarkedIdeal.comap_ofIdealTop_span_pow, Ideal.span_singleton_eq_top.2 (hunit.pow 1)]
    apply Scheme.IdealSheafData.ext
    funext V
    rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_top]
    rfl
  have hHc : (cobordantStrictTransform σ s H).comap (σ ⁻¹ᵁ Wo).ι =
      H.comap ((σ ⁻¹ᵁ Wo).ι ≫ σ) :=
    strict_comap_eq σ s H hE hle (σ ⁻¹ᵁ Wo).ι hEg _ (by rw [hE1, one_mul])
  exact exists_data_of_openImmersion (σ ⁻¹ᵁ Wo).ι _ _ hb _ _ hHc hY ⟨w', hwo⟩ hw'

/-- Over the centre, the strict transform is cut out by the first coordinates of the toroidal chart
of the blow-up. -/
private theorem exists_data_on_center {k : Type u} [Field k] [CharZero k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {H : W.IdealSheafData} {l : ℕ}
    (hH : IsSubmanifoldOverBase sB DB f DW H l) (hW : IsLogSmoothOver sB DB f DW)
    {K : W.IdealSheafData} {d : ℕ} (hK : IsToroidalCentre sB DB f DW K d) {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (hHJ : IsAdmissibleFor K d H 1)
    (w' : W') (hw' : w' ∈ (cobordantStrictTransform σ s H).support)
    (hwK : σ.base w' ∈ K.support) :
    ∃ (U : W'.affineOpens) (hw : w' ∈ U.1) (s' : Fin l → Γ(W', U.1)),
      IsRelativeParameters sB DB (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical
        (fun i ↦ W'.presheaf.germ U.1 w' hw (s' i)) ∧
        (cobordantStrictTransform σ s H).ideal U = Ideal.span (Set.range s') := by
  have hd := hK.pos
  have hle := hσ.comap_le_ofIdealTop_span_pow hHJ
  have hE := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ 1
  have hwH := mem_support_of_mem_support_strict σ s H w' hw'
  obtain ⟨U, hwU, h, hrel, hHU⟩ := hH _ hwH
  obtain ⟨c, n, hn, r, q, hl, hφ, hq, hJ, hcoord, hHc⟩ :=
    hK.exists_adapted_of_isRelativeParameters hW H hwK U hwU h hrel hHU
      (Scheme.IdealSheafData.le_def.1 hHJ U)
  obtain ⟨ι₀, hι₀, μ, ψ', -, -, -, -, -, hbase, hinj, hnu, hetφ, hsub, hsubV, hetψ, hpr,
    hcomap, -, hform2, -⟩ := hσ.exists_toroidalChart hd c n q hJ
  haveI := (isToricAddMonoid_modelMonoid c.Q q d).1
  have hmem : w' ∈ σ.base ⁻¹' Set.range c.φ.base := c.mem_range
  let c' : ToroidalChartOverBase sB DB (σ ≫ f)
      (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical w' :=
    @ToroidalChartOverBase.mk _ _ _ _ sB DB (σ ≫ f) _ w' c.V c.r c.u
      (hbase w' hmem) (modelMonoid c.Q q d) _ _ (ι₀.comp c.θ) hinj hnu c.m
      (pullback σ c.φ) (pullback.fst σ c.φ) hetφ (hsub hmem) hsubV ψ' hetψ hpr hcomap
  obtain ⟨x', hx'⟩ := hsub hmem
  have hl' : l ≤ c.m := hl.trans hn
  haveI := hetφ
  have hEg := cartier_comap_flat hσ (pullback.fst σ c.φ)
  have hI : (cobordantStrictTransform σ s H).comap (pullback.fst σ c.φ) =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun i : Fin l ↦
        ψ'.appTop.hom (AffineSpace.coord _ ⟨Fin.castLE hl' i⟩))) :=
    strict_comap_chart σ s H hE hle (pullback.fst σ c.φ) hEg (pullback.snd σ c.φ) c.φ
      pullback.condition _ hHc _ fun i ↦ hform2 _ (by simpa using i.2.trans_le hl)
  exact exists_data_of_chart hw' c' x' hx' hl' hI

end StrictTransformAux

/-- **The strict transform of a submanifold is a submanifold.** Let `σ : W' ⟶ W` be the cobordant
blow-up, with exceptional coordinate `s`, of a centre `J = K^{1/d}` on a log smooth `B`-scheme
`(W, D_W, f)` over a field of characteristic zero, and let `H` be a `B`-submanifold of
codimension `l` of `W` with `𝓘_H ⊆ J_1`. Then the strict transform `H' = V(s^{-1} 𝓘_H 𝒪_{W'})`
is a `B`-submanifold of codimension `l` of `(W', (σ⁻¹(D_W) ∪ V(s))_red, f ∘ σ)`. -/
@[mmp "lem_tzn1_cb_strict_transform_submanifold"]
public theorem IsSubmanifoldOverBase.cobordantStrictTransform {k : Type u} [Field k] [CharZero k]
    {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {H : W.IdealSheafData} {l : ℕ}
    (hH : IsSubmanifoldOverBase sB DB f DW H l) (hW : IsLogSmoothOver sB DB f DW)
    {K : W.IdealSheafData} {d : ℕ} (hK : IsToroidalCentre sB DB f DW K d) {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (hHJ : IsAdmissibleFor K d H 1) :
    IsSubmanifoldOverBase sB DB (σ ≫ f)
      (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical
      (MMP.cobordantStrictTransform σ s H) l := by
  intro w' hw'
  by_cases hwK : σ.base w' ∈ K.support
  · exact StrictTransformAux.exists_data_on_center hH hW hK hσ hHJ w' hw' hwK
  · exact StrictTransformAux.exists_data_off_center hH hK.pos hσ hHJ w' hw' hwK

end MMP

end
