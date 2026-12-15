module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.CentreSmoothPullback
public import MMP.AlgebraicGeometry.IdealSheafFlatSurjective
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.CentreSectionsAgree
public import MMP.AlgebraicGeometry.IdealSheafFppfDescent
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealCompare
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealBaseChange
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealFiltration
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ChartGeneratorsAux
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Centre

/-!
# Pushforwards of centres descend along surjective étale covers

Let `H ⊆ W` be a `B`-submanifold of codimension `1` (`IsSubmanifoldOverBase`) of a log smooth
`B`-scheme `(W, D_W, f)` (`IsLogSmoothOver`), let `K_H` be an ideal sheaf on `H` and `d` a natural
number. Let `p : G̃ ⟶ W` be surjective and étale; give `G̃` the boundary `p⁻¹(D_W)_red` and the
structure morphism `p ≫ f`, put `H̃ = p⁻¹(H)` with restriction `p_H : H̃ ⟶ H`, and let `(K̃, d)` be
a pushforward of `(K_H 𝒪_{H̃}, d)` to `G̃` (`IsCentrePushforward`). Then there is a pushforward
`(K, d)` of `(K_H, d)` to `W` with `𝓘_H ^ d ⊆ K` and `p* K = J_d(K̃, d)` (`weightedSectionIdeal`).

The two pullbacks of `K̃` to `G̃ ×_W G̃` are pushforwards of the same pair, so they have the same
ideals of sections in every weight; hence each `J_e(K̃, d)` descends to an ideal `L_e` on `W`, and
`K = L_d` is the required pushforward, by faithfully flat descent of the defining conditions.

## Main results

* `IsCentrePushforward.exists_isCentrePushforward_of_etale`: a pushforward of `(K_H 𝒪_{H̃}, d)` to
  a surjective étale cover `G̃` of `W` descends to a pushforward of `(K_H, d)` to `W`.

## Implementation notes

* `H̃` is the ideal sheaf `H.comap p`, and `p_H` is
  `Scheme.IdealSheafData.subschemeMap (H.comap p) H p _ : (H.comap p).subscheme ⟶ H.subscheme`, as
  in `IsCentrePushforward.comap_of_smooth`; `K_H 𝒪_{H̃}` is `K_H.comap p_H`.
* `G̃` is not assumed of finite type over `ℂ`, nor `(K_H, d)` a centre on `H`. Neither is needed:
  descent of ideal sheaves along `p` needs only that `p` is flat, surjective and locally of finite
  presentation, which an étale surjection is, and the centre condition on `K` comes from that on
  `K̃`. The ground field is any field of characteristic zero, as in
  `IsCentrePushforward.weightedSectionIdeal_eq`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §4
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace PushforwardDescentAux

/-- The restriction of a smooth morphism to the preimages of a closed subscheme is smooth. -/
private theorem smooth_subschemeMap {Y X : Scheme.{u}} (g : Y ⟶ X) [Smooth g]
    (J : X.IdealSheafData) (I : Y.IdealSheafData) (hI : I = J.comap g)
    (h : J ≤ I.map g) : Smooth (Scheme.IdealSheafData.subschemeMap I J g h) := by
  subst hI
  rw [← Scheme.IdealSheafData.comapIso_hom_snd]
  infer_instance

/-- `J_e(J_d(K, d), d) = J_e(K, d)`. -/
private theorem weightedSectionIdeal_weightedSectionIdeal {X : Scheme.{u}} (K : X.IdealSheafData)
    {d : ℕ} (hd : 0 < d) (e : ℤ) :
    weightedSectionIdeal (weightedSectionIdeal K d d) d e = weightedSectionIdeal K d e := by
  refine le_antisymm
    (weightedSectionIdeal_le_of_le_weightedSectionIdeal hd le_rfl e)
    (weightedSectionIdeal_le_of_le_weightedSectionIdeal hd ?_ e)
  exact (CenterBaseChangeAux.le_weightedSectionIdeal K le_rfl).trans
    (CenterBaseChangeAux.le_weightedSectionIdeal _ le_rfl)

/-- `J_e((J_d(K, d)) 𝒪_{X₁}, d) = J_e(K 𝒪_{X₁}, d)`. -/
private theorem weightedSectionIdeal_comap_weightedSectionIdeal {X₁ X : Scheme.{u}} (g : X₁ ⟶ X)
    (K : X.IdealSheafData) {d : ℕ} (hd : 0 < d) (e : ℤ) :
    weightedSectionIdeal ((weightedSectionIdeal K d d).comap g) d e =
      weightedSectionIdeal (K.comap g) d e := by
  refine le_antisymm
    (weightedSectionIdeal_le_of_le_weightedSectionIdeal hd
      (comap_weightedSectionIdeal_le g K hd d) e)
    (weightedSectionIdeal_le_of_le_weightedSectionIdeal hd ?_ e)
  exact (Scheme.IdealSheafData.comap_mono g
    (CenterBaseChangeAux.le_weightedSectionIdeal K le_rfl)).trans
    (CenterBaseChangeAux.le_weightedSectionIdeal _ le_rfl)

variable {k : Type u} [Field k] {B W G : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW H : W.IdealSheafData} {KH : H.subscheme.IdealSheafData} {d : ℕ}

/-- Pushforwards pull back along smooth morphisms to a scheme over `W`, even when the
structure over `W` is given by a morphism `q₀` with `q' ≫ p = q₀`. -/
private theorem isCentrePushforward_comap {Y : Scheme.{u}} (hred : IsReduced DW.subscheme)
    (p : G ⟶ W) [Etale p] {K' : G.IdealSheafData}
    (hK' : IsCentrePushforward sB DB (p ≫ f) (DW.comap p).radical (H.comap p)
      (KH.comap (Scheme.IdealSheafData.subschemeMap (H.comap p) H p
        (Scheme.IdealSheafData.le_map_comap (J := H) (f := p)))) K' d)
    (q' : Y ⟶ G) [Smooth q'] (q₀ : Y ⟶ W) (hq : q' ≫ p = q₀) :
    IsCentrePushforward sB DB (q₀ ≫ f) (DW.comap q₀).radical (H.comap q₀)
      (KH.comap (Scheme.IdealSheafData.subschemeMap (H.comap q₀) H q₀
        (Scheme.IdealSheafData.le_map_comap (J := H) (f := q₀)))) (K'.comap q') d := by
  subst hq
  have hd : 0 < d := hK'.isToroidalCentre.pos
  have hHc : H.comap (q' ≫ p) = (H.comap p).comap q' := Scheme.IdealSheafData.comap_comp _ _ _
  refine ⟨?_, ?_, fun e => ?_⟩
  · have h1 := hK'.isToroidalCentre.comap_of_smooth q'
    rw [Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq hred p,
      ← Scheme.IdealSheafData.comap_comp, ← Category.assoc] at h1
    exact h1
  · rw [hHc, weightedSectionIdeal_comap_of_smooth q' K' hd 1]
    exact Scheme.IdealSheafData.comap_mono q' hK'.le_weightedSectionIdeal_one
  · have hle : H.comap p ≤ (H.comap (q' ≫ p)).map q' := by
      rw [hHc]; exact Scheme.IdealSheafData.le_map_comap _ _
    set t := Scheme.IdealSheafData.subschemeMap (H.comap (q' ≫ p)) (H.comap p) q' hle with ht
    haveI : Smooth t := smooth_subschemeMap q' (H.comap p) _ hHc hle
    have h1 : (H.comap (q' ≫ p)).subschemeι ≫ q' = t ≫ (H.comap p).subschemeι :=
      (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ hle).symm
    have h2 : t ≫ Scheme.IdealSheafData.subschemeMap (H.comap p) H p
        (Scheme.IdealSheafData.le_map_comap (J := H) (f := p)) =
        Scheme.IdealSheafData.subschemeMap (H.comap (q' ≫ p)) H (q' ≫ p)
          (Scheme.IdealSheafData.le_map_comap (J := H) (f := q' ≫ p)) := by
      rw [← cancel_mono H.subschemeι, Category.assoc,
        Scheme.IdealSheafData.subschemeMap_subschemeι,
        Scheme.IdealSheafData.subschemeMap_subschemeι, ← Category.assoc, ← h1, Category.assoc]
    have c1 : (K'.comap q').comap (H.comap (q' ≫ p)).subschemeι =
        (K'.comap (H.comap p).subschemeι).comap t := by
      rw [← Scheme.IdealSheafData.comap_comp, h1]
      exact Scheme.IdealSheafData.comap_comp _ _ _
    calc weightedSectionIdeal ((K'.comap q').comap (H.comap (q' ≫ p)).subschemeι) d e
        = weightedSectionIdeal ((K'.comap (H.comap p).subschemeι).comap t) d e := by
          rw [c1]
      _ = (weightedSectionIdeal (K'.comap (H.comap p).subschemeι) d e).comap t :=
          weightedSectionIdeal_comap_of_smooth t _ hd e
      _ = (weightedSectionIdeal (KH.comap (Scheme.IdealSheafData.subschemeMap (H.comap p) H p
            (Scheme.IdealSheafData.le_map_comap (J := H) (f := p)))) d e).comap t := by
          rw [hK'.weightedSectionIdeal_comap e]
      _ = weightedSectionIdeal ((KH.comap (Scheme.IdealSheafData.subschemeMap (H.comap p) H p
            (Scheme.IdealSheafData.le_map_comap (J := H) (f := p)))).comap t) d e :=
          (weightedSectionIdeal_comap_of_smooth t _ hd e).symm
      _ = _ := by rw [← Scheme.IdealSheafData.comap_comp, h2]

/-- Two pullbacks of the pushforward `K̃` to `G̃ ×_W G̃` have the same ideals of sections. -/
private theorem comap_fst_weightedSectionIdeal_eq [CharZero k]
    (hW : IsLogSmoothOver sB DB f DW) (hH : IsSubmanifoldOverBase sB DB f DW H 1)
    (p : G ⟶ W) [Etale p] {K' : G.IdealSheafData}
    (hK' : IsCentrePushforward sB DB (p ≫ f) (DW.comap p).radical (H.comap p)
      (KH.comap (Scheme.IdealSheafData.subschemeMap (H.comap p) H p
        (Scheme.IdealSheafData.le_map_comap (J := H) (f := p)))) K' d) (e : ℤ) :
    (weightedSectionIdeal K' d e).comap (Limits.pullback.fst p p) =
      (weightedSectionIdeal K' d e).comap (Limits.pullback.snd p p) := by
  have hd : 0 < d := hK'.isToroidalCentre.pos
  have h1 := isCentrePushforward_comap hW.isReduced p hK' (Limits.pullback.fst p p)
    (Limits.pullback.fst p p ≫ p) rfl
  have h2 := isCentrePushforward_comap hW.isReduced p hK' (Limits.pullback.snd p p)
    (Limits.pullback.fst p p ≫ p) Limits.pullback.condition.symm
  have hWY := hW.comp_of_smooth (Limits.pullback.fst p p ≫ p)
  have hHY := hH.comap_of_smooth (Limits.pullback.fst p p ≫ p)
  rw [← weightedSectionIdeal_comap_of_smooth _ K' hd e,
    ← weightedSectionIdeal_comap_of_smooth _ K' hd e]
  exact IsCentrePushforward.weightedSectionIdeal_eq hWY hHY h1 h2 e

private theorem comap_comp_eq_radical {Y U : Scheme.{u}} (hred : IsReduced DW.subscheme)
    (g : Y ⟶ W) [Smooth g] (φ : U ⟶ Y) :
    DW.comap (φ ≫ g) = (DW.comap g).radical.comap φ := by
  rw [Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq hred g,
    Scheme.IdealSheafData.comap_comp]

/-- A toroidal chart of `Y` over `(B, D_B)` with boundary `g⁻¹(D_W)_red` is a toroidal chart of `W`
at `g y`, with the same numerical data, when `g` is étale and `D_W` is reduced. -/
private noncomputable def chartOfComap {Y : Scheme.{u}} (hred : IsReduced DW.subscheme)
    (g : Y ⟶ W) [Etale g] {y : Y}
    (c : ToroidalChartOverBase sB DB (g ≫ f) (DW.comap g).radical y) :
    ToroidalChartOverBase sB DB f DW (g.base y) :=
  haveI := c.etale_φ
  { V := c.V
    r := c.r
    u := c.u
    isBaseChart := c.isBaseChart
    Q := c.Q
    addCommMonoid := c.addCommMonoid
    isToricAddMonoid := c.isToricAddMonoid
    θ := c.θ
    injective_gp := c.injective_gp
    not_isAddUnit := c.not_isAddUnit
    m := c.m
    U := c.U
    φ := c.φ ≫ g
    etale_φ := inferInstance
    mem_range := by
      obtain ⟨x, hx⟩ := c.mem_range
      exact ⟨x, by simp [hx]⟩
    range_subset := by simpa using c.range_subset
    ψ := c.ψ
    etale_ψ := c.etale_ψ
    pr_comp_ψ := by simpa using c.pr_comp_ψ
    comap_eq := (comap_comp_eq_radical hred g c.φ).trans c.comap_eq }

/-- A centre `K̃` on an étale cover with `p^* K = J_d(K̃, d)` descends to a centre `K`. -/
private theorem isToroidalCentre_of_comap (hred : IsReduced DW.subscheme)
    (p : G ⟶ W) [Etale p] [Surjective p] {K' : G.IdealSheafData}
    (hK' : IsToroidalCentre sB DB (p ≫ f) (DW.comap p).radical K' d) (K : W.IdealSheafData)
    (hKc : K.comap p = weightedSectionIdeal K' d d) : IsToroidalCentre sB DB f DW K d := by
  refine ⟨hK'.pos, fun w hw => ?_⟩
  obtain ⟨w', rfl⟩ := ‹Surjective p›.surj w
  have hw' : w' ∈ (weightedSectionIdeal K' d d).support := by
    rw [← hKc, Scheme.IdealSheafData.support_comap]
    exact hw
  have hw'' : w' ∈ K'.support :=
    Scheme.IdealSheafData.support_antitone
      (CenterBaseChangeAux.le_weightedSectionIdeal K' (le_refl d)) hw'
  obtain ⟨c, n, hn, r, q, hq, hJ⟩ := hK'.exists_adapted w' hw''
  refine ⟨chartOfComap hred p c, n, hn, r, q, hq, fun e => ?_⟩
  haveI := c.etale_φ
  refine Eq.trans ?_ (hJ e)
  calc weightedSectionIdeal (K.comap (c.φ ≫ p)) d e
      = weightedSectionIdeal ((K.comap p).comap c.φ) d e := by
        rw [Scheme.IdealSheafData.comap_comp]
    _ = weightedSectionIdeal ((weightedSectionIdeal K' d d).comap c.φ) d e := by rw [hKc]
    _ = weightedSectionIdeal (K'.comap c.φ) d e :=
        weightedSectionIdeal_comap_weightedSectionIdeal c.φ K' hK'.pos e

/-- `J_1(K, d)^n ≤ J_n(K, d)` for `n ≥ 1`. -/
private theorem weightedSectionIdeal_one_pow_le {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ) :
    ∀ n : ℕ, 1 ≤ n → weightedSectionIdeal K d 1 ^ n ≤ weightedSectionIdeal K d (n : ℤ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    calc weightedSectionIdeal K d 1 ^ (n + 1)
        = weightedSectionIdeal K d 1 ^ n * weightedSectionIdeal K d 1 := pow_succ _ _
      _ ≤ weightedSectionIdeal K d (n : ℤ) * weightedSectionIdeal K d 1 := mul_le_mul_left ih _
      _ ≤ weightedSectionIdeal K d ((n : ℤ) + 1) :=
          (weightedSectionIdeal_mul_le_and_antitone K d).1 _ _
      _ = weightedSectionIdeal K d ((n + 1 : ℕ) : ℤ) := by push_cast; rfl

end PushforwardDescentAux

/-- **Pushforwards descend from étale covers.** Let `H` be a `B`-submanifold of codimension `1` of
the log smooth `B`-scheme `(W, D_W, f)` over a field of characteristic zero, `p : G̃ ⟶ W`
surjective and étale, with `G̃` given the boundary `p⁻¹(D_W)_red` and the morphism `p ≫ f`, and
`(K̃, d)` a pushforward of `(K_H 𝒪_{p⁻¹(H)}, d)` to `G̃`. Then there is a pushforward `(K, d)` of
`(K_H, d)` to `W` with `𝓘_H ^ d ⊆ K` and `p* K = J_d(K̃, d)`. -/
@[mmp "lem_tzn1_al_pushforward_exists_descent"]
public theorem IsCentrePushforward.exists_isCentrePushforward_of_etale {k : Type u} [Field k]
    [CharZero k] {B W G : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW H : W.IdealSheafData} {KH : H.subscheme.IdealSheafData} {d : ℕ}
    (hW : IsLogSmoothOver sB DB f DW) (hH : IsSubmanifoldOverBase sB DB f DW H 1)
    (p : G ⟶ W) [Etale p] [Surjective p] {K' : G.IdealSheafData}
    (hK' : IsCentrePushforward sB DB (p ≫ f) (DW.comap p).radical (H.comap p)
      (KH.comap (Scheme.IdealSheafData.subschemeMap (H.comap p) H p
        (Scheme.IdealSheafData.le_map_comap (J := H) (f := p)))) K' d) :
    ∃ K : W.IdealSheafData, IsCentrePushforward sB DB f DW H KH K d ∧ H ^ d ≤ K ∧
      K.comap p = weightedSectionIdeal K' d d := by
  have hd : 0 < d := hK'.isToroidalCentre.pos
  have hred : IsReduced DW.subscheme := hW.isReduced
  choose L hL using fun e : ℤ => exists_comap_eq_of_comap_fst_eq_comap_snd p
    (weightedSectionIdeal K' d e)
    (PushforwardDescentAux.comap_fst_weightedSectionIdeal_eq hW hH p hK' e)
  have hKc : (L d).comap p = weightedSectionIdeal K' d d := hL d
  have hJp : ∀ e, weightedSectionIdeal ((L d).comap p) d e = weightedSectionIdeal K' d e :=
    fun e => by
      rw [hKc]
      exact PushforwardDescentAux.weightedSectionIdeal_weightedSectionIdeal K' hd e
  have hJL : ∀ e, weightedSectionIdeal (L d) d e = L e := fun e => by
    apply IdealSheafData.eq_of_comap_eq_of_flat_of_surjective p
    rw [hL e, ← hJp e, weightedSectionIdeal_comap_of_smooth p (L d) hd e]
  have hKK : weightedSectionIdeal (L d) d d = L d := hJL d
  have hle1 : H ≤ weightedSectionIdeal (L d) d 1 := by
    have h1 : H ⊔ weightedSectionIdeal (L d) d 1 = weightedSectionIdeal (L d) d 1 := by
      apply IdealSheafData.eq_of_comap_eq_of_flat_of_surjective p
      rw [Scheme.IdealSheafData.comap_sup, hJL 1, hL 1]
      exact sup_eq_right.2 hK'.le_weightedSectionIdeal_one
    exact sup_eq_right.1 h1
  refine ⟨L d, ⟨⟨hd, fun w hw => ?_⟩, hle1, fun e => ?_⟩, ?_, hKc⟩
  · exact (PushforwardDescentAux.isToroidalCentre_of_comap hred p hK'.isToroidalCentre (L d)
      hKc).exists_adapted w hw
  · haveI : Smooth (Scheme.IdealSheafData.subschemeMap (H.comap p) H p
        (Scheme.IdealSheafData.le_map_comap (J := H) (f := p))) :=
      PushforwardDescentAux.smooth_subschemeMap p H _ rfl _
    haveI : Surjective (Scheme.IdealSheafData.subschemeMap (H.comap p) H p
        (Scheme.IdealSheafData.le_map_comap (J := H) (f := p))) := by
      rw [← Scheme.IdealSheafData.comapIso_hom_snd]
      infer_instance
    apply IdealSheafData.eq_of_comap_eq_of_flat_of_surjective
      (Scheme.IdealSheafData.subschemeMap (H.comap p) H p
        (Scheme.IdealSheafData.le_map_comap (J := H) (f := p)))
    have hmor := Scheme.IdealSheafData.subschemeMap_subschemeι (H.comap p) H p
      (Scheme.IdealSheafData.le_map_comap (J := H) (f := p))
    calc (weightedSectionIdeal ((L d).comap H.subschemeι) d e).comap
          (Scheme.IdealSheafData.subschemeMap (H.comap p) H p
            (Scheme.IdealSheafData.le_map_comap (J := H) (f := p)))
        = weightedSectionIdeal (((L d).comap H.subschemeι).comap
          (Scheme.IdealSheafData.subschemeMap (H.comap p) H p
            (Scheme.IdealSheafData.le_map_comap (J := H) (f := p)))) d e :=
          (weightedSectionIdeal_comap_of_smooth _ _ hd e).symm
      _ = weightedSectionIdeal (((L d).comap p).comap (H.comap p).subschemeι) d e := by
          rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hmor]
      _ = weightedSectionIdeal ((weightedSectionIdeal K' d d).comap (H.comap p).subschemeι) d e := by
          rw [hKc]
      _ = weightedSectionIdeal (K'.comap (H.comap p).subschemeι) d e :=
          PushforwardDescentAux.weightedSectionIdeal_comap_weightedSectionIdeal _ K' hd e
      _ = weightedSectionIdeal (KH.comap (Scheme.IdealSheafData.subschemeMap (H.comap p) H p
            (Scheme.IdealSheafData.le_map_comap (J := H) (f := p)))) d e :=
          hK'.weightedSectionIdeal_comap e
      _ = _ := weightedSectionIdeal_comap_of_smooth _ KH hd e
  · have h1 : H ^ d ≤ weightedSectionIdeal (L d) d 1 ^ d := by
      exact pow_le_pow_left' hle1 d
    refine h1.trans ?_
    have := PushforwardDescentAux.weightedSectionIdeal_one_pow_le (L d) d d hd
    rw [hKK] at this
    exact this

end MMP

end
