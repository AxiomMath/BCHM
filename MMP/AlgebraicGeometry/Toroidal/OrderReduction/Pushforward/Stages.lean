module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.Sequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.CentreExists
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.CentreSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.CentreSectionsAgree
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransformSubmanifold
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransformBlowup
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedSections
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.TorusActionLift
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleActionAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.CentreEtaleDescent
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransformSubmanifold
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransformBlowup
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.TorusActionLift
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Centre
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists

/-!
# The stages of the pushforward of a cobordant sequence

Let `(W, D_W, f)` be a log smooth `B`-scheme, `H ⊆ W` a `B`-submanifold of codimension `1`
(`IsSubmanifoldOverBase`) and `τ = (H_k, T_k, (K^H_k)^{1/d_k})_{k<n}` a cobordant sequence on
`(H, (D_W ∩ H)_red, f|_H)`. Let `S`, with stages `W_k`, be a pushforward `i_*τ` up to stage `n`
(`CobordantSequence.IsPushforward`), with `H'_n ⊆ W_n` the successive strict transform of `H` and
`e : H'_n ≅ H_n`. Then `H'_n` is a `T_n`-stable `B`-submanifold of codimension `1` of `W_n`, `e` is
an isomorphism of log `B`-schemes (it lies over `B` and identifies the boundaries
`(D_{W_n} ∩ H'_n)_red` and `D_{H_n}`) and is `T_n`-equivariant, and the pushforward `i_*τ` extends
to the next stage: every `T_n`-stable centre `(K^H, d)` on `H_n` with `T_n`-stable ideals of
sections has a pushforward `(K', d)` along `H'_n ≅ H_n` such that `K = J_d(K', d)` is again a
pushforward, `K` and its ideals of sections are `T_n`-stable, and the Rees algebra of `K^{1/d}`
restricts on `H'_n` to that of `(K^H)^{1/d}`. Since `i_*τ` starts with `W_0 = W`, `H'_0 = H`,
induction on the stage shows that `i_*τ` is defined at every stage `k ≤ n`.

## Main results

* `CobordantSequence.IsPushforward.stage_spec`: the properties of the `n`-th stage of a
  pushforward of a cobordant sequence, and the existence of the data of the next step.

## Implementation notes

* `T_n`-stability of a closed subscheme or ideal `𝒥` of `W_n` is the equality
  `𝒥.comap act = 𝒥.comap pr` of its preimages under the action and the projection
  `T_n × W_n → W_n`, as in `IsLogAction`.
* `T_n`-equivariance of `e : H'_n ≅ H_n` is stated as equivariance of the embedding
  `e⁻¹ ≫ ι : H_n → W_n`, a morphism of `k`-schemes since `e` lies over `B`; this also shows that
  the action of `T_n` on `W_n` restricts to `H'_n`.
* "Defined at the next stage" is stated for an arbitrary `T_n`-stable centre on `H_n` with
  `T_n`-stable ideals of sections, which are the data of a further step of `τ`. Given these, the
  conclusion supplies exactly the data of a further step of `S` other than the cobordant blow-up
  itself, which may be chosen freely.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Helpers_lem_tzn1_cb_simple_stabilizers

universe u

namespace MMP

section CentreAux

/-- If `(K, d)` is a centre, so is `(J_d(K, d), d)`. -/
private theorem isToroidalCentre_weightedSectionIdeal {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW K : W.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB f DW K d) :
    IsToroidalCentre sB DB f DW (weightedSectionIdeal K d d) d := by
  refine ⟨hK.pos, fun w hw => ?_⟩
  have hw' : w ∈ K.support := Scheme.IdealSheafData.support_antitone
    (CenterBaseChangeAux.le_weightedSectionIdeal K (le_refl d)) hw
  obtain ⟨c, n, hn, r, q, hq, hJ⟩ := hK.exists_adapted w hw'
  refine ⟨c, n, hn, r, q, hq, fun e => ?_⟩
  exact (PushforwardDescentAux.weightedSectionIdeal_comap_weightedSectionIdeal c.φ K hK.pos e).trans
    (hJ e)

/-- If `(K, d)` is a pushforward of `(K_H, d)`, so is `(J_d(K, d), d)`. -/
private theorem isCentrePushforward_weightedSectionIdeal {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW H : W.IdealSheafData}
    {KH : H.subscheme.IdealSheafData} {K : W.IdealSheafData} {d : ℕ}
    (hK : IsCentrePushforward sB DB f DW H KH K d) :
    IsCentrePushforward sB DB f DW H KH (weightedSectionIdeal K d d) d := by
  have hd := hK.isToroidalCentre.pos
  refine ⟨isToroidalCentre_weightedSectionIdeal hK.isToroidalCentre, ?_, fun e => ?_⟩
  · rw [PushforwardDescentAux.weightedSectionIdeal_weightedSectionIdeal K hd]
    exact hK.le_weightedSectionIdeal_one
  · rw [PushforwardDescentAux.weightedSectionIdeal_comap_weightedSectionIdeal _ K hd]
    exact hK.weightedSectionIdeal_comap e

/-- Pushforwards pull back along smooth morphisms, to any ideal equal to `H.comap q`. -/
private theorem isCentrePushforward_comap_of_eq {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW H : W.IdealSheafData}
    {KH : H.subscheme.IdealSheafData} {K : W.IdealSheafData} {d : ℕ}
    (hH : IsSubmanifoldOverBase sB DB f DW H 1)
    (hKH : IsToroidalCentre sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical KH d)
    (hK : IsCentrePushforward sB DB f DW H KH K d) (q : Y ⟶ W) [Smooth q]
    (HP : Y.IdealSheafData) (hHP : H.comap q = HP) (hle : H ≤ HP.map q) :
    IsCentrePushforward sB DB (q ≫ f) (DW.comap q).radical HP
      (KH.comap (Scheme.IdealSheafData.subschemeMap HP H q hle)) (K.comap q) d := by
  subst hHP
  exact (IsCentrePushforward.comap_of_smooth hH hKH hK q).2.2.2.2.2

/-- The ideals of sections of a pushforward are the same along two smooth morphisms which agree on
the structure, the boundary, `H`, and the restriction of `K_H`. -/
private theorem weightedSectionIdeal_comap_eq_of_comap_eq {k : Type u} [Field k] [CharZero k]
    {B W P : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW H : W.IdealSheafData} {KH : H.subscheme.IdealSheafData} {K : W.IdealSheafData} {d : ℕ}
    (hW : IsLogSmoothOver sB DB f DW) (hH : IsSubmanifoldOverBase sB DB f DW H 1)
    (hKH : IsToroidalCentre sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical KH d)
    (hK : IsCentrePushforward sB DB f DW H KH K d) (a p : P ⟶ W) [Smooth a] [Smooth p]
    (haf : a ≫ f = p ≫ f) (hDa : DW.comap a = DW.comap p) (hHa : H.comap a = H.comap p)
    (hlea : H ≤ (H.comap p).map a) (hlep : H ≤ (H.comap p).map p)
    (hKHa : KH.comap (Scheme.IdealSheafData.subschemeMap (H.comap p) H a hlea) =
      KH.comap (Scheme.IdealSheafData.subschemeMap (H.comap p) H p hlep)) (e : ℤ) :
    (weightedSectionIdeal K d e).comap a = (weightedSectionIdeal K d e).comap p := by
  have hd := hK.isToroidalCentre.pos
  have h1 := isCentrePushforward_comap_of_eq hH hKH hK p (H.comap p) rfl hlep
  have h2 := isCentrePushforward_comap_of_eq hH hKH hK a (H.comap p) hHa hlea
  rw [haf, hDa, hKHa] at h2
  have := IsCentrePushforward.weightedSectionIdeal_eq (hW.comp_of_smooth p)
    (hH.comap_of_smooth p) h2 h1 e
  rwa [← weightedSectionIdeal_comap_of_smooth a K hd e,
    ← weightedSectionIdeal_comap_of_smooth p K hd e]

end CentreAux

section EquivAux

/-- The morphism `e⁻¹ ≫ ι : X ⟶ Y` over `Spec k`. -/
private noncomputable abbrev eqvHom {k : Type u} [Field k] {B X Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {fX : X ⟶ B} {fY : Y ⟶ B} {H' : Y.IdealSheafData} (e : H'.subscheme ≅ X)
    (hB : H'.subschemeι ≫ fY = e.hom ≫ fX) : Over.mk (fX ≫ sB) ⟶ Over.mk (fY ≫ sB) :=
  Over.homMk (e.inv ≫ H'.subschemeι)
    (by simp only [Over.mk_hom, Category.assoc]; rw [reassoc_of% hB, Iso.inv_hom_id_assoc])

private theorem comap_eq_of_equivariant {k : Type u} [Field k] {B X Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {fX : X ⟶ B} {fY : Y ⟶ B}
    (G : Over (Spec (.of k))) [MonObj G] [ModObj G (Over.mk (fX ≫ sB))]
    [ModObj G (Over.mk (fY ≫ sB))]
    {H' : Y.IdealSheafData} (e : H'.subscheme ≅ X) (hB : H'.subschemeι ≫ fY = e.hom ≫ fX)
    [IsModHom G (eqvHom (sB := sB) e hB)]
    (hlea : H' ≤ (H'.comap (snd G (Over.mk (fY ≫ sB))).left).map
        (ModObj.smul (M := G) (X := Over.mk (fY ≫ sB))).left)
    (hlep : H' ≤ (H'.comap (snd G (Over.mk (fY ≫ sB))).left).map
        (snd G (Over.mk (fY ≫ sB))).left)
    (KH : X.IdealSheafData)
    (hKH : KH.comap (ModObj.smul (M := G) (X := Over.mk (fX ≫ sB))).left =
      KH.comap (snd G (Over.mk (fX ≫ sB))).left) :
    (KH.comap e.hom).comap (Scheme.IdealSheafData.subschemeMap
        (H'.comap (snd G (Over.mk (fY ≫ sB))).left) H'
        (ModObj.smul (M := G) (X := Over.mk (fY ≫ sB))).left hlea) =
      (KH.comap e.hom).comap (Scheme.IdealSheafData.subschemeMap
        (H'.comap (snd G (Over.mk (fY ≫ sB))).left) H'
        (snd G (Over.mk (fY ≫ sB))).left hlep) := by
  set φo := eqvHom (sB := sB) e hB with hφo
  have hpb := isPullback_whiskerLeft G φo
  have hwit : (Scheme.IdealSheafData.subschemeMap
        (H'.comap (snd G (Over.mk (fY ≫ sB))).left) H'
        (snd G (Over.mk (fY ≫ sB))).left hlep ≫ e.hom) ≫ φo.left =
      (H'.comap (snd G (Over.mk (fY ≫ sB))).left).subschemeι ≫
        (snd G (Over.mk (fY ≫ sB))).left := by
    have hφ : φo.left = e.inv ≫ H'.subschemeι := rfl
    rw [Category.assoc, hφ, Iso.hom_inv_id_assoc]
    exact Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ hlep
  let η := hpb.lift _ _ hwit
  have hη1 : η ≫ (snd G (Over.mk (fX ≫ sB))).left = _ := hpb.lift_fst _ _ hwit
  have hη2 : η ≫ (G ◁ φo).left = _ := hpb.lift_snd _ _ hwit
  have hmono : Mono φo.left := inferInstanceAs (Mono (e.inv ≫ H'.subschemeι))
  have hm : ModObj.smul (M := G) (X := Over.mk (fX ≫ sB)) ≫ φo =
      (G ◁ φo) ≫ ModObj.smul (M := G) (X := Over.mk (fY ≫ sB)) := IsModHom.smul_hom
  have hml := congrArg Over.Hom.left hm
  rw [Over.comp_left, Over.comp_left] at hml
  have hu1 : Scheme.IdealSheafData.subschemeMap
        (H'.comap (snd G (Over.mk (fY ≫ sB))).left) H'
        (ModObj.smul (M := G) (X := Over.mk (fY ≫ sB))).left hlea ≫ e.hom =
      η ≫ (ModObj.smul (M := G) (X := Over.mk (fX ≫ sB))).left := by
    rw [← cancel_mono φo.left]
    have hφ : φo.left = e.inv ≫ H'.subschemeι := rfl
    rw [Category.assoc, Category.assoc, hml, ← Category.assoc η, hη2, hφ,
      Iso.hom_inv_id_assoc]
    exact Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ hlea
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hu1, ← hη1,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hKH]

/-- The last stage of a cobordant sequence is log smooth. -/
private theorem sequence_isLogSmoothOver {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogSmoothOver sB DB fX DX := by
  cases S with
  | nil hW => exact hW
  | snoc _ _ _ _ _ _ _ _ _ _ _ _ hX' _ => exact hX'

/-- The strict transform is stable under two morphisms `a, pr : Z ⟶ W'` with `a^* s = c · pr^* s`
for a unit `c`, which agree after `σ` up to the ideal `H`. -/
private theorem comap_strict_eq_of_comap_eq {W W' Z : Scheme.{u}} (σ : W' ⟶ W)
    (s : Γ(W', ⊤)) (H : W.IdealSheafData)
    (hE : Stacks.Divisors.IsEffectiveCartierDivisor
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})))
    (hle : H.comap σ ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1}))
    (a pr : Z ⟶ W') (hinv : H.comap (a ≫ σ) = H.comap (pr ≫ σ)) (c : Γ(Z, ⊤)) (hc : IsUnit c)
    (hs : a.appTop s = c * pr.appTop s)
    (hEpr : Stacks.Divisors.IsEffectiveCartierDivisor
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap pr)) :
    (cobordantStrictTransform σ s H).comap a = (cobordantStrictTransform σ s H).comap pr := by
  have hEa : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap a =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap pr := by
    rw [MarkedIdeal.comap_ofIdealTop_span_pow, MarkedIdeal.comap_ofIdealTop_span_pow, hs,
      pow_one, pow_one, Ideal.span_singleton_mul_left_unit hc]
  have hEa' : Stacks.Divisors.IsEffectiveCartierDivisor
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1})).comap a) := hEa ▸ hEpr
  have hmul : Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1}) *
      cobordantStrictTransform σ s H = H.comap σ := by
    show _ * Resolution.idealColon (H.comap σ) _ = _
    rw [MarkedIdeal.idealColon_eq_colon _ _ hE]
    exact mul_colon_eq_of_isEffectiveCartierDivisor _ _ hE hle
  refine StrictTransformAux.strict_comap_eq σ s H hE hle a hEa' _ ?_
  rw [hinv, hEa, Scheme.IdealSheafData.comap_comp, ← hmul,
    Helpers_lem_tsr_snc_monomial_ideal_chart.comap_mul_aux]

/-- The support of an intersection of ideal sheaves is the union of the supports. -/
private theorem mem_support_inf_iff'' {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    x ∈ (I ⊓ J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have h1 := fun K : X.IdealSheafData =>
    Scheme.IdealSheafData.mem_support_iff_of_mem (I := K) (U := ⟨U, hU⟩) hxU
  rw [h1, h1, h1, Scheme.IdealSheafData.ideal_inf]
  have := Scheme.zeroLocus_inf X (I.ideal ⟨U, hU⟩) (J.ideal ⟨U, hU⟩)
  rw [← Set.mem_union, ← this]
  rfl

/-- The boundary of the strict transform, transported along the isomorphism `e'`. -/
private theorem boundary_comap_strict {Hs X' X Y' Y Hn : Scheme.{u}} (σH : X' ⟶ X) (σW : Y' ⟶ Y)
    (sH : Γ(X', ⊤)) (sW : Γ(Y', ⊤)) (DX : X.IdealSheafData) (DY : Y.IdealSheafData)
    (e' : Hs ≅ X') (ι'' : Hs ⟶ Y') (e : Hn ≅ X) (g : Hs ⟶ Hn) (ι' : Hn ⟶ Y)
    (hg : g ≫ ι' = ι'' ≫ σW) (he' : e'.hom ≫ σH = g ≫ e.hom)
    (hs : e'.hom.appTop sH = ι''.appTop sW) (hD : DX.comap e.hom = (DY.comap ι').radical) :
    (DX.comap σH ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sH})).radical.comap e'.hom =
      ((DY.comap σW ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sW})).radical.comap ι'').radical
        := by
  haveI : Smooth e'.hom := inferInstance
  have hL : (DX.comap σH ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sH})).radical.comap
        e'.hom = Scheme.IdealSheafData.vanishingIdeal
        ⟨e'.hom.base ⁻¹' ((DX.comap σH ⊓ Scheme.IdealSheafData.ofIdealTop
          (Ideal.span {sH})).support : Set X'),
          (DX.comap σH ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sH})).support.isClosed.preimage
            e'.hom.continuous⟩ := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support
      (I := DX.comap σH ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sH}))]
    exact Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth e'.hom _ _ rfl
  rw [hL, ← Scheme.IdealSheafData.vanishingIdeal_support
    (I := (DY.comap σW ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sW})).radical.comap ι'')]
  congr 1
  apply TopologicalSpace.Closeds.ext
  ext z
  have mem_comap : ∀ {A B : Scheme.{u}} (I : B.IdealSheafData) (f : A ⟶ B) (x : A),
      x ∈ (I.comap f).support ↔ f x ∈ I.support := by
    intro A B I f x
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have h1 : σH (e'.hom z) ∈ DX.support ↔ σW (ι'' z) ∈ DY.support := by
    have hz : σH (e'.hom z) = e.hom (g z) :=
      congrArg (fun h : Hs ⟶ X => h.base z) he'
    have hz' : ι' (g z) = σW (ι'' z) :=
      congrArg (fun h : Hs ⟶ Y => h.base z) hg
    rw [hz, ← hz', ← mem_comap DX e.hom (g z), hD,
      Scheme.IdealSheafData.support_radical, mem_comap]
  have h2 : e'.hom z ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {sH})).support ↔
      ι'' z ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {sW})).support := by
    have hsH : e'.hom.base ⁻¹' X'.zeroLocus ((Ideal.span {sH} : Ideal Γ(X', ⊤)) : Set Γ(X', ⊤)) =
        Hs.zeroLocus ((Ideal.span {e'.hom.appTop sH} : Ideal Γ(Hs, ⊤)) : Set Γ(Hs, ⊤)) := by
      rw [Scheme.zeroLocus_span, Scheme.zeroLocus_span, Scheme.preimage_zeroLocus,
        Set.image_singleton]
      rfl
    have hsW : ι''.base ⁻¹' Y'.zeroLocus ((Ideal.span {sW} : Ideal Γ(Y', ⊤)) : Set Γ(Y', ⊤)) =
        Hs.zeroLocus ((Ideal.span {ι''.appTop sW} : Ideal Γ(Hs, ⊤)) : Set Γ(Hs, ⊤)) := by
      rw [Scheme.zeroLocus_span, Scheme.zeroLocus_span, Scheme.preimage_zeroLocus,
        Set.image_singleton]
      rfl
    rw [← SetLike.mem_coe (p := (Scheme.IdealSheafData.ofIdealTop (Ideal.span {sH})).support),
      ← SetLike.mem_coe (p := (Scheme.IdealSheafData.ofIdealTop (Ideal.span {sW})).support),
      Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.IdealSheafData.coe_support_ofIdealTop]
    have h3 : z ∈ e'.hom.base ⁻¹' X'.zeroLocus ((Ideal.span {sH} : Ideal Γ(X', ⊤)) : Set Γ(X', ⊤))
        ↔ z ∈ ι''.base ⁻¹' Y'.zeroLocus ((Ideal.span {sW} : Ideal Γ(Y', ⊤)) : Set Γ(Y', ⊤)) := by
      rw [hsH, hsW, hs]
    exact h3
  change e'.hom z ∈ (DX.comap σH ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sH})).support ↔ _
  rw [SetLike.mem_coe]
  simp only [mem_support_inf_iff'', mem_comap, Scheme.IdealSheafData.support_radical]
  rw [h1, h2]

/-- Two morphisms into a cobordant blow-up which agree after `σ`, and whose pullbacks of `s` are a
unit multiple of a pullback `P^* s_H` which is a non-zero-divisor, are equal. -/
private theorem hom_ext_equivariant {k : Type u} [Field k] {W Y' X' Z Z₂ : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : Y' ⟶ W} {s : Γ(Y', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) (SX : Z ⟶ X') (φ : X' ⟶ Y') (Wm : Z ⟶ Z₂) (SY : Z₂ ⟶ Y')
    (P : Z ⟶ X') (Q : Z₂ ⟶ Y') (sH : Γ(X', ⊤)) (c : Γ(Z, ⊤)) (cY : Γ(Z₂, ⊤))
    (hi : (SX ≫ φ) ≫ σ = (Wm ≫ SY) ≫ σ) (hφs : φ.appTop s = sH)
    (hSX : SX.appTop sH = c * P.appTop sH) (hSY : SY.appTop s = cY * Q.appTop s)
    (hcW : Wm.appTop cY = c) (hQ : Wm ≫ Q = P ≫ φ) (hc : IsUnit c)
    (hreg : ∀ O : Z.Opens, IsSMulRegular Γ(Z, O)
      (Z.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (P.appTop sH))) :
    SX ≫ φ = Wm ≫ SY := by
  have hF1 : (SX ≫ φ).appTop s = c * P.appTop sH := by
    rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hφs, hSX]
  refine hσ.hom_ext_of_isSMulRegular hi ?_ ?_
  · rw [hF1, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hSY, map_mul,
      ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hcW, hQ, Scheme.Hom.comp_appTop,
      ConcreteCategory.comp_apply, hφs]
  · intro O
    rw [hF1]
    have : Z.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (c * P.appTop sH) =
        Z.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op c *
          Z.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (P.appTop sH) := map_mul _ _ _
    show IsSMulRegular Γ(Z, O) (Z.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (c * P.appTop sH))
    rw [this]
    exact IsSMulRegular.mul (IsUnit.isSMulRegular _ (hc.map _)) (hreg O)

private theorem appTop_comp_eq {A B C : Scheme.{u}} (W : A ⟶ B) (a : B ⟶ C) (a' : A ⟶ C)
    (h : W ≫ a = a') (t : Γ(C, ⊤)) : W.appTop (a.appTop t) = a'.appTop t := by
  subst h
  rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]

/-- The equivariance of the identification of the strict transforms, from that of the previous
stage. -/
private theorem snoc_equivariant {k : Type u} [Field k] {B X Y X' Y' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {fX : X ⟶ B} {fY : Y ⟶ B} (n : ℕ)
    [ModObj (torusMon k n).X (Over.mk (fX ≫ sB))] [ModObj (torusMon k n).X (Over.mk (fY ≫ sB))]
    {σH : X' ⟶ X} {σW : Y' ⟶ Y} {sH : Γ(X', ⊤)} {sW : Γ(Y', ⊤)}
    [ModObj (torusMon k (n + 1)).X (Over.mk ((σH ≫ fX) ≫ sB))]
    [ModObj (torusMon k (n + 1)).X (Over.mk ((σW ≫ fY) ≫ sB))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σW ≫ fY ≫ sB))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σH ≫ fX ≫ sB))]
    {K : Y.IdealSheafData} {KH : X.IdealSheafData} {d : ℕ}
    (hσ : IsCobordantBlowup (fY ≫ sB) K d σW sW) (hσH' : IsCobordantBlowup (fX ≫ sB) KH d σH sH)
    {H' : Y.IdealSheafData} {H'' : Y'.IdealSheafData} (e : H'.subscheme ≅ X)
    (e' : H''.subscheme ≅ X') (g : H''.subscheme ⟶ H'.subscheme)
    (hB : H'.subschemeι ≫ fY = e.hom ≫ fX) (hB' : H''.subschemeι ≫ σW ≫ fY = e'.hom ≫ σH ≫ fX)
    (hmod : IsModHom (torusMon k n).X (eqvHom (sB := sB) e hB))
    (hg : g ≫ H'.subschemeι = H''.subschemeι ≫ σW) (he' : e'.hom ≫ σH = g ≫ e.hom)
    (hs : e'.hom.appTop sH = H''.subschemeι.appTop sW)
    (smulσH : (ModObj.smul (M := (torusMon k (n + 1)).X)
        (X := Over.mk ((σH ≫ fX) ≫ sB))).left ≫ σH =
      ((fst (torusMon k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
        Over.homMk (U := Over.mk ((σH ≫ fX) ≫ sB)) (V := Over.mk (fX ≫ sB)) σH rfl) ≫
        ModObj.smul (M := (torusMon k n).X) (X := Over.mk (fX ≫ sB))).left)
    (smulsH : (ModObj.smul (M := (torusMon k (n + 1)).X)
        (X := Over.mk ((σH ≫ fX) ≫ sB))).left.appTop sH =
      (fst (torusMon k (n + 1)).X (Over.mk ((σH ≫ fX) ≫ sB)) ≫
        snd (torusMon k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd (torusMon k (n + 1)).X (Over.mk ((σH ≫ fX) ≫ sB))).left.appTop sH)
    (smulσW : (ModObj.smul (M := (torusMon k (n + 1)).X)
        (X := Over.mk ((σW ≫ fY) ≫ sB))).left ≫ σW =
      ((fst (torusMon k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
        Over.homMk (U := Over.mk ((σW ≫ fY) ≫ sB)) (V := Over.mk (fY ≫ sB)) σW rfl) ≫
        ModObj.smul (M := (torusMon k n).X) (X := Over.mk (fY ≫ sB))).left)
    (smulsW : (ModObj.smul (M := (torusMon k (n + 1)).X)
        (X := Over.mk ((σW ≫ fY) ≫ sB))).left.appTop sW =
      (fst (torusMon k (n + 1)).X (Over.mk ((σW ≫ fY) ≫ sB)) ≫
        snd (torusMon k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd (torusMon k (n + 1)).X (Over.mk ((σW ≫ fY) ≫ sB))).left.appTop sW) :
    IsModHom (torusMon k (n + 1)).X (eqvHom (sB := sB) e' hB') := by
  haveI : Smooth (torusMon k (n + 1)).X.hom := smooth_torusMon k (n + 1)
  let σWo : Over.mk ((σW ≫ fY) ≫ sB) ⟶ Over.mk (fY ≫ sB) := Over.homMk σW rfl
  let σHo : Over.mk ((σH ≫ fX) ≫ sB) ⟶ Over.mk (fX ≫ sB) := Over.homMk σH rfl
  let φo := eqvHom (sB := sB) e hB
  let φ'o := eqvHom (sB := sB) e' hB'
  have hΦ1 : (e'.inv ≫ H''.subschemeι) ≫ σW = σH ≫ (e.inv ≫ H'.subschemeι) := by
    have h1 : e'.inv ≫ g = σH ≫ e.inv := by
      calc e'.inv ≫ g = e'.inv ≫ (g ≫ e.hom) ≫ e.inv := by simp
        _ = e'.inv ≫ (e'.hom ≫ σH) ≫ e.inv := by rw [he']
        _ = σH ≫ e.inv := by simp
    rw [Category.assoc, ← hg, ← Category.assoc e'.inv g, h1, Category.assoc]
  have hΦ : φ'o ≫ σWo = σHo ≫ φo := by
    ext1
    exact hΦ1
  have hm : ModObj.smul (M := (torusMon k n).X) (X := Over.mk (fX ≫ sB)) ≫ φo =
      ((torusMon k n).X ◁ φo) ≫ ModObj.smul (M := (torusMon k n).X)
        (X := Over.mk (fY ≫ sB)) := hmod.smul_hom
  have hLR : (fst (torusMon k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σHo) ≫
        ModObj.smul (M := (torusMon k n).X) (X := Over.mk (fX ≫ sB)) ≫ φo =
      ((torusMon k (n + 1)).X ◁ φ'o) ≫
        (fst (torusMon k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σWo) ≫
          ModObj.smul (M := (torusMon k n).X) (X := Over.mk (fY ≫ sB)) := by
    rw [hm, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hΦ]
    simp
  have hφs : (e'.inv ≫ H''.subschemeι).appTop sW = sH := by
    rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, ← hs,
      ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
    simp
  have hχ : ((torusMon k (n + 1)).X ◁ φ'o).left ≫
      (fst (torusMon k (n + 1)).X (Over.mk ((σW ≫ fY) ≫ sB)) ≫
        snd (torusMon k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left =
      (fst (torusMon k (n + 1)).X (Over.mk ((σH ≫ fX) ≫ sB)) ≫
        snd (torusMon k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left := by
    rw [← Over.comp_left, ← Category.assoc, whiskerLeft_fst]
  have hsnd : ((torusMon k (n + 1)).X ◁ φ'o).left ≫
      (snd (torusMon k (n + 1)).X (Over.mk ((σW ≫ fY) ≫ sB))).left =
      (snd (torusMon k (n + 1)).X (Over.mk ((σH ≫ fX) ≫ sB))).left ≫ φ'o.left := by
    rw [← Over.comp_left, whiskerLeft_snd, Over.comp_left]
  have key : (ModObj.smul (M := (torusMon k (n + 1)).X)
        (X := Over.mk ((σH ≫ fX) ≫ sB))).left ≫ (e'.inv ≫ H''.subschemeι) =
      ((torusMon k (n + 1)).X ◁ φ'o).left ≫ (ModObj.smul (M := (torusMon k (n + 1)).X)
        (X := Over.mk ((σW ≫ fY) ≫ sB))).left := by
    haveI hFlat : Flat (snd (torusMon k (n + 1)).X (Over.mk ((σH ≫ fX) ≫ sB))).left := by
      rw [Over.snd_left]; infer_instance
    refine hom_ext_equivariant hσ _ _ _ _
      (snd (torusMon k (n + 1)).X (Over.mk ((σH ≫ fX) ≫ sB))).left
      (snd (torusMon k (n + 1)).X (Over.mk ((σW ≫ fY) ≫ sB))).left sH _ _ ?_ hφs smulsH smulsW
      ?_ hsnd ?_ ?_
    · calc _ = (ModObj.smul (M := (torusMon k (n + 1)).X)
              (X := Over.mk ((σH ≫ fX) ≫ sB))).left ≫ ((e'.inv ≫ H''.subschemeι) ≫ σW) :=
            Category.assoc _ _ _
        _ = (ModObj.smul (M := (torusMon k (n + 1)).X)
              (X := Over.mk ((σH ≫ fX) ≫ sB))).left ≫ (σH ≫ (e.inv ≫ H'.subschemeι)) := by
            rw [hΦ1]
        _ = ((ModObj.smul (M := (torusMon k (n + 1)).X)
              (X := Over.mk ((σH ≫ fX) ≫ sB))).left ≫ σH) ≫ (e.inv ≫ H'.subschemeι) :=
            (Category.assoc _ _ _).symm
        _ = (((fst (torusMon k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σHo) ≫
              ModObj.smul (M := (torusMon k n).X) (X := Over.mk (fX ≫ sB)) ≫ φo)).left := by
            rw [smulσH]; simp only [Over.comp_left, Category.assoc]; rfl
        _ = (((torusMon k (n + 1)).X ◁ φ'o) ≫
              (fst (torusMon k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σWo) ≫
              ModObj.smul (M := (torusMon k n).X) (X := Over.mk (fY ≫ sB))).left := by
            rw [hLR]
        _ = ((torusMon k (n + 1)).X ◁ φ'o).left ≫
              ((ModObj.smul (M := (torusMon k (n + 1)).X)
                (X := Over.mk ((σW ≫ fY) ≫ sB))).left ≫ σW) := by
            rw [smulσW]; simp only [Over.comp_left, Category.assoc]; rfl
        _ = _ := (Category.assoc _ _ _).symm
    · exact appTop_comp_eq _ _ _ hχ _
    · exact ((isUnit_T (-1)).map (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom).map _
    · intro O
      exact (isRegular_iff_mem_nonZeroDivisors.2
        (hσH'.appLE_mem_nonZeroDivisors
          (snd (torusMon k (n + 1)).X (Over.mk ((σH ≫ fX) ≫ sB))).left O)).left
  refine ⟨?_⟩
  ext1
  rw [Over.comp_left, Over.comp_left]
  exact key

section TorusAux

open Helpers_lem_tzn1_cb_simple_stabilizers

/-- The tori act smoothly. -/
private theorem smooth_smul_torus {k : Type u} [Field k] (n : ℕ) (Z : Over (Spec (.of k)))
    [ModObj (torusMon k n).X Z] : Smooth (ModObj.smul (M := (torusMon k n).X) (X := Z)).left := by
  letI : GrpObj (torusMon k n).X := torusGrp k n
  haveI : Smooth (torusMon k n).X.hom := smooth_torusMon k n
  exact smooth_smul _ _

end TorusAux

private theorem radical_radical' {X : Scheme.{u}} (J : X.IdealSheafData) :
    J.radical.radical = J.radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := J.radical),
    Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.vanishingIdeal_support]

/-- **The next step.** Let `G` act on the log smooth `B`-scheme `(Y, D_Y, f_Y)` and on `X`, let
`H'` be a `G`-stable `B`-submanifold of codimension `1` of `Y` and `e : H' ≅ X` an equivariant
isomorphism of log `B`-schemes. Then every `G`-stable centre on `X` with `G`-stable ideals of
sections has a pushforward along `e` whose `J_d` is a `G`-stable pushforward with `G`-stable ideals
of sections, restricting to those of the centre. -/
private theorem next_step {k : Type u} [Field k] [CharZero k] {B X Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {fX : X ⟶ B} {fY : Y ⟶ B}
    {DX : X.IdealSheafData} {DY : Y.IdealSheafData}
    (G : Over (Spec (.of k))) [MonObj G] [Smooth G.hom]
    [ModObj G (Over.mk (fX ≫ sB))] [ModObj G (Over.mk (fY ≫ sB))]
    (hsm : Smooth (ModObj.smul (M := G) (X := Over.mk (fY ≫ sB))).left)
    {H' : Y.IdealSheafData} (e : H'.subscheme ≅ X)
    (hW : IsLogSmoothOver sB DB fY DY) (hact : IsLogAction G sB fY DY)
    (hH' : IsSubmanifoldOverBase sB DB fY DY H' 1)
    (hst : H'.comap (ModObj.smul (M := G) (X := Over.mk (fY ≫ sB))).left =
      H'.comap (snd G (Over.mk (fY ≫ sB))).left)
    (hD : DX.comap e.hom = (DY.comap H'.subschemeι).radical)
    (hB : H'.subschemeι ≫ fY = e.hom ≫ fX) (hmod : IsModHom G (eqvHom (sB := sB) e hB))
    (KH : X.IdealSheafData) (d : ℕ) (hKH : IsToroidalCentre sB DB fX DX KH d)
    (hKHst : KH.comap (ModObj.smul (M := G) (X := Over.mk (fX ≫ sB))).left =
      KH.comap (snd G (Over.mk (fX ≫ sB))).left) :
    ∃ K' : Y.IdealSheafData,
      IsCentrePushforward sB DB fY DY H' (KH.comap e.hom) K' d ∧
      IsCentrePushforward sB DB fY DY H' (KH.comap e.hom) (weightedSectionIdeal K' d d) d ∧
      (weightedSectionIdeal K' d d).comap (ModObj.smul (M := G) (X := Over.mk (fY ≫ sB))).left =
        (weightedSectionIdeal K' d d).comap (snd G (Over.mk (fY ≫ sB))).left ∧
      (∀ i : ℤ, (weightedSectionIdeal (weightedSectionIdeal K' d d) d i).comap
          (ModObj.smul (M := G) (X := Over.mk (fY ≫ sB))).left =
        (weightedSectionIdeal (weightedSectionIdeal K' d d) d i).comap
          (snd G (Over.mk (fY ≫ sB))).left) ∧
      ∀ i : ℤ, (weightedSectionIdeal (weightedSectionIdeal K' d d) d i).comap
          H'.subschemeι = (weightedSectionIdeal KH d i).comap e.hom := by
  haveI := hmod
  have hd := hKH.pos
  have hKH' : IsToroidalCentre sB DB (H'.subschemeι ≫ fY) (DY.comap H'.subschemeι).radical
      (KH.comap e.hom) d := by
    have := hKH.comap_of_smooth e.hom
    rw [← hB, hD, radical_radical'] at this
    exact this
  obtain ⟨K', hK', -⟩ := IsSubmanifoldOverBase.exists_isCentrePushforward hW hH' hKH'
  haveI : Smooth (snd G (Over.mk (fY ≫ sB))).left := by
    rw [Over.snd_left]; infer_instance
  have hlep : H' ≤ (H'.comap (snd G (Over.mk (fY ≫ sB))).left).map
      (snd G (Over.mk (fY ≫ sB))).left := Scheme.IdealSheafData.le_map_comap _ _
  have hlea : H' ≤ (H'.comap (snd G (Over.mk (fY ≫ sB))).left).map
      (ModObj.smul (M := G) (X := Over.mk (fY ≫ sB))).left := by
    rw [← hst]; exact Scheme.IdealSheafData.le_map_comap _ _
  have stab : ∀ i : ℤ, (weightedSectionIdeal K' d i).comap
        (ModObj.smul (M := G) (X := Over.mk (fY ≫ sB))).left =
      (weightedSectionIdeal K' d i).comap (snd G (Over.mk (fY ≫ sB))).left :=
    weightedSectionIdeal_comap_eq_of_comap_eq hW hH' hKH' hK' _ _ hact.smul_comp hact.comap_eq hst
      hlea hlep (comap_eq_of_equivariant G e hB hlea hlep KH hKHst)
  refine ⟨K', hK', isCentrePushforward_weightedSectionIdeal hK', ?_, fun i => ?_, fun i => ?_⟩
  · simpa using stab d
  · rw [PushforwardDescentAux.weightedSectionIdeal_weightedSectionIdeal K' hd i]
    exact stab i
  · rw [PushforwardDescentAux.weightedSectionIdeal_weightedSectionIdeal K' hd i,
    ← IsToroidalCentre.weightedSectionIdeal_comap_subschemeι hW hK'.isToroidalCentre hH'
      hK'.le_weightedSectionIdeal_one i, hK'.weightedSectionIdeal_comap i,
    weightedSectionIdeal_comap_of_smooth e.hom KH hd i]

end EquivAux

/-- Let `S` (last stage `W_n = Y`) be a pushforward of the cobordant sequence `τ` (last stage
`H_n = X`) from the `B`-submanifold `H` of codimension `1`, with `H'` the strict transform of `H`
in `Y` and `e : H' ≅ X`. Then `H'` is a `T_n`-stable `B`-submanifold of codimension `1` of `Y`, `e`
lies over `B`, identifies the boundaries and is `T_n`-equivariant, and the construction extends to
the next stage: every `T_n`-stable centre `(K^H, d)` on `X` with `T_n`-stable ideals of sections
has a pushforward `(K', d)` along `H' ≅ X` such that `J_d(K', d)` is again a pushforward, it and
its ideals of sections are `T_n`-stable, and its Rees algebra restricts on `H'` to that of `K^H`.
-/
@[mmp "lem_tzn1_al_pushforward_stages"]
public theorem CobordantSequence.IsPushforward.stage_spec {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {H : W.IdealSheafData}
    (hH : IsSubmanifoldOverBase sB DB f DW H 1) {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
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
    {H' : Y.IdealSheafData} {e : H'.subscheme ≅ X} (h : IsPushforward H τ S H' e) :
    IsSubmanifoldOverBase sB DB fY DY H' 1 ∧
      H'.comap actY.smul.left = H'.comap (snd _ (Over.mk (fY ≫ sB))).left ∧
      DX.comap e.hom = (DY.comap H'.subschemeι).radical ∧
      ∃ hB : H'.subschemeι ≫ fY = e.hom ≫ fX,
        (letI := actX; letI := actY
          IsModHom (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
            (Over.homMk (e.inv ≫ H'.subschemeι)
                (by simp only [Over.mk_hom, Category.assoc]; rw [reassoc_of% hB,
                  Iso.inv_hom_id_assoc]) :
              Over.mk (fX ≫ sB) ⟶ Over.mk (fY ≫ sB))) ∧
        ∀ (KH : X.IdealSheafData) (d : ℕ), IsToroidalCentre sB DB fX DX KH d →
          KH.comap actX.smul.left = KH.comap (snd _ (Over.mk (fX ≫ sB))).left →
          (∀ i : ℤ, (weightedSectionIdeal KH d i).comap actX.smul.left =
            (weightedSectionIdeal KH d i).comap (snd _ (Over.mk (fX ≫ sB))).left) →
          ∃ K' : Y.IdealSheafData,
            IsCentrePushforward sB DB fY DY H' (KH.comap e.hom) K' d ∧
            IsCentrePushforward sB DB fY DY H' (KH.comap e.hom) (weightedSectionIdeal K' d d) d ∧
            (weightedSectionIdeal K' d d).comap actY.smul.left =
              (weightedSectionIdeal K' d d).comap (snd _ (Over.mk (fY ≫ sB))).left ∧
            (∀ i : ℤ, (weightedSectionIdeal (weightedSectionIdeal K' d d) d i).comap
                actY.smul.left =
              (weightedSectionIdeal (weightedSectionIdeal K' d d) d i).comap
                (snd _ (Over.mk (fY ≫ sB))).left) ∧
            ∀ i : ℤ, (weightedSectionIdeal (weightedSectionIdeal K' d d) d i).comap
                H'.subschemeι = (weightedSectionIdeal KH d i).comap e.hom := by
  induction h with
  | nil hHlog hWlog =>
    have hsnd : ∀ (Z : Over (Spec (.of k))),
        (ModObj.smul (M := 𝟙_ (Over (Spec (.of k)))) (X := Z)) =
          snd (𝟙_ (Over (Spec (.of k)))) Z := fun Z => leftUnitor_hom Z
    have hst : H.comap (ModObj.smul (M := 𝟙_ (Over (Spec (.of k))))
          (X := Over.mk (f ≫ sB))).left =
        H.comap (snd (𝟙_ (Over (Spec (.of k)))) (Over.mk (f ≫ sB))).left := by
      rw [hsnd]
    have hact : IsLogAction (𝟙_ (Over (Spec (.of k)))) sB f DW := ⟨by rw [hsnd], by rw [hsnd]⟩
    have hD : ((DW.comap H.subschemeι).radical).comap (Iso.refl H.subscheme).hom =
        (DW.comap H.subschemeι).radical := by simp
    have hB : H.subschemeι ≫ f = (Iso.refl H.subscheme).hom ≫ (H.subschemeι ≫ f) := by simp
    have hmod : IsModHom (𝟙_ (Over (Spec (.of k)))) (eqvHom (sB := sB) (Iso.refl H.subscheme) hB) :=
      ⟨(leftUnitor_naturality _).symm⟩
    refine ⟨hH, hst, hD, hB, hmod, ?_⟩
    intro KH d hKH hKHst _
    haveI : Smooth (𝟙_ (Over (Spec (.of k)))).hom := inferInstanceAs (Smooth (𝟙 (Spec (.of k))))
    have hsm : Smooth (ModObj.smul (M := 𝟙_ (Over (Spec (.of k))))
        (X := Over.mk (f ≫ sB))).left := by
      rw [hsnd, Over.snd_left]; infer_instance
    exact next_step (𝟙_ (Over (Spec (.of k)))) hsm (Iso.refl H.subscheme)
      hWlog hact hH hst hD hB hmod KH d hKH hKHst
  | @snoc n X fX DX actX sX τ Y fY DY actY sY S H' e h KH d hKH comapKH comapJH X' σH sH actX'
      hcbH smulσH smulsH hX' hactX' K' hK' hK comapK comapJ Y' σW sW actY' hcbW smulσW smulsW
      hY' hactY' restrict e' g hg he' hs ih =>
    obtain ⟨hH1, hH2, hH3, hB, hmod, -⟩ := ih
    have hWlog : IsLogSmoothOver sB DB fY DY := sequence_isLogSmoothOver S
    obtain ⟨actG, hres, hσ⟩ := hcbW
    letI := actG
    have hd : 0 < d := hK'.isToroidalCentre.pos
    have hHJ : H' ≤ weightedSectionIdeal (weightedSectionIdeal K' d d) d 1 := by
      rw [PushforwardDescentAux.weightedSectionIdeal_weightedSectionIdeal K' hd 1]
      exact hK'.le_weightedSectionIdeal_one
    have hHJ' : IsAdmissibleFor (weightedSectionIdeal K' d d) d H' 1 := by simpa using hHJ
    have c1 : IsSubmanifoldOverBase sB DB (σW ≫ fY)
        (DY.comap σW ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sW})).radical
        (cobordantStrictTransform σW sW H') 1 :=
      IsSubmanifoldOverBase.cobordantStrictTransform hH1 hWlog hK hσ hHJ'
    haveI : Smooth (torusMon k (n + 1)).X.hom := smooth_torusMon k (n + 1)
    have c2 : (cobordantStrictTransform σW sW H').comap
          (ModObj.smul (M := (torusMon k (n + 1)).X) (X := Over.mk ((σW ≫ fY) ≫ sB))).left =
        (cobordantStrictTransform σW sW H').comap
          (snd (torusMon k (n + 1)).X (Over.mk ((σW ≫ fY) ≫ sB))).left := by
      haveI : Flat (snd (torusMon k (n + 1)).X (Over.mk ((σW ≫ fY) ≫ sB))).left := by
        rw [Over.snd_left]; infer_instance
      have hle := hσ.comap_le_ofIdealTop_span_pow hHJ'
      have hE := MarkedIdeal.isEffectiveCartierDivisor_exceptional hσ 1
      refine comap_strict_eq_of_comap_eq σW sW H' hE hle _ _ ?_ _ ?_ smulsW
        (StrictTransformAux.cartier_comap_flat hσ _)
      · rw [smulσW, Over.comp_left, Scheme.IdealSheafData.comap_comp, hH2,
          ← Scheme.IdealSheafData.comap_comp]
        congr 1
        have := congrArg Over.Hom.left (tensorHom_snd (fst (torusMon k n).X
          ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
          (Over.homMk (U := Over.mk ((σW ≫ fY) ≫ sB)) (V := Over.mk (fY ≫ sB)) σW rfl))
        simpa using this
      · exact ((isUnit_T (-1)).map (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom).map _
    have c3 : (DX.comap σH ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sH})).radical.comap
          e'.hom =
        ((DY.comap σW ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sW})).radical.comap
          (cobordantStrictTransform σW sW H').subschemeι).radical :=
      boundary_comap_strict σH σW sH sW DX DY e' (cobordantStrictTransform σW sW H').subschemeι e g
        H'.subschemeι hg he' hs hH3
    have hB' : (cobordantStrictTransform σW sW H').subschemeι ≫ σW ≫ fY = e'.hom ≫ σH ≫ fX := by
      rw [← Category.assoc, ← hg, Category.assoc, hB, ← Category.assoc, ← he', Category.assoc]
    have hmod' : IsModHom (torusMon k (n + 1)).X (eqvHom (sB := sB) e' hB') := by
      obtain ⟨actGH, hresH, hσH'⟩ := hcbH
      letI := actGH
      exact snoc_equivariant n hσ hσH' e e' g hB hB' hmod hg he' hs smulσH smulsH smulσW smulsW
    refine ⟨c1, c2, c3, hB', hmod', ?_⟩
    intro KH' d' hKH' hKHst' _
    exact next_step (torusMon k (n + 1)).X (smooth_smul_torus (n + 1) _) e' hY' hactY' c1 c2 c3
      hB' hmod' KH' d' hKH' hKHst'

end MMP

end
