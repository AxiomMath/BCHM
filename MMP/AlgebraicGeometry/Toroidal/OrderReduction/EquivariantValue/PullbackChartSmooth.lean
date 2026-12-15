module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.PullbackFibreProduct
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
# Pulling a slice chart back along a smooth equivariant morphism

Let `k` be a field, `B` a `k`-scheme and `T` a smooth group `k`-scheme. Let `W` be a `B`-scheme
with structure morphism `f : W → B` and boundary `D_W`, let `g : Y → W` be a smooth morphism, and
regard `Y` as a `B`-scheme through `f_Y = f ∘ g`, with boundary `D_Y = g⁻¹(D_W)_red`. Suppose that
`T` acts on `W` and on `Y` and that `g` is `T`-equivariant. Let `ρ : T × S → W` be a slice chart of
`(W, T)` (`SliceChart`), whose slice `S` carries a boundary `D_S` and a morphism `f_S : S → B`. It
pulls back to a slice chart `ρ_P : T × P₁ → Y` of `(Y, T)`: `P₁` is the fibre over `1 ∈ T` of
`(T × S) ×_W Y → T × S → T`, and the action of `T` gives an isomorphism `(T × S) ×_W Y ≅ T × P₁`.
The slice `P₁` comes with a smooth morphism `g₁ : P₁ → S`, it carries the boundary `g₁⁻¹(D_S)_red`
and the morphism `f_S ∘ g₁`, and `g ∘ ρ_P = ρ ∘ (id_T × g₁)`. The chart `ρ_P` is surjective if `ρ`
is, the unit sections `ι : x ↦ (1, x)` satisfy `ι^* ρ_P^* g^* ℐ = g₁^* ι^* ρ^* ℐ` for every ideal
`ℐ ⊆ 𝒪_W`, and `g₁` and `id_T × g₁` are test morphisms (`IsTestMorphism`) to `(S, D_S, f_S)` and to
`(T × S, T × D_S, f_S ∘ pr_S)` respectively.

## Main results

* `SliceChart.exists_pullback_of_smooth`: the pulled-back slice chart along a smooth equivariant
  morphism, with its smooth test morphism `g₁ : P₁ → S`.

## Implementation notes

* As in `SliceChart`, the acting object is a group object `G` of `Over (Spec k)`, with the actions
  `ModObj` structures on `W` and on `Y`, viewed over `Spec k` through `f ≫ sB` and `(g ≫ f) ≫ sB`
  for the structure morphism `sB : B ⟶ Spec k`; the case of a split torus `T` is `G = T`. The group
  structure gives the isomorphism `(G × S) ×_W Y ≅ G × P₁`
  (`exists_etale_isPullback_whiskerLeft_of_isPullback`), and smoothness of `G` over `k` makes the
  projection `G × P₁ → P₁` smooth, so that `G × g₁⁻¹(D_S)_red` is the reduced preimage of
  `G × D_S`.
* The scheme `Y` is over `B` through `f_Y = g ≫ f` and carries the boundary
  `D_Y = (D_W.comap g).radical`, as in the smooth case of `IsTestMorphism`. Equivariance of `g` is
  a morphism `γ` of `k`-schemes with underlying morphism `g` intertwining the two actions.
* The slice `P₁`, its morphism to `B` and its boundary are the fields `S`, `fS`, `DS` of the
  slice chart `ρ_P`; the morphism `g₁` is a morphism of `k`-schemes, so `id_T × g₁` is `G ◁ g₁`.
  The unit section `ι : x ↦ (1, x)` is `lift (toUnit _ ≫ MonObj.one) (𝟙 _)`, and pullback of ideals
  is `AlgebraicGeometry.Scheme.IdealSheafData.comap`.
* The actions are not assumed to be actions on log smooth `B`-schemes `(W, D_W, f)` and
  `(Y, D_Y, f_Y)`: the slice of `ρ_P` is log smooth because the slice of `ρ` is, and the chart
  conditions of `ρ_P` follow from those of `ρ`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

section Aux

open Limits MonObj

/-- Extension of the reduced structure commutes with preimages under smooth morphisms. -/
private theorem radical_comap_of_smooth' {X Y : Scheme.{u}} (J : Y.IdealSheafData) (h : X ⟶ Y)
    [Smooth h] : J.radical.comap h = (J.comap h).radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := J),
    Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth h J.support
      (J.support.preimage h.continuous) rfl,
    ← Scheme.IdealSheafData.vanishingIdeal_support (I := J.comap h),
    Scheme.IdealSheafData.support_comap]

/-- A smooth morphism with the structure morphism and boundary of the smooth case of a test
morphism, up to equalities. -/
private theorem isTestMorphism_of_smooth_aux {k : Type u} [Field k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (g : W' ⟶ W) [Smooth g] (f' : W' ⟶ B) (D' : W'.IdealSheafData) (hf : f' = g ≫ f)
    (hD : D' = (DW.comap g).radical) : IsTestMorphism sB DB f DW sB DB f' D' g := by
  subst hf hD
  exact IsTestMorphism.of_smooth g

private theorem transl_whiskerLeft' {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G : C) [MonObj G] {S T : C} (h : S ⟶ T) :
    (α_ G G S).inv ≫ μ[G] ▷ S ≫ G ◁ h = G ◁ (G ◁ h) ≫ (α_ G G T).inv ≫ μ[G] ▷ T := by
  rw [← whisker_exchange, ← associator_inv_naturality_right_assoc]

end Aux

/-- **Pulled-back slice charts, smooth case.** Let a smooth group `k`-scheme `G` act on `W` and on
`Y`, let `g : Y ⟶ W` be smooth and `G`-equivariant, `Y` lying over `B` through `g ≫ f` with the
boundary `g⁻¹(D_W)_red`, and let `ρ : G × S → W` be a slice chart of `W`. Then there are a slice
chart `ρ_P : G × P₁ → Y` of `Y` and a smooth morphism `g₁ : P₁ ⟶ S` with `f_{P₁} = f_S ∘ g₁` and
`D_{P₁} = g₁⁻¹(D_S)_red`, such that `g ∘ ρ_P = ρ ∘ (id × g₁)`, `ρ_P` is surjective if `ρ` is,
`ι^* ρ_P^* g^* ℐ = g₁^* ι^* ρ^* ℐ` for every ideal sheaf `ℐ` on `W` (`ι : x ↦ (1, x)`), `g₁` is a
test morphism to `(S, D_S, f_S)` and `id × g₁` is a test morphism to
`(G × S, G × D_S, f_S ∘ pr_S)`, `G × P₁` carrying the boundary `G × D_{P₁}` and the morphism
`f_{P₁} ∘ pr_{P₁}`. -/
@[mmp "lem_tzn1_al_equivariant_pullback_chart_smooth"]
public theorem SliceChart.exists_pullback_of_smooth {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {G : Over (Spec (.of k))} [GrpObj G] [Smooth G.hom]
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    [ModObj G (Over.mk (f ≫ sB))]
    (g : Y ⟶ W) [Smooth g] [ModObj G (Over.mk ((g ≫ f) ≫ sB))]
    (hg : ∃ γ : Over.mk ((g ≫ f) ≫ sB) ⟶ Over.mk (f ≫ sB), γ.left = g ∧
      ModObj.smul (M := G) (X := Over.mk ((g ≫ f) ≫ sB)) ≫ γ =
        (G ◁ γ) ≫ ModObj.smul (M := G) (X := Over.mk (f ≫ sB)))
    (ρ : SliceChart G sB DB f DW) :
    ∃ (ρP : SliceChart G sB DB (g ≫ f) (DW.comap g).radical)
      (g₁ : Over.mk (ρP.fS ≫ sB) ⟶ Over.mk (ρ.fS ≫ sB)),
      Smooth g₁.left ∧ ρP.fS = g₁.left ≫ ρ.fS ∧ ρP.DS = (ρ.DS.comap g₁.left).radical ∧
      ρP.ρ.left ≫ g = (G ◁ g₁).left ≫ ρ.ρ.left ∧
      (Surjective ρ.ρ.left → Surjective ρP.ρ.left) ∧
      (∀ I : W.IdealSheafData,
        ((I.comap g).comap ρP.ρ.left).comap
            (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
              Over.mk (ρP.fS ≫ sB) ⟶ G ⊗ Over.mk (ρP.fS ≫ sB)).left =
          ((I.comap ρ.ρ.left).comap
            (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
              Over.mk (ρ.fS ≫ sB) ⟶ G ⊗ Over.mk (ρ.fS ≫ sB)).left).comap g₁.left) ∧
      IsTestMorphism sB DB ρ.fS ρ.DS sB DB ρP.fS ρP.DS g₁.left ∧
      IsTestMorphism sB DB ((snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
        (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left) sB DB
        ((snd G (Over.mk (ρP.fS ≫ sB))).left ≫ ρP.fS)
        (ρP.DS.comap (snd G (Over.mk (ρP.fS ≫ sB))).left) (G ◁ g₁).left := by
  obtain ⟨γ, hγl, hγ⟩ := hg
  haveI hsγ : Smooth γ.left := by rw [hγl]; infer_instance
  obtain ⟨P, q, pQ, hP⟩ : ∃ (P : Over (Spec (.of k))) (q : P ⟶ G ⊗ Over.mk (ρ.fS ≫ sB))
      (pQ : P ⟶ Over.mk ((g ≫ f) ≫ sB)), IsPullback q pQ ρ.ρ γ :=
    ⟨_, _, _, IsPullback.of_hasPullback ρ.ρ γ⟩
  obtain ⟨P₁, i, hP₁⟩ : ∃ (P₁ : Over (Spec (.of k))) (i : P₁ ⟶ P),
      IsPullback i (toUnit P₁) (q ≫ fst G (Over.mk (ρ.fS ≫ sB))) MonObj.one := by
    refine ⟨Limits.pullback (q ≫ fst G (Over.mk (ρ.fS ≫ sB))) MonObj.one,
      Limits.pullback.fst _ _, ?_⟩
    have := IsPullback.of_hasPullback (q ≫ fst G (Over.mk (ρ.fS ≫ sB))) MonObj.one
    rwa [show Limits.pullback.snd (q ≫ fst G (Over.mk (ρ.fS ≫ sB))) MonObj.one = toUnit _ from
      Subsingleton.elim _ _] at this
  obtain ⟨a, ρQ, ha, hét, heq, hpb, hunit, hsurj, hsm, hideal⟩ :=
    exists_etale_isPullback_whiskerLeft_of_isPullback G γ hγ ρ.ρ ρ.smul_comp q pQ hP i hP₁
  have hsa : Smooth a.left := (hsm hsγ).2
  have hsGa : Smooth (G ◁ a).left := (hsm hsγ).1
  obtain ⟨fS, hfS⟩ : ∃ fS : P₁.left ⟶ B, fS = a.left ≫ ρ.fS := ⟨_, rfl⟩
  let κ : Over.mk (fS ≫ sB) ≅ P₁ := Over.isoMk (Iso.refl _) (by
    have := Over.w a
    simp only [Over.mk_hom] at this ⊢
    simp [hfS, this])
  have hκl : κ.hom.left = 𝟙 _ := rfl
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : Over.mk (fS ≫ sB) ⟶ Over.mk (ρ.fS ≫ sB), g₁ = κ.hom ≫ a := ⟨_, rfl⟩
  have hg1l : g₁.left = a.left := by rw [hg₁, Over.comp_left, hκl, Category.id_comp]
  obtain ⟨ρP₀, hρP⟩ : ∃ ρP₀ : G ⊗ Over.mk (fS ≫ sB) ⟶ Over.mk ((g ≫ f) ≫ sB),
      ρP₀ = G ◁ κ.hom ≫ ρQ := ⟨_, rfl⟩
  obtain ⟨DS, hDS⟩ : ∃ DS : P₁.left.IdealSheafData, DS = (ρ.DS.comap g₁.left).radical :=
    ⟨_, rfl⟩
  have hlog : IsLogSmoothOver sB DB fS DS := by
    rw [hfS, hDS, hg1l]
    exact ρ.isLogSmoothOver.comp_of_smooth a.left
  haveI : IsIso (G ◁ κ.hom) := inferInstance
  haveI : IsIso (G ◁ κ.hom).left := inferInstance
  have hét' : Etale ρP₀.left := by
    rw [hρP, Over.comp_left]
    infer_instance
  have hsmul : (α_ G G (Over.mk (fS ≫ sB))).inv ≫
      (MonObj.mul ▷ Over.mk (fS ≫ sB)) ≫ ρP₀ =
      (G ◁ ρP₀) ≫ ModObj.smul (M := G) (X := Over.mk ((g ≫ f) ≫ sB)) := by
    rw [hρP, reassoc_of% (transl_whiskerLeft' G κ.hom), heq, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
  have hρPγ : ρP₀ ≫ γ = G ◁ g₁ ≫ ρ.ρ := by
    rw [hρP, hg₁, Category.assoc, hpb.w, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  have hρPγl : ρP₀.left ≫ g = (G ◁ g₁).left ≫ ρ.ρ.left := by
    have := congrArg Over.Hom.left hρPγ
    simp only [Over.comp_left] at this
    rw [hγl] at this
    exact this
  have hsndL : (G ◁ g₁).left ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left =
      (snd G (Over.mk (fS ≫ sB))).left ≫ g₁.left := by
    rw [← Over.comp_left, ← Over.comp_left, whiskerLeft_snd]
  have hcomp : ρP₀.left ≫ g ≫ f = (snd G (Over.mk (fS ≫ sB))).left ≫ fS := by
    rw [← Category.assoc, hρPγl, Category.assoc, ρ.comp_eq, ← Category.assoc, hsndL,
      Category.assoc, hg1l, hfS]
  haveI hsm1 : Smooth (snd G (Over.mk (fS ≫ sB))).left :=
    Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux _ _
  haveI : Smooth ρP₀.left := inferInstance
  have hDsnd : ((ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left).comap (G ◁ g₁).left).radical =
      DS.comap (snd G (Over.mk (fS ≫ sB))).left := by
    rw [← Scheme.IdealSheafData.comap_comp, hsndL, Scheme.IdealSheafData.comap_comp, hDS,
      radical_comap_of_smooth']
  have hcomap : ((DW.comap g).radical).comap ρP₀.left =
      DS.comap (snd G (Over.mk (fS ≫ sB))).left := by
    rw [radical_comap_of_smooth', ← Scheme.IdealSheafData.comap_comp, hρPγl,
      Scheme.IdealSheafData.comap_comp, ρ.comap_eq]
    exact hDsnd
  have hsg1 : Smooth g₁.left := by rw [hg1l]; exact hsa
  have hG1 : G ◁ g₁ = G ◁ κ.hom ≫ G ◁ a := by rw [hg₁, MonoidalCategory.whiskerLeft_comp]
  haveI : Smooth (G ◁ g₁).left := by
    rw [hG1, Over.comp_left]
    infer_instance
  have hunit1 : lift (toUnit (Over.mk (fS ≫ sB)) ≫ MonObj.one) (𝟙 _) ≫ G ◁ κ.hom =
      κ.hom ≫ lift (toUnit P₁ ≫ MonObj.one) (𝟙 _) := by
    apply hom_ext <;> simp
  refine ⟨⟨P₁.left, fS, DS, hlog, ρP₀, hét', hsmul, hcomp, hcomap⟩, g₁, hsg1,
    hfS.trans (by rw [hg1l]), hDS, hρPγl, ?_, ?_, ?_, ?_⟩
  · intro h
    show Surjective ρP₀.left
    rw [hρP, Over.comp_left]
    have := hsurj h
    infer_instance
  · intro I
    have key := hideal I
    rw [hγl] at key
    have e1 : lift (toUnit (Over.mk (fS ≫ sB)) ≫ MonObj.one) (𝟙 _) ≫ ρP₀ =
        κ.hom ≫ lift (toUnit P₁ ≫ MonObj.one) (𝟙 _) ≫ ρQ := by
      rw [hρP, ← Category.assoc, hunit1]
      exact Category.assoc _ _ _
    have e1l := congrArg Over.Hom.left e1
    simp only [Over.comp_left, hκl, Category.id_comp] at e1l
    have e2 : (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
        Over.mk (fS ≫ sB) ⟶ G ⊗ Over.mk (fS ≫ sB)).left ≫ ρP₀.left ≫ g =
        (lift (toUnit P₁ ≫ MonObj.one) (𝟙 _)).left ≫ ρQ.left ≫ g := by
      rw [← Category.assoc, e1l, Category.assoc]
    simp only [← Scheme.IdealSheafData.comap_comp] at key ⊢
    show I.comap ((lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
        Over.mk (fS ≫ sB) ⟶ G ⊗ Over.mk (fS ≫ sB)).left ≫ ρP₀.left ≫ g) = _
    rw [e2, hg1l]
    exact key
  · exact isTestMorphism_of_smooth_aux g₁.left fS DS (hfS.trans (by rw [hg1l])) hDS
  · refine isTestMorphism_of_smooth_aux (G ◁ g₁).left
      ((snd G (Over.mk (fS ≫ sB))).left ≫ fS) (DS.comap (snd G (Over.mk (fS ≫ sB))).left)
      ?_ hDsnd.symm
    rw [← Category.assoc, hsndL, Category.assoc, hg1l, hfS]

end MMP

end
