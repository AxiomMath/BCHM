module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Defs
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.SmoothPullbackCommute
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.PullbackFibreProduct
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
# Pulled-back slice charts: the base change case

Let a torus `T` act on a `B`-scheme `(W, D_W, f)`, let `β : (B'', D'') ⟶ (B, D_B)` be a base
modification and `(W'', D_{W''}, f'')`, with `g : W'' ⟶ W`, the base change of `W` along `β`
(`IsNormalizedBaseChange`), and suppose that `T` acts on the `B''`-scheme `W''` (`IsLogAction`)
with `g` equivariant. Let `ρ : T × S ⟶ W` be a slice chart of `(W, T)` (`SliceChart`) and
`(S'', D_{S''}, f_{S''})`, with `g₁ : S'' ⟶ S`, the base change of `(S, D_S, f_S)` along `β`. Then
`S''` carries a slice chart `ρ_P : T × S'' ⟶ W''` of `(W'', T)` with `g ∘ ρ_P = ρ ∘ (id_T × g₁)`,
surjective if `ρ` is, and with `ι^* ρ_P^* g^* 𝓘 = g₁^* ι^* ρ^* 𝓘` for every ideal `𝓘 ⊆ 𝒪_W`,
where `ι` denotes the unit sections `x ↦ (1, x)`. Moreover `T × S''`, with the projection
`id_T × g₁`, the morphism `f_{S''} ∘ pr_{S''}` and the boundary `T × D_{S''}`, is the base change
of `(T × S, T × D_S, f_S ∘ pr_S)` along `β`.

The proof identifies `(T × S) ×_W W''` with `T × S''`: both are base changes of `T × S` along
`β`, since base change along a base modification commutes with the smooth morphisms `ρ` and
`pr_S`; the chart is then the pull-back of `ρ` along the equivariant morphism `g`.

## Main results

* `SliceChart.exists_comap_of_isNormalizedBaseChange`: the slice chart `ρ_P` on the base change
  `S''` of the slice, together with its compatibilities with `ρ` and `g`.

## Implementation notes

* As in `SliceChart`, the torus is a monoid object `G` of `Over (Spec k)`. The argument splits the
  fibre product `(G × S) ×_W W''` by the action, which needs inverses, so `G` is required to be a
  group object: the monoid structure `m` is assumed to come from a `CategoryTheory.GrpObj`
  structure. The torus is smooth over `k`, and `G` is assumed smooth, so that `G × D_{S''}` is
  reduced and `pr_S` is smooth.
* The slice chart `ρ_P` has slice `S''` itself; it is given by its fields: log smoothness of
  `(S'', D_{S''}, f_{S''})`, the morphism `ρ_P : G ⊗ S'' ⟶ W''` of `k`-schemes, étaleness,
  equivariance, `f'' ∘ ρ_P = f_{S''} ∘ pr_{S''}` and `ρ_P⁻¹(D_{W''}) = G × D_{S''}`, exactly the
  fields of `SliceChart`.
* `id_T × g₁` is `G ◁ γ₁` for the morphism `γ₁` of `k`-schemes with underlying morphism `g₁`;
  equivariance of `g` is a morphism of `k`-schemes over `g` intertwining the two actions.
* Preimages of ideals are `AlgebraicGeometry.Scheme.IdealSheafData.comap`.
* Włodarczyk and Abramovich–Karu assume that `(W, D_W, f)` is log smooth and that the action
  of `T` on `W` is an action on the log scheme; the argument uses neither, only the action of
  `T` on `W''` over `B''`.
* Włodarczyk and Abramovich–Karu work over `ℂ`; as for `IsNormalizedBaseChange.isLogSmoothOver`,
  the base field is algebraically closed of characteristic `0`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

section Aux

open Limits MonObj

/-- Two base changes of the same `(W, D_W, f)` along `β` are isomorphic over `W` and `B''`. -/
private theorem bc_exists_iso {B W B'' W₁ W₂ : Scheme.{u}} {f : W ⟶ B}
    {DW DW' : W.IdealSheafData} {β : B'' ⟶ B} {D'' : Mori.Divisor B''}
    {g₁ : W₁ ⟶ W} {f₁ : W₁ ⟶ B''} {E₁ : W₁.IdealSheafData}
    {g₂ : W₂ ⟶ W} {f₂ : W₂ ⟶ B''} {E₂ : W₂.IdealSheafData}
    (h₁ : IsNormalizedBaseChange f DW β D'' g₁ f₁ E₁)
    (h₂ : IsNormalizedBaseChange f DW' β D'' g₂ f₂ E₂) :
    ∃ e : W₁ ≅ W₂, e.hom ≫ g₂ = g₁ ∧ e.hom ≫ f₂ = f₁ := by
  obtain ⟨hqc, e1, hg1, hf1, -⟩ := h₁
  obtain ⟨_, e2, hg2, hf2, -⟩ := h₂
  refine ⟨e1 ≪≫ e2.symm, ?_, ?_⟩
  · rw [← hg1, ← hg2]; simp
  · rw [← hf1, ← hf2]; simp

/-- Transport of a base change along an isomorphism of the base-changed scheme. -/
private theorem bc_transport {B W B'' W₂ W'' : Scheme.{u}} {f : W ⟶ B}
    {DW : W.IdealSheafData} {β : B'' ⟶ B} {D'' : Mori.Divisor B''}
    {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'') (e : W₂ ≅ W'')
    (DW₁ : W.IdealSheafData) {g₂ : W₂ ⟶ W} {f₂ : W₂ ⟶ B''}
    (hg : e.hom ≫ g = g₂) (hf : e.hom ≫ f'' = f₂) :
    IsNormalizedBaseChange f DW₁ β D'' g₂ f₂ (Scheme.IdealSheafData.vanishingIdeal
      (DW₁.support.preimage g₂.continuous ⊔ D''.supp.preimage f₂.continuous)) := by
  obtain ⟨hqc, e0, h1, h2, -⟩ := hbc
  subst hg hf
  exact ⟨hqc, e ≪≫ e0, by simpa using h1, by simpa using h2, rfl⟩

/-- The fibre of `fst : G ⊗ X ⟶ G` over the unit is `X`. -/
private theorem isPullback_unit_fst {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G : C) [MonObj G] (X : C) :
    IsPullback (lift (toUnit X ≫ η[G]) (𝟙 X)) (toUnit X) (fst G X) η[G] := by
  have w : lift (toUnit X ≫ η[G]) (𝟙 X) ≫ fst G X = toUnit X ≫ η[G] := by simp
  refine IsPullback.of_isLimit' ⟨w⟩
    (Limits.PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ snd G X) ?_ ?_ ?_)
  · intro s
    have h1 := s.condition
    apply hom_ext
    · simp only [Category.assoc, lift_fst]
      have e : s.fst ≫ snd G X ≫ toUnit X = s.snd := Subsingleton.elim _ _
      rw [reassoc_of% e]
      exact h1.symm
    · simp
  · intro s
    exact Subsingleton.elim _ _
  · intro s m h1 h2
    rw [← h1]
    simp

private theorem mul_one_pt' {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {M : C} [MonObj M] {A : C} (b : A ⟶ M) :
    lift b (toUnit A ≫ η[M]) ≫ μ[M] = b := by
  have h : M ◁ η[M] ≫ μ[M] = (ρ_ M).hom := MonObj.mul_one M
  have : lift b (toUnit A ≫ η[M]) = b ≫ (ρ_ M).inv ≫ M ◁ η[M] := by
    ext <;> simp
  rw [this]; simp [h]

private theorem transl_whiskerLeft {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G : C) [MonObj G] {S T : C} (h : S ⟶ T) :
    (α_ G G S).inv ≫ μ[G] ▷ S ≫ G ◁ h = G ◁ (G ◁ h) ≫ (α_ G G T).inv ≫ μ[G] ▷ T := by
  rw [← whisker_exchange, ← associator_inv_naturality_right_assoc]

private theorem unit_transl {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G : C) [MonObj G] (T : C) :
    G ◁ lift (toUnit T ≫ η[G]) (𝟙 T) ≫ (α_ G G T).inv ≫ μ[G] ▷ T = 𝟙 _ := by
  have hα : (α_ G G T).inv =
      lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _) := by
    ext <;> simp
  have h2 : G ◁ lift (toUnit T ≫ η[G]) (𝟙 T) ≫ lift (fst G (G ⊗ T)) (snd G (G ⊗ T) ≫ fst G T)
      = lift (fst G T) (toUnit _ ≫ η[G]) := by
    ext <;> simp
  apply hom_ext
  · rw [hα]
    simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc]
    rw [← Category.assoc, h2]
    simpa using mul_one_pt' (fst G T)
  · rw [hα]; simp

private theorem comap_vanishingIdeal_preimage {X Y : Scheme.{u}} (h : X ⟶ Y) [Smooth h]
    (T : TopologicalSpace.Closeds Y) :
    (Scheme.IdealSheafData.vanishingIdeal T).comap h =
      Scheme.IdealSheafData.vanishingIdeal (T.preimage h.continuous) :=
  Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth h T _ rfl

private theorem exists_chart_aux {Z B'' : Scheme.{u}} (G : Over Z) [GrpObj G]
    {Y X S0 S1 P : Over Z} [ModObj G Y] [ModObj G X] (φ : Y ⟶ X)
    (hφ : γ[G, Y] ≫ φ = G ◁ φ ≫ γ[G, X])
    (ρ : G ⊗ S0 ⟶ X) [Etale ρ.left]
    (hρ : (α_ G G S0).inv ≫ μ[G] ▷ S0 ≫ ρ = G ◁ ρ ≫ γ[G, X])
    (γ₁ : S1 ⟶ S0) (q : P ⟶ G ⊗ S0) (pQ : P ⟶ Y) (hP : IsPullback q pQ ρ φ)
    (θ : G ⊗ S1 ≅ P) (hθ : θ.hom ≫ q = G ◁ γ₁)
    (f'' : Y.left ⟶ B'') (fS : S1.left ⟶ B'')
    (hact : (γ[G, Y]).left ≫ f'' = (snd G Y).left ≫ f'')
    (hf : θ.hom.left ≫ pQ.left ≫ f'' = (snd G S1).left ≫ fS) :
    ∃ ρP : G ⊗ S1 ⟶ Y, Etale ρP.left ∧
      (α_ G G S1).inv ≫ μ[G] ▷ S1 ≫ ρP = G ◁ ρP ≫ γ[G, Y] ∧
      ρP.left ≫ f'' = (snd G S1).left ≫ fS ∧
      ρP ≫ φ = G ◁ γ₁ ≫ ρ ∧
      (Surjective ρ.left → Surjective ρP.left) := by
  obtain ⟨P₁, i, hP₁⟩ : ∃ (P₁ : Over Z) (i : P₁ ⟶ P),
      IsPullback i (toUnit P₁) (q ≫ fst G S0) η[G] := by
    refine ⟨Limits.pullback (q ≫ fst G S0) η[G], Limits.pullback.fst _ _, ?_⟩
    have := IsPullback.of_hasPullback (q ≫ fst G S0) η[G]
    rwa [show Limits.pullback.snd (q ≫ fst G S0) η[G] = toUnit _ from
      Subsingleton.elim _ _] at this
  obtain ⟨a, ρQ, ha, hét, heq, hpb, hunit, hsurj, -, -⟩ :=
    exists_etale_isPullback_whiskerLeft_of_isPullback G φ hφ ρ hρ q pQ hP i hP₁
  have hfst : θ.hom ≫ q ≫ fst G S0 = fst G S1 := by
    rw [← Category.assoc, hθ]; simp
  have hQ : IsPullback (lift (toUnit S1 ≫ η[G]) (𝟙 S1) ≫ θ.hom) (toUnit S1) (q ≫ fst G S0)
      η[G] := by
    refine (isPullback_unit_fst G S1).of_iso (Iso.refl _) θ (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simpa using hfst.symm
    · simp
  let κ : P₁ ≅ S1 := hP₁.isoIsPullback _ _ hQ
  have hκ : κ.hom ≫ lift (toUnit S1 ≫ η[G]) (𝟙 S1) ≫ θ.hom = i :=
    hP₁.isoIsPullback_hom_fst _ _ hQ
  have hκ' : κ.inv ≫ i = lift (toUnit S1 ≫ η[G]) (𝟙 S1) ≫ θ.hom := by
    rw [← hκ]; simp
  have hu1snd : lift (toUnit S1 ≫ η[G]) (𝟙 S1) ≫ snd G S1 = 𝟙 S1 := by simp
  have hρQ : ρQ = G ◁ (i ≫ pQ) ≫ γ[G, Y] := by
    calc ρQ = (G ◁ lift (toUnit P₁ ≫ η[G]) (𝟙 P₁) ≫ (α_ G G P₁).inv ≫ μ[G] ▷ P₁) ≫ ρQ := by
          rw [unit_transl, Category.id_comp]
      _ = G ◁ lift (toUnit P₁ ≫ η[G]) (𝟙 P₁) ≫ G ◁ ρQ ≫ γ[G, Y] := by
          simp only [Category.assoc]; rw [heq]
      _ = G ◁ (lift (toUnit P₁ ≫ η[G]) (𝟙 P₁) ≫ ρQ) ≫ γ[G, Y] := by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = _ := by rw [hunit]
  have hρP : G ◁ κ.inv ≫ ρQ =
      G ◁ (lift (toUnit S1 ≫ η[G]) (𝟙 S1) ≫ θ.hom ≫ pQ) ≫ γ[G, Y] := by
    rw [hρQ, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← Category.assoc, hκ',
      Category.assoc]
  refine ⟨G ◁ κ.inv ≫ ρQ, ?_, ?_, ?_, ?_, ?_⟩
  · haveI : IsIso (G ◁ κ.inv) := inferInstance
    haveI : IsIso (G ◁ κ.inv).left := inferInstance
    rw [Over.comp_left]
    infer_instance
  · rw [reassoc_of% (transl_whiskerLeft G κ.inv), heq, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  · rw [hρP]
    simp only [Over.comp_left, Category.assoc]
    rw [hact, ← Category.assoc (G ◁ _).left, ← Over.comp_left, whiskerLeft_snd]
    simp only [Over.comp_left, Category.assoc]
    have h1 : (lift (toUnit S1 ≫ η[G]) (𝟙 S1)).left ≫ θ.hom.left ≫ pQ.left ≫ f'' = fS := by
      rw [hf, ← Category.assoc, ← Over.comp_left, hu1snd]; simp
    rw [h1]
  · rw [Category.assoc, hpb.w, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    congr 2
    rw [← ha, ← Category.assoc, ← Category.assoc, hκ']
    simp [hθ]
  · intro h
    rw [Over.comp_left]
    haveI : IsIso (G ◁ κ.inv) := inferInstance
    haveI : IsIso (G ◁ κ.inv).left := inferInstance
    have := hsurj h
    infer_instance

end Aux

/-- **Pulled-back slice charts, the base change case.** Let `β : (B'', D'') ⟶ (B, D_B)` be a base
modification over an algebraically closed field `k` of characteristic `0`, let
`(W'', D_{W''}, f'')` with `g : W'' ⟶ W` be the base change of `(W, D_W, f)` along `β`, and let the
smooth group `k`-scheme `G` act on `W` and on the `B''`-scheme `(W'', D_{W''}, f'')`, with `g`
equivariant. Let `ρ : G × S ⟶ W` be a slice chart of `W` and `(S'', D_{S''}, f_{S''})` with
`g₁ : S'' ⟶ S` the base change of `(S, D_S, f_S)` along `β`. Then `(S'', D_{S''}, f_{S''})` is log
smooth and there is a slice chart `ρ_P : G × S'' ⟶ W''` of `W''` (an étale, equivariant morphism
with `f'' ∘ ρ_P = f_{S''} ∘ pr` and `ρ_P⁻¹(D_{W''}) = G × D_{S''}`) such that
`g ∘ ρ_P = ρ ∘ (id_G × g₁)`, `ρ_P` is surjective if `ρ` is, `ι^* ρ_P^* g^* 𝓘 = g₁^* ι^* ρ^* 𝓘` for
every ideal `𝓘` on `W` (`ι` the unit sections `x ↦ (1, x)`), and `G × S''`, with `id_G × g₁`,
`f_{S''} ∘ pr` and `G × D_{S''}`, is the base change of `(G × S, G × D_S, f_S ∘ pr)` along `β`. -/
@[mmp "lem_tzn1_al_equivariant_pullback_chart_base_change"]
public theorem SliceChart.exists_comap_of_isNormalizedBaseChange {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W B'' W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D'' : Mori.Divisor B''}
    {β : B'' ⟶ B} (hβ : IsBaseModification sB sB'' DB D'' β)
    -- the group `G`, acting on `W` and on `W''`
    {G : Over (Spec (.of k))} [m : MonObj G] (hG : ∃ gG : GrpObj G, gG.toMonObj = m)
    [Smooth G.hom]
    {f : W ⟶ B} {DW : W.IdealSheafData} [ModObj G (Over.mk (f ≫ sB))]
    {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData} [ModObj G (Over.mk (f'' ≫ sB''))]
    -- `W''` with `g` is the base change of `W` along `β`
    {g : W'' ⟶ W} (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'')
    (hact'' : IsLogAction G sB'' f'' DW'')
    (hγ : ∃ γ : Over.mk (f'' ≫ sB'') ⟶ Over.mk (f ≫ sB),
      γ.left = g ∧ ModObj.smul (M := G) (X := Over.mk (f'' ≫ sB'')) ≫ γ =
        (G ◁ γ) ≫ ModObj.smul (M := G) (X := Over.mk (f ≫ sB)))
    -- the slice chart `ρ` of `W` and the base change `S''` of its slice
    (ρ : SliceChart G sB DB f DW) {S'' : Scheme.{u}} {g₁ : S'' ⟶ ρ.S} {fS'' : S'' ⟶ B''}
    {DS'' : S''.IdealSheafData} (hS : IsNormalizedBaseChange ρ.fS ρ.DS β D'' g₁ fS'' DS'') :
    ∃ (γ₁ : Over.mk (fS'' ≫ sB'') ⟶ Over.mk (ρ.fS ≫ sB))
      (_ : IsLogSmoothOver sB'' D'' fS'' DS'')
      (ρP : G ⊗ Over.mk (fS'' ≫ sB'') ⟶ Over.mk (f'' ≫ sB''))
      (_ : Etale ρP.left)
      (_ : (α_ G G (Over.mk (fS'' ≫ sB''))).inv ≫ (MonObj.mul ▷ Over.mk (fS'' ≫ sB'')) ≫ ρP =
        (G ◁ ρP) ≫ ModObj.smul (M := G) (X := Over.mk (f'' ≫ sB'')))
      (_ : ρP.left ≫ f'' = (snd G (Over.mk (fS'' ≫ sB''))).left ≫ fS'')
      (_ : DW''.comap ρP.left = DS''.comap (snd G (Over.mk (fS'' ≫ sB''))).left),
      γ₁.left = g₁ ∧
      ρP.left ≫ g = (G ◁ γ₁).left ≫ ρ.ρ.left ∧
      (Surjective ρ.ρ.left → Surjective ρP.left) ∧
      (∀ I : W.IdealSheafData,
        ((I.comap g).comap ρP.left).comap
            (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (fS'' ≫ sB'') ⟶ G ⊗ _).left =
          ((I.comap ρ.ρ.left).comap
            (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ G ⊗ _).left).comap g₁) ∧
      IsNormalizedBaseChange ((snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
        (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left) β D'' (G ◁ γ₁).left
        ((snd G (Over.mk (fS'' ≫ sB''))).left ≫ fS'')
        (DS''.comap (snd G (Over.mk (fS'' ≫ sB''))).left) := by
  obtain ⟨gG, rfl⟩ := hG
  obtain ⟨γ, rfl, hγ⟩ := hγ
  have hg₁f : g₁ ≫ ρ.fS = fS'' ≫ β := by
    obtain ⟨_, e, hg, hf, -⟩ := hS
    rw [← hg, ← hf]
    simp only [Category.assoc]
    rw [Limits.pullback.condition]
  have hgf : g₁ ≫ ρ.fS ≫ sB = fS'' ≫ sB'' := by
    rw [← Category.assoc, hg₁f, Category.assoc, hβ.comp_eq]
  let γ₁ : Over.mk (fS'' ≫ sB'') ⟶ Over.mk (ρ.fS ≫ sB) := Over.homMk g₁ hgf
  have hlog : IsLogSmoothOver sB'' D'' fS'' DS'' := hS.isLogSmoothOver ρ.isLogSmoothOver hβ
  obtain ⟨P, q, pQ, hP⟩ : ∃ (P : Over (Spec (.of k))) (q : P ⟶ G ⊗ Over.mk (ρ.fS ≫ sB))
      (pQ : P ⟶ Over.mk (f'' ≫ sB'')), IsPullback q pQ ρ.ρ γ :=
    ⟨_, _, _, IsPullback.of_hasPullback ρ.ρ γ⟩
  have hPL : IsPullback q.left pQ.left ρ.ρ.left γ.left := hP.map (Over.forget _)
  have hB := hbc.pullback_of_smooth ρ.ρ.left
  rw [ρ.comp_eq] at hB
  have hP' := bc_transport hB hPL.isoPullback (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left)
    (g₂ := q.left) (f₂ := pQ.left ≫ f'') (by simp) (by simp)
  haveI hsm : Smooth (snd G (Over.mk (fS'' ≫ sB''))).left :=
    Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux _ _
  haveI hsm0 : Smooth (snd G (Over.mk (ρ.fS ≫ sB))).left :=
    Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux _ _
  have hA := hS.pullback_of_smooth (snd G (Over.mk (ρ.fS ≫ sB))).left
  have hpbS : IsPullback (G ◁ γ₁).left (snd G (Over.mk (fS'' ≫ sB''))).left
      (snd G (Over.mk (ρ.fS ≫ sB))).left g₁ :=
    Helpers_lem_tzn1_qt_normalized_blowup_action.isPullback_whiskerLeft_left_aux G γ₁
  have hA' := bc_transport hA hpbS.isoPullback (ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left)
    (g₂ := (G ◁ γ₁).left) (f₂ := (snd G (Over.mk (fS'' ≫ sB''))).left ≫ fS'')
    hpbS.isoPullback_hom_fst (by rw [← Category.assoc, hpbS.isoPullback_hom_snd])
  obtain ⟨e, he1, he2⟩ := bc_exists_iso hA' hP'
  let θ : G ⊗ Over.mk (fS'' ≫ sB'') ≅ P := Over.isoMk e (by
    rw [← Over.w q, ← Category.assoc, he1]
    exact Over.w (G ◁ γ₁))
  have hθ : θ.hom ≫ q = G ◁ γ₁ := by
    exact Over.OverMorphism.ext (by simpa [θ] using he1)
  obtain ⟨ρP, hét, hequiv, hfcomp, hρPγ, hsurj⟩ := exists_chart_aux G γ hγ ρ.ρ ρ.smul_comp γ₁ q pQ
    hP θ hθ f'' fS'' hact''.smul_comp (by simpa [θ] using he2)
  have hρPγ' : ρP.left ≫ γ.left = (G ◁ γ₁).left ≫ ρ.ρ.left := by
    simpa using congrArg Over.Hom.left hρPγ
  obtain ⟨_, _, _, _, hDW''⟩ := hbc
  obtain ⟨_, _, _, _, hDS''⟩ := hS
  have hsupp : ∀ y, ρ.ρ.left y ∈ DW.support ↔
      (snd G (Over.mk (ρ.fS ≫ sB))).left y ∈ ρ.DS.support := by
    intro y
    have := Iff.of_eq (congrArg (fun I : (G ⊗ Over.mk (ρ.fS ≫ sB)).left.IdealSheafData =>
      y ∈ I.support) ρ.comap_eq)
    rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap] at this
    exact this
  have hcomm : ∀ x, g₁ ((snd G (Over.mk (fS'' ≫ sB''))).left x) =
      (snd G (Over.mk (ρ.fS ≫ sB))).left ((G ◁ γ₁).left x) := by
    intro x
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hpbS.w]
  have hρPx : ∀ x, γ.left (ρP.left x) = ρ.ρ.left ((G ◁ γ₁).left x) := by
    intro x
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hρPγ']
  have hfx : ∀ x, f'' (ρP.left x) = fS'' ((snd G (Over.mk (fS'' ≫ sB''))).left x) := by
    intro x
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hfcomp]
  have hbdry : DW''.comap ρP.left = DS''.comap (snd G (Over.mk (fS'' ≫ sB''))).left := by
    rw [hDW'', hDS'']
    rw [comap_vanishingIdeal_preimage ρP.left, comap_vanishingIdeal_preimage]
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    ext x
    simp only [TopologicalSpace.Closeds.coe_sup, Set.mem_union, TopologicalSpace.Closeds.coe_preimage,
      Set.mem_preimage, SetLike.mem_coe]
    rw [hρPx, hfx, hcomm, hsupp]
  have hbd5 : DS''.comap (snd G (Over.mk (fS'' ≫ sB''))).left =
      Scheme.IdealSheafData.vanishingIdeal
        ((ρ.DS.comap (snd G (Over.mk (ρ.fS ≫ sB))).left).support.preimage
            (G ◁ γ₁).left.continuous ⊔
          D''.supp.preimage ((snd G (Over.mk (fS'' ≫ sB''))).left ≫ fS'').continuous) := by
    rw [hDS'', comap_vanishingIdeal_preimage]
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    ext x
    simp only [TopologicalSpace.Closeds.coe_sup, Set.mem_union, TopologicalSpace.Closeds.coe_preimage,
      Set.mem_preimage, SetLike.mem_coe]
    rw [Scheme.IdealSheafData.support_comap, hcomm]
    exact Iff.rfl
  have hunitnat : lift (toUnit (Over.mk (fS'' ≫ sB'')) ≫ MonObj.one) (𝟙 _) ≫ G ◁ γ₁ =
      γ₁ ≫ lift (toUnit (Over.mk (ρ.fS ≫ sB)) ≫ MonObj.one) (𝟙 _) := by
    apply hom_ext <;> simp
  have hideal : ∀ I : W.IdealSheafData,
      ((I.comap γ.left).comap ρP.left).comap
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (fS'' ≫ sB'') ⟶ G ⊗ _).left =
        ((I.comap ρ.ρ.left).comap
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ G ⊗ _).left).comap g₁ := by
    intro I
    simp only [← Scheme.IdealSheafData.comap_comp]
    congr 1
    rw [hρPγ', ← Category.assoc, ← Over.comp_left, hunitnat, Over.comp_left, Category.assoc]
    rfl
  refine ⟨γ₁, hlog, ρP, hét, hequiv, hfcomp, hbdry, rfl, hρPγ', hsurj, hideal, ?_⟩
  rw [hbd5]
  exact hA'

end MMP

end
