module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.PullbackFibreProduct
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback

/-!
# Slice charts on equivariant étale covers

Let a torus `T` act on a `B`-scheme `(X, D_X, f_X)`, let `ρ : T × S → X` be a slice chart
(`SliceChart`) and let `p_j : P_j → X` be `T`-equivariant étale morphisms which are jointly
surjective, `P_j` carrying the boundary `p_j⁻¹(D_X)` and the structure morphism `f_X ∘ p_j`. Then
the fibre product `(T × S) ×_X P_j`, with the diagonal action, is `T`-equivariantly isomorphic to
`T × F_j`, where `F_j` is the fibre over `1` of its composite map to `T`; under this isomorphism
the projection to `T × S` is `id × g_j` for an étale `g_j : F_j → S`, the `g_j` are jointly
surjective, and with the boundary `g_j⁻¹(D_S)` on `F_j` the projection `ρ_j : T × F_j → P_j` is a
slice chart of `(P_j, T)`. Moreover `ι^* ρ_j^* p_j^* J = g_j^* ι^* ρ^* J` for every ideal
`J ⊆ 𝒪_X`, `ι` denoting the unit sections `x ↦ (1, x)`.

## Main results

* `SliceChart.exists_sliceChart_of_etale_cover`: the slice charts `ρ_j` of the `P_j` and the
  étale, jointly surjective `g_j : F_j → S`.

## Implementation notes

* As in `SliceChart`, the acting object is a group object `G` of `Over (Spec k)`; the case treated
  in [Wlodarczyk2023] is the split torus. Products are tensor products in `Over (Spec k)`.
* The `T`-equivariant isomorphism `T × F_j ≅ (T × S) ×_X P_j`, under which the projections are
  `id × g_j` and `ρ_j`, is expressed by saying that the square formed by `ρ_j`, `id × g_j`, `p_j`
  and `ρ` is a pullback square (`CategoryTheory.IsPullback`); its equivariance for the diagonal
  action is automatic, `ρ_j` and `id × g_j` being equivariant. The fibre `F_j` over `1` is then
  `{1} × F_j`.
* Equivariance of `p_j` is the equation `γ_{P_j} ≫ p_j = (G ◁ p_j) ≫ γ_X`.
* The boundary of `F_j` is the reduced preimage `(D_S.comap g_j).radical`, as in
  `IsLogSmoothOver.comp_of_smooth`; `g_j` being étale, it agrees with `D_S.comap g_j`. The
  boundary of `P_j` is the scheme-theoretic preimage `D_X.comap p_j`, as in [Wlodarczyk2023];
  when `D_X` is reduced it agrees with the reduced preimage `(D_X.comap p_j).radical`, `p_j` being
  étale.
* [Wlodarczyk2023] states the ideal identity for a `T`-stable coherent ideal `J`. It holds for
  every ideal sheaf, so stability is not assumed. Likewise neither the log smoothness of `X`, nor
  that the action is an action of log `B`-schemes, nor finiteness of the index set is needed.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846][Wlodarczyk2023]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

universe u

namespace MMP

section Aux

open Limits

/-- The square `X → G ⊗ X`, `Y → G ⊗ Y` along the unit sections is cartesian. -/
private theorem isPullback_unit_section {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G : C) [MonObj G] {X Y : C} (f : X ⟶ Y) :
    IsPullback (lift (toUnit X ≫ η[G]) (𝟙 X)) f (G ◁ f) (lift (toUnit Y ≫ η[G]) (𝟙 Y)) := by
  have w : lift (toUnit X ≫ η[G]) (𝟙 X) ≫ G ◁ f = f ≫ lift (toUnit Y ≫ η[G]) (𝟙 Y) := by
    ext <;> simp
  refine IsPullback.of_isLimit' ⟨w⟩
    (Limits.PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ snd G X) ?_ ?_ ?_)
  · intro s
    have h1 := congrArg (· ≫ fst G Y) s.condition
    simp at h1
    ext
    · simp [h1]
    · simp
  · intro s
    have h1 := congrArg (· ≫ snd G Y) s.condition
    simpa using h1
  · intro s m h1 h2
    rw [← h1]
    simp

/-- If `g` is smooth, `g⁻¹(D)` of a reduced closed subscheme `D` is again reduced. -/
private theorem radical_comap_eq_comap_of_smooth {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    [IsReduced I.subscheme] (g : X ⟶ Y) [Smooth g] : (I.comap g).radical = I.comap g := by
  haveI : IsReduced (pullback g I.subschemeι) := isReduced_of_smooth (pullback.snd g I.subschemeι)
  haveI : IsReduced (I.comap g).subscheme := isReduced_of_isOpenImmersion (I.comapIso g).hom
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl).symm

private theorem transl_whiskerLeft {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G : C) [MonObj G] {S T : C} (h : S ⟶ T) :
    (α_ G G S).inv ≫ μ[G] ▷ S ≫ G ◁ h = G ◁ (G ◁ h) ≫ (α_ G G T).inv ≫ μ[G] ▷ T := by
  rw [← whisker_exchange, ← associator_inv_naturality_right_assoc]

end Aux

/-- The slice chart on a single equivariant étale morphism `p : P ⟶ X`, together with the
points of its slice over the points `s` of `S` whose image `ρ (1, s)` lies in the image of `p`. -/
private theorem exists_sliceChart_of_etale_aux {k : Type u} [Field k]
    {B X : Scheme.{u}} {G : Over (Spec (.of k))} [GrpObj G] {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : X ⟶ B} [ModObj G (Over.mk (f ≫ sB))] {DX : X.IdealSheafData}
    (ρ : SliceChart G sB DB f DX) {P : Scheme.{u}} (p : P ⟶ X)
    [Etale p] [ModObj G (Over.mk ((p ≫ f) ≫ sB))]
    (hp : γ[G, Over.mk ((p ≫ f) ≫ sB)] ≫
        (Over.homMk p : Over.mk ((p ≫ f) ≫ sB) ⟶ Over.mk (f ≫ sB)) =
      G ◁ (Over.homMk p : Over.mk ((p ≫ f) ≫ sB) ⟶ Over.mk (f ≫ sB)) ≫
        γ[G, Over.mk (f ≫ sB)]) :
    ∃ (ρP : SliceChart G sB DB (p ≫ f) (DX.comap p))
      (g : Over.mk (ρP.fS ≫ sB) ⟶ Over.mk (ρ.fS ≫ sB)),
      (Etale g.left ∧ g.left ≫ ρ.fS = ρP.fS ∧
        ρP.DS = (ρ.DS.comap g.left).radical ∧
        IsPullback ρP.ρ (G ◁ g)
          (Over.homMk p : Over.mk ((p ≫ f) ≫ sB) ⟶ Over.mk (f ≫ sB)) ρ.ρ ∧
        ∀ J : X.IdealSheafData,
          ((J.comap p).comap ρP.ρ.left).comap
              (lift (toUnit _ ≫ η[G]) (𝟙 _) : Over.mk (ρP.fS ≫ sB) ⟶ G ⊗ _).left =
            ((J.comap ρ.ρ.left).comap
              (lift (toUnit _ ≫ η[G]) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ G ⊗ _).left).comap
              g.left) ∧
      ∀ (s : ρ.S) (y : P), p y = ρ.ρ.left
          ((lift (toUnit _ ≫ η[G]) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ G ⊗ _).left s) →
        ∃ z : ρP.S, g.left z = s := by
  obtain ⟨Pb, q, pQ, hP⟩ : ∃ (Pb : Over (Spec (.of k))) (q : Pb ⟶ G ⊗ Over.mk (ρ.fS ≫ sB))
      (pQ : Pb ⟶ Over.mk ((p ≫ f) ≫ sB)),
      IsPullback q pQ ρ.ρ (Over.homMk p : Over.mk ((p ≫ f) ≫ sB) ⟶ Over.mk (f ≫ sB)) :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  obtain ⟨P₁, i, hP₁⟩ : ∃ (P₁ : Over (Spec (.of k))) (i : P₁ ⟶ Pb),
      IsPullback i (toUnit P₁) (q ≫ fst G (Over.mk (ρ.fS ≫ sB))) η[G] := by
    refine ⟨Limits.pullback (q ≫ fst G (Over.mk (ρ.fS ≫ sB))) η[G],
      Limits.pullback.fst _ _, ?_⟩
    have := IsPullback.of_hasPullback (q ≫ fst G (Over.mk (ρ.fS ≫ sB))) η[G]
    rwa [show Limits.pullback.snd (q ≫ fst G (Over.mk (ρ.fS ≫ sB))) η[G] = toUnit _ from
      Subsingleton.elim _ _] at this
  obtain ⟨a, ρQ, -, hét, heq, hpb, -, -, -, hideal⟩ :=
    exists_etale_isPullback_whiskerLeft_of_isPullback G _ hp ρ.ρ ρ.smul_comp q pQ hP i hP₁
  have hpL : IsPullback ρQ.left (G ◁ a).left p ρ.ρ.left := hpb.map (Over.forget _)
  haveI hGa : Etale (G ◁ a).left := MorphismProperty.of_isPullback (P := @Etale) hpL ‹_›
  haveI hea : Etale a.left := MorphismProperty.of_isPullback (P := @Etale)
    ((isPullback_unit_section G a).map (Over.forget _)) hGa
  obtain ⟨fS, hfS⟩ : ∃ fS : P₁.left ⟶ B, fS = a.left ≫ ρ.fS := ⟨_, rfl⟩
  let κ : Over.mk (fS ≫ sB) ≅ P₁ := Over.isoMk (Iso.refl _) (by
    have := Over.w a
    simp only [Over.mk_hom] at this ⊢
    simp [hfS, this])
  have hκl : κ.hom.left = 𝟙 _ := rfl
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : Over.mk (fS ≫ sB) ⟶ Over.mk (ρ.fS ≫ sB), g₁ = κ.hom ≫ a := ⟨_, rfl⟩
  have hg1l : g₁.left = a.left := by rw [hg₁, Over.comp_left, hκl, Category.id_comp]
  obtain ⟨ρP₀, hρP⟩ : ∃ ρP₀ : G ⊗ Over.mk (fS ≫ sB) ⟶ Over.mk ((p ≫ f) ≫ sB),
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
      (G ◁ ρP₀) ≫ ModObj.smul (M := G) (X := Over.mk ((p ≫ f) ≫ sB)) := by
    rw [hρP, reassoc_of% (transl_whiskerLeft G κ.hom), heq, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
  have hρPγ : ρP₀ ≫ (Over.homMk p : Over.mk ((p ≫ f) ≫ sB) ⟶ Over.mk (f ≫ sB)) =
      G ◁ g₁ ≫ ρ.ρ := by
    rw [hρP, hg₁, Category.assoc, hpb.w, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  have hρPγl : ρP₀.left ≫ p = (G ◁ g₁).left ≫ ρ.ρ.left := by
    have := congrArg Over.Hom.left hρPγ
    simp only [Over.comp_left, Over.homMk_left] at this
    exact this
  have hsndL : (G ◁ g₁).left ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left =
      (snd G (Over.mk (fS ≫ sB))).left ≫ g₁.left := by
    rw [← Over.comp_left, ← Over.comp_left, whiskerLeft_snd]
  have hcomp : ρP₀.left ≫ p ≫ f = (snd G (Over.mk (fS ≫ sB))).left ≫ fS := by
    rw [← Category.assoc, hρPγl, Category.assoc, ρ.comp_eq, ← Category.assoc, hsndL,
      Category.assoc, hg1l, hfS]
  haveI := ρ.isLogSmoothOver.isReduced
  haveI : Etale g₁.left := by rwa [hg1l]
  have hrad : (ρ.DS.comap g₁.left).radical = ρ.DS.comap g₁.left :=
    radical_comap_eq_comap_of_smooth ρ.DS g₁.left
  have hcomap : (DX.comap p).comap ρP₀.left = DS.comap (snd G (Over.mk (fS ≫ sB))).left := by
    rw [← Scheme.IdealSheafData.comap_comp, hρPγl, Scheme.IdealSheafData.comap_comp, ρ.comap_eq,
      ← Scheme.IdealSheafData.comap_comp, hsndL, Scheme.IdealSheafData.comap_comp, hDS, hrad]
  have hpbP : IsPullback ρP₀ (G ◁ g₁)
      (Over.homMk p : Over.mk ((p ≫ f) ≫ sB) ⟶ Over.mk (f ≫ sB)) ρ.ρ := by
    refine IsPullback.of_iso hpb (whiskerLeftIso G κ.symm) (Iso.refl _)
      (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [hρP, ← MonoidalCategory.whiskerLeft_comp_assoc]
    · simp [hg₁, ← MonoidalCategory.whiskerLeft_comp_assoc]
    · simp
    · simp
  have hunit1 : lift (toUnit (Over.mk (fS ≫ sB)) ≫ η[G]) (𝟙 _) ≫ G ◁ κ.hom =
      κ.hom ≫ lift (toUnit P₁ ≫ η[G]) (𝟙 _) := by
    apply hom_ext <;> simp
  refine ⟨⟨P₁.left, fS, DS, hlog, ρP₀, hét', hsmul, hcomp, hcomap⟩, g₁,
    ⟨inferInstance, show g₁.left ≫ ρ.fS = fS by rw [hg1l, hfS], hDS, hpbP, ?_⟩, ?_⟩
  · intro J
    have key := hideal J
    have e1 : lift (toUnit (Over.mk (fS ≫ sB)) ≫ η[G]) (𝟙 _) ≫ ρP₀ =
        κ.hom ≫ lift (toUnit P₁ ≫ η[G]) (𝟙 _) ≫ ρQ := by
      rw [hρP, ← Category.assoc, hunit1]
      exact Category.assoc _ _ _
    have e1l := congrArg Over.Hom.left e1
    simp only [Over.comp_left, hκl, Category.id_comp] at e1l
    have e2 : (lift (toUnit _ ≫ η[G]) (𝟙 _) :
        Over.mk (fS ≫ sB) ⟶ G ⊗ Over.mk (fS ≫ sB)).left ≫ ρP₀.left ≫ p =
        (lift (toUnit P₁ ≫ η[G]) (𝟙 _)).left ≫ ρQ.left ≫ p := by
      rw [← Category.assoc, e1l, Category.assoc]
    simp only [← Scheme.IdealSheafData.comap_comp, Over.homMk_left] at key ⊢
    show J.comap ((lift (toUnit _ ≫ η[G]) (𝟙 _) :
        Over.mk (fS ≫ sB) ⟶ G ⊗ Over.mk (fS ≫ sB)).left ≫ ρP₀.left ≫ p) = _
    rw [e2, hg1l]
    exact key
  · intro s y hy
    obtain ⟨w, -, hw⟩ := Scheme.exists_preimage_of_isPullback hpL y _ hy
    refine ⟨(snd G P₁).left w, ?_⟩
    show g₁.left ((snd G P₁).left w) = s
    rw [hg1l, ← Scheme.Hom.comp_apply, ← Over.comp_left, ← whiskerLeft_snd, Over.comp_left,
      Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]
    rfl

/-- **Slice charts on an equivariant étale cover.** Let `ρ : G × S → X` be a slice chart and
`p_j : P_j ⟶ X` jointly surjective, étale, `G`-equivariant morphisms, `P_j` with the boundary
`p_j⁻¹(D_X)` and the structure morphism `p_j ≫ f`. Then there are slice charts
`ρ_j : G × F_j → P_j` of `P_j` and étale morphisms `g_j : F_j ⟶ S` over `B`, jointly surjective,
such that the boundary of `F_j` is `g_j⁻¹(D_S)_red`, the square formed by `ρ_j`, `id × g_j`, `p_j`
and `ρ` is cartesian (so `G × F_j ≅ (G × S) ×_X P_j`), and `ι^* ρ_j^* p_j^* J = g_j^* ι^* ρ^* J`
for every ideal sheaf `J` on `X`, `ι` the unit sections `x ↦ (1, x)`. -/
@[mmp "prop_tzn1_al_general_case_slice_cover"]
public theorem SliceChart.exists_sliceChart_of_etale_cover {k : Type u} [Field k]
    {B X : Scheme.{u}} {G : Over (Spec (.of k))} [GrpObj G] {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : X ⟶ B} [ModObj G (Over.mk (f ≫ sB))] {DX : X.IdealSheafData}
    (ρ : SliceChart G sB DB f DX) {κ : Type*} {P : κ → Scheme.{u}} (p : ∀ j, P j ⟶ X)
    [∀ j, Etale (p j)] [∀ j, ModObj G (Over.mk ((p j ≫ f) ≫ sB))]
    (hp : ∀ j, γ[G, Over.mk ((p j ≫ f) ≫ sB)] ≫
        (Over.homMk (p j) : Over.mk ((p j ≫ f) ≫ sB) ⟶ Over.mk (f ≫ sB)) =
      G ◁ (Over.homMk (p j) : Over.mk ((p j ≫ f) ≫ sB) ⟶ Over.mk (f ≫ sB)) ≫
        γ[G, Over.mk (f ≫ sB)])
    (hsurj : ∀ x : X, ∃ j, ∃ y : P j, p j y = x) :
    ∃ (ρP : ∀ j, SliceChart G sB DB (p j ≫ f) (DX.comap (p j)))
      (g : ∀ j, Over.mk ((ρP j).fS ≫ sB) ⟶ Over.mk (ρ.fS ≫ sB)),
      (∀ j, Etale (g j).left ∧ (g j).left ≫ ρ.fS = (ρP j).fS ∧
        (ρP j).DS = (ρ.DS.comap (g j).left).radical ∧
        IsPullback (ρP j).ρ (G ◁ g j)
          (Over.homMk (p j) : Over.mk ((p j ≫ f) ≫ sB) ⟶ Over.mk (f ≫ sB)) ρ.ρ ∧
        ∀ J : X.IdealSheafData,
          ((J.comap (p j)).comap (ρP j).ρ.left).comap
              (lift (toUnit _ ≫ η[G]) (𝟙 _) : Over.mk ((ρP j).fS ≫ sB) ⟶ G ⊗ _).left =
            ((J.comap ρ.ρ.left).comap
              (lift (toUnit _ ≫ η[G]) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ G ⊗ _).left).comap
              (g j).left) ∧
      ∀ s : ρ.S, ∃ j, ∃ y : (ρP j).S, (g j).left y = s := by
  choose ρP g hg hpt using fun j => exists_sliceChart_of_etale_aux ρ (p j) (hp j)
  refine ⟨ρP, g, hg, fun s => ?_⟩
  obtain ⟨j, y, hy⟩ := hsurj (ρ.ρ.left
    ((lift (toUnit _ ≫ η[G]) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ G ⊗ _).left s))
  exact ⟨j, hpt j s y hy⟩

end MMP

end
