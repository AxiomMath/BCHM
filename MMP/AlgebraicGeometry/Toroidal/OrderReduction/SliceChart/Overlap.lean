module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback

/-!
# Overlaps of slice charts

Let `k` be a field, `B` a `k`-scheme, and let a torus `T` over `k` act on a `B`-scheme `W` with
boundary `D_W` and structure morphism `f : W → B`. Let `ρ : T × S → W` and `ρ' : T × S' → W` be
slice charts (`SliceChart`): `(S, D_S, f_S)` and `(S', D_{S'}, f_{S'})` are log smooth `B`-schemes,
and `ρ⁻¹(D_W) = T × D_S`, `ρ'⁻¹(D_W) = T × D_{S'}`. The fibre product `F = (T × S) ×_W (T × S')`,
with the diagonal action of `T`, splits as `T × F₁`, where `F₁` is the fibre over `1` of the
equivariant map `F → T × S → T`. Writing the two projections on `F₁` as `x ↦ (1, g x)` and
`x ↦ (c x, g' x)`, the projections of `T × F₁` become `(t, x) ↦ (t, g x)` and
`(t, x) ↦ (t c(x), g' x)`; the maps `g` and `g'` are étale, `F₁` with the boundary
`g⁻¹(D_S) = g'⁻¹(D_{S'})` is log smooth, and `ρ ∘ (id × g) : T × F₁ → W` is again a slice chart. If
`ρ` is surjective, so is `g'`.

## Main results

* `SliceChart.exists_overlap`: for slice charts `ρ` and `ρ'` there are a slice chart
  `ρ_F : T × F₁ → W` and morphisms `g : F₁ → S`, `g' : F₁ → S'`, `c : F₁ → T` such that the square
  with sides `id × g`, `(t, x) ↦ (t c(x), g' x)`, `ρ` and `ρ'` is cartesian.

## Implementation notes

* As in `SliceChart`, the torus `T` is replaced by an arbitrary group object `G` of the category of
  `k`-schemes `Over (Spec k)`, of which a split torus is a special case. Products are tensor
  products in `Over (Spec k)`, i.e. fibre products over `Spec k`.
* The `T`-equivariant isomorphism `T × F₁ ≅ (T × S) ×_W (T × S')` over `W`, under which the
  projections are `id × g` and `(t, x) ↦ (t c(x), g' x)`, is expressed by saying that the square
  formed by these two maps, `ρ` and `ρ'` is a pullback square (`CategoryTheory.IsPullback`). Its
  equivariance for the diagonal action is then automatic, both projections being equivariant for
  translation on the first factor.
* The scheme `F₁` is the fibre product of `S → W`, `s ↦ ρ (1, s)`, and `ρ'`; it is the fibre over
  `1` of the equivariant map `F → T`, and the cartesian square is proved on generalized points,
  using that `ρ` and `ρ'` are equivariant.
* The map `T × F₁ → W` is the chart `ρ_F` itself, `ρ_F = ρ ∘ (id × g)`, and the structure morphism
  of `F₁` over `B` is `f_S ∘ g = f_{S'} ∘ g'`.
* The boundary of `F₁` is the reduced preimage, `g⁻¹(D_S)_red = (D_S.comap g).radical`, as in
  `IsLogSmoothOver.comp_of_smooth`.
* The result holds without assuming that `W` is log smooth or that the action of `T` on `W` is an
  action of log schemes.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Limits

universe u

namespace MMP

namespace SliceOverlap

section CT

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {G : C} [GrpObj G]

/-- The slice `X ⟶ G ⊗ X`, `x ↦ (1, x)`. -/
private abbrev sec (G : C) [GrpObj G] (X : C) : X ⟶ G ⊗ X := lift (toUnit X ≫ η[G]) (𝟙 X)

private lemma hom_mul_def {A : C} (a b : A ⟶ G) : a * b = lift a b ≫ μ[G] := rfl

private lemma hom_one_def {A : C} : (1 : A ⟶ G) = toUnit A ≫ η[G] := rfl

private lemma act_mul {S W : C} [ModObj G W] (ρ : G ⊗ S ⟶ W)
    (hρ : (α_ G G S).inv ≫ μ[G] ▷ S ≫ ρ = G ◁ ρ ≫ γ[G, W]) {A : C} (a b : A ⟶ G) (s : A ⟶ S) :
    lift (a * b) s ≫ ρ = lift a (lift b s ≫ ρ) ≫ γ[G, W] := by
  have e1 : lift (a * b) s = lift a (lift b s) ≫ (α_ G G S).inv ≫ μ[G] ▷ S := by
    ext <;> simp [hom_mul_def]
  have e2 : lift a (lift b s ≫ ρ) = lift a (lift b s) ≫ G ◁ ρ := by
    ext <;> simp
  rw [e1, e2, Category.assoc, Category.assoc, hρ, Category.assoc]

private lemma act_one {S W : C} [ModObj G W] (ρ : G ⊗ S ⟶ W)
    (hρ : (α_ G G S).inv ≫ μ[G] ▷ S ≫ ρ = G ◁ ρ ≫ γ[G, W]) {A : C} (a : A ⟶ G) (s : A ⟶ S) :
    lift a s ≫ ρ = lift a (s ≫ sec G S ≫ ρ) ≫ γ[G, W] := by
  have h := act_mul ρ hρ a 1 s
  rw [_root_.mul_one] at h
  have e : lift (1 : A ⟶ G) s = s ≫ sec G S := by
    ext <;> simp [hom_one_def]
  rw [h, e, Category.assoc]

private lemma smul_smul' {W : C} [ModObj G W] {A : C} (a c : A ⟶ G) (b : A ⟶ W) :
    lift a (lift c b ≫ γ[G, W]) ≫ γ[G, W] = lift (a * c) b ≫ γ[G, W] := by
  have h := ModObj.mul_smul (M := G) W
  have h' : μ[G] ▷ W ≫ γ[G, W] = (α_ G G W).hom ≫ G ◁ γ[G, W] ≫ γ[G, W] := h
  have : lift (a * c) b = lift (lift a c) b ≫ μ[G] ▷ W := by simp [hom_mul_def]
  rw [this, Category.assoc, h']
  have e : lift (lift a c) b ≫ (α_ G G W).hom = lift a (lift c b) := by
    ext <;> simp
  rw [← Category.assoc, ← Category.assoc, e, Category.assoc]
  simp [← Category.assoc]

private lemma one_smul' {W : C} [ModObj G W] {A : C} (b : A ⟶ W) :
    lift (1 : A ⟶ G) b ≫ γ[G, W] = b := by
  have h : η[G] ▷ W ≫ γ[G, W] = (λ_ W).hom := ModObj.one_smul (M := G) W
  have : lift (1 : A ⟶ G) b = b ≫ (λ_ W).inv ≫ η[G] ▷ W := by
    ext <;> simp [hom_one_def]
  rw [this]; simp [h]

/-- The shear `(t, x) ↦ (t c(x), g'(x))`. -/
private abbrev shear {F S' : C} (G : C) [GrpObj G] (c : F ⟶ G) (g' : F ⟶ S') : G ⊗ F ⟶ G ⊗ S' :=
  lift (fst G F * (snd G F ≫ c)) (snd G F ≫ g')

private lemma lift_comp_shear {F S' A : C} (c : F ⟶ G) (g' : F ⟶ S') (a : A ⟶ G) (y : A ⟶ F) :
    lift a y ≫ shear G c g' = lift (a * (y ≫ c)) (y ≫ g') := by
  ext
  · simp only [shear, Category.assoc, lift_fst, lift_snd, MonObj.comp_mul, lift_fst_assoc,
      lift_snd_assoc]
  · simp [shear]

private lemma isPullback_whiskerLeft_shear {S S' W : C} [ModObj G W] (ρ : G ⊗ S ⟶ W)
    (ρ' : G ⊗ S' ⟶ W)
    (hρ : (α_ G G S).inv ≫ μ[G] ▷ S ≫ ρ = G ◁ ρ ≫ γ[G, W])
    (hρ' : (α_ G G S').inv ≫ μ[G] ▷ S' ≫ ρ' = G ◁ ρ' ≫ γ[G, W])
    {F₁ : C} (g : F₁ ⟶ S) (h : F₁ ⟶ G ⊗ S')
    (hp : IsPullback g h (sec G S ≫ ρ) ρ') :
    IsPullback (G ◁ g) (shear G (h ≫ fst G S') (h ≫ snd G S')) ρ ρ' := by
  have w : G ◁ g ≫ ρ = shear G (h ≫ fst G S') (h ≫ snd G S') ≫ ρ' := by
    have e : G ◁ g = lift (fst G F₁) (snd G F₁ ≫ g) := by ext <;> simp
    have e2 : lift (snd G F₁ ≫ h ≫ fst G S') (snd G F₁ ≫ h ≫ snd G S') = snd G F₁ ≫ h := by
      ext <;> simp
    rw [e, act_one ρ hρ, shear, act_mul ρ' hρ', e2]
    simp only [Category.assoc, hp.w]
  have cond : ∀ s : PullbackCone ρ ρ', (s.fst ≫ snd G S) ≫ sec G S ≫ ρ =
      lift ((s.fst ≫ fst G S)⁻¹ * (s.snd ≫ fst G S')) (s.snd ≫ snd G S') ≫ ρ' := by
    intro s
    have e2 : lift (s.snd ≫ fst G S') (s.snd ≫ snd G S') = s.snd := by ext <;> simp
    have e3 : lift (s.fst ≫ fst G S) (s.fst ≫ snd G S) = s.fst := by ext <;> simp
    have h3 : s.fst ≫ ρ = lift (s.fst ≫ fst G S) ((s.fst ≫ snd G S) ≫ sec G S ≫ ρ) ≫ γ[G, W] := by
      conv_lhs => rw [← e3]
      exact act_one ρ hρ _ _
    rw [act_mul ρ' hρ', e2, ← s.condition, h3, smul_smul', inv_mul_cancel, one_smul']
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s => lift (s.fst ≫ fst G S) (hp.lift (s.fst ≫ snd G S)
      (lift ((s.fst ≫ fst G S)⁻¹ * (s.snd ≫ fst G S')) (s.snd ≫ snd G S')) (cond s))) ?_ ?_ ?_⟩⟩
  · intro s
    have e : G ◁ g = lift (fst G F₁) (snd G F₁ ≫ g) := by ext <;> simp
    rw [e]
    ext <;> simp
  · intro s
    rw [lift_comp_shear]
    have h4 := hp.lift_snd (s.fst ≫ snd G S)
      (lift ((s.fst ≫ fst G S)⁻¹ * (s.snd ≫ fst G S')) (s.snd ≫ snd G S')) (cond s)
    generalize hp.lift (s.fst ≫ snd G S)
      (lift ((s.fst ≫ fst G S)⁻¹ * (s.snd ≫ fst G S')) (s.snd ≫ snd G S')) (cond s) = x at h4 ⊢
    have h5 : x ≫ h ≫ fst G S' = (s.fst ≫ fst G S)⁻¹ * (s.snd ≫ fst G S') := by
      rw [← Category.assoc, h4]; simp
    have h6 : x ≫ h ≫ snd G S' = s.snd ≫ snd G S' := by
      rw [← Category.assoc, h4]; simp
    rw [h5, h6, mul_inv_cancel_left]
    ext <;> simp
  · intro s m h1 h2
    have h3 : m ≫ fst G F₁ = s.fst ≫ fst G S := by
      rw [← h1]; simp
    have h4 : m ≫ snd G F₁ ≫ g = s.fst ≫ snd G S := by
      rw [← h1, ← Category.assoc]; simp
    have e : m = lift (m ≫ fst G F₁) (m ≫ snd G F₁) := by ext <;> simp
    rw [e, h3]
    congr 1
    apply hp.hom_ext
    · rw [hp.lift_fst, ← h4, Category.assoc]
    · rw [hp.lift_snd]
      rw [e, lift_comp_shear] at h2
      have h2a : (m ≫ fst G F₁) * ((m ≫ snd G F₁) ≫ h ≫ fst G S') = s.snd ≫ fst G S' := by
        simpa using congrArg (· ≫ fst G S') h2
      have h2b : (m ≫ snd G F₁) ≫ h ≫ snd G S' = s.snd ≫ snd G S' := by
        simpa using congrArg (· ≫ snd G S') h2
      rw [h3] at h2a
      ext
      · simp only [Category.assoc, lift_fst]
        rw [eq_inv_mul_iff_mul_eq]
        simpa only [Category.assoc] using h2a
      · simpa using h2b

private lemma shear_inv_shear {F S' : C} (c : F ⟶ G) (g' : F ⟶ S') :
    shear G c⁻¹ (𝟙 F) ≫ shear G c g' = G ◁ g' := by
  have h := lift_comp_shear c g' (fst G F * (snd G F ≫ c⁻¹)) (snd G F ≫ 𝟙 F)
  have h' : shear G c⁻¹ (𝟙 F) = lift (fst G F * (snd G F ≫ c⁻¹)) (snd G F ≫ 𝟙 F) := rfl
  rw [h', h]
  ext <;> simp [GrpObj.comp_inv]

private lemma shear_shear_inv {F : C} (c : F ⟶ G) :
    shear G c (𝟙 F) ≫ shear G c⁻¹ (𝟙 F) = 𝟙 _ := by
  have h := lift_comp_shear c⁻¹ (𝟙 F) (fst G F * (snd G F ≫ c)) (snd G F ≫ 𝟙 F)
  have h' : shear G c (𝟙 F) = lift (fst G F * (snd G F ≫ c)) (snd G F ≫ 𝟙 F) := rfl
  rw [h', h]
  ext <;> simp [GrpObj.comp_inv]

private lemma shear_inv_shear_self {F : C} (c : F ⟶ G) :
    shear G c⁻¹ (𝟙 F) ≫ shear G c (𝟙 F) = 𝟙 _ := by
  rw [shear_inv_shear]; ext <;> simp

private lemma isIso_shear_id {F : C} (c : F ⟶ G) : IsIso (shear G c (𝟙 F)) :=
  ⟨⟨shear G c⁻¹ (𝟙 F), shear_shear_inv c, shear_inv_shear_self c⟩⟩

private lemma isPullback_sec_whiskerLeft {X Y : C} (h : X ⟶ Y) :
    IsPullback (sec G X) h (G ◁ h) (sec G Y) := by
  have w : sec G X ≫ G ◁ h = h ≫ sec G Y := by ext <;> simp
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => s.fst ≫ snd G X) ?_ ?_ ?_⟩⟩
  · intro s
    have h1 := congrArg (· ≫ fst G Y) s.condition
    simp only [Category.assoc] at h1
    have h1' : s.fst ≫ fst G X = toUnit _ ≫ η[G] := by simpa using h1
    ext
    · simp [h1']
    · simp
  · intro s
    have h2 := congrArg (· ≫ snd G Y) s.condition
    simpa using h2
  · intro s m h1 h2
    rw [← h1]; simp

end CT

section Schemes

variable {k : Type u} [Field k]

private lemma isPullback_left {P X Y Z : Over (Spec (.of k))} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) :
    IsPullback a.left b.left f.left g.left :=
  h.map (Over.forget _)

private lemma etale_fst {P X Y Z : Over (Spec (.of k))} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) (hg : Etale g.left) : Etale a.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) (isPullback_left h).flip hg

private lemma etale_snd {P X Y Z : Over (Spec (.of k))} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) (hf : Etale f.left) : Etale b.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) (isPullback_left h) hf

private lemma surjective_snd {P X Y Z : Over (Spec (.of k))} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) (hf : Surjective f.left) :
    Surjective b.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective) (isPullback_left h) hf

/-- If `g` is smooth, `g⁻¹(D)` of a reduced boundary `D` is again reduced. -/
private theorem radical_comap_eq_comap_of_smooth_aux {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    [IsReduced I.subscheme] (g : X ⟶ Y) [Smooth g] : (I.comap g).radical = I.comap g := by
  haveI : IsReduced (pullback g I.subschemeι) := isReduced_of_smooth (pullback.snd g I.subschemeι)
  haveI : IsReduced (I.comap g).subscheme := isReduced_of_isOpenImmersion (I.comapIso g).hom
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl).symm

private lemma core {G S S' W : Over (Spec (.of k))} [GrpObj G] [ModObj G W]
    (ρ : G ⊗ S ⟶ W) (ρ' : G ⊗ S' ⟶ W)
    (hρ : (α_ G G S).inv ≫ μ[G] ▷ S ≫ ρ = G ◁ ρ ≫ γ[G, W])
    (hρ' : (α_ G G S').inv ≫ μ[G] ▷ S' ≫ ρ' = G ◁ ρ' ≫ γ[G, W])
    (hρe : Etale ρ.left) (hρ'e : Etale ρ'.left) :
    ∃ (F₁ : Over (Spec (.of k))) (g : F₁ ⟶ S) (g' : F₁ ⟶ S') (c : F₁ ⟶ G),
      Etale g.left ∧ Etale g'.left ∧
      IsPullback (G ◁ g) (lift (lift (fst G F₁) (snd G F₁ ≫ c) ≫ μ[G]) (snd G F₁ ≫ g')) ρ ρ' ∧
      g ≫ sec G S ≫ ρ = lift c g' ≫ ρ' ∧ (Surjective ρ.left → Surjective g'.left) := by
  have hp : IsPullback (pullback.fst (sec G S ≫ ρ) ρ') (pullback.snd (sec G S ≫ ρ) ρ')
      (sec G S ≫ ρ) ρ' := IsPullback.of_hasPullback _ _
  have hq := isPullback_whiskerLeft_shear ρ ρ' hρ hρ' _ _ hp
  have hdesc : ∀ {X Y : Over (Spec (.of k))} (h : X ⟶ Y),
      (Etale (G ◁ h).left → Etale h.left) ∧ (Surjective (G ◁ h).left → Surjective h.left) :=
    fun h => ⟨fun he => etale_snd (isPullback_sec_whiskerLeft h) he,
      fun hs => surjective_snd (isPullback_sec_whiskerLeft h) hs⟩
  have e := shear_inv_shear (G := G)
    (pullback.snd (sec G S ≫ ρ) ρ' ≫ fst G S') (pullback.snd (sec G S ≫ ρ) ρ' ≫ snd G S')
  haveI := isIso_shear_id (G := G) (pullback.snd (sec G S ≫ ρ) ρ' ≫ fst G S')⁻¹
  refine ⟨pullback (sec G S ≫ ρ) ρ', pullback.fst _ _, pullback.snd _ _ ≫ snd G S',
    pullback.snd _ _ ≫ fst G S', etale_fst hp hρ'e, ?_, hq, ?_, ?_⟩
  · apply (hdesc _).1
    rw [← e, Over.comp_left]
    haveI := etale_snd hq hρe
    haveI : IsIso (Over.forget _ |>.map (shear G
      (pullback.snd (sec G S ≫ ρ) ρ' ≫ fst G S')⁻¹ (𝟙 (pullback (sec G S ≫ ρ) ρ')))) :=
      inferInstance
    infer_instance
  · simpa using pullback.condition (f := sec G S ≫ ρ) (g := ρ')
  · intro hs
    apply (hdesc _).2
    rw [← e, Over.comp_left]
    haveI := surjective_snd hq hs
    haveI : IsIso (Over.forget _ |>.map (shear G
      (pullback.snd (sec G S ≫ ρ) ρ' ≫ fst G S')⁻¹ (𝟙 (pullback (sec G S ≫ ρ) ρ')))) :=
      inferInstance
    infer_instance

end Schemes

end SliceOverlap

open SliceOverlap in
/-- Overlaps of slice charts: for slice charts `ρ : G × S → W` and `ρ' : G × S' → W` there are a
slice chart `ρ_F : G × F₁ → W` and morphisms `g : F₁ → S`, `g' : F₁ → S'` (étale, over `B`) and
`c : F₁ → G` such that `ρ_F = ρ ∘ (id × g)`, the square with sides `id × g`,
`(t, x) ↦ (t c(x), g' x)`, `ρ` and `ρ'` is cartesian (so `G × F₁ ≅ (G × S) ×_W (G × S')`), the
boundary of `F₁` is `g⁻¹(D_S)_red = g'⁻¹(D_{S'})_red`, and `g'` is surjective if `ρ` is. -/
@[mmp "lem_tzn1_al_slice_overlap"]
public theorem SliceChart.exists_overlap {k : Type u} [Field k] {B W : Scheme.{u}}
    {G : Over (Spec (.of k))} [GrpObj G] {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} [ModObj G (Over.mk (f ≫ sB))] {DW : W.IdealSheafData}
    (ρ ρ' : SliceChart G sB DB f DW) :
    ∃ (ρF : SliceChart G sB DB f DW) (g : Over.mk (ρF.fS ≫ sB) ⟶ Over.mk (ρ.fS ≫ sB))
      (g' : Over.mk (ρF.fS ≫ sB) ⟶ Over.mk (ρ'.fS ≫ sB)) (c : Over.mk (ρF.fS ≫ sB) ⟶ G),
      Etale g.left ∧ Etale g'.left ∧ g.left ≫ ρ.fS = ρF.fS ∧ g'.left ≫ ρ'.fS = ρF.fS ∧
      ρF.ρ = G ◁ g ≫ ρ.ρ ∧
      IsPullback (G ◁ g)
        (lift (lift (fst G _) (snd G _ ≫ c) ≫ μ[G]) (snd G _ ≫ g')) ρ.ρ ρ'.ρ ∧
      ρF.DS = (ρ.DS.comap g.left).radical ∧ ρF.DS = (ρ'.DS.comap g'.left).radical ∧
      (Surjective ρ.ρ.left → Surjective g'.left) := by
  obtain ⟨F₁, g₀, g'₀, c₀, hg₀, hg'₀, hq₀, hcomm, hsurj⟩ :=
    core ρ.ρ ρ'.ρ ρ.smul_comp ρ'.smul_comp ρ.etale ρ'.etale
  -- the structure morphism of `F₁` over `B`
  let fS : F₁.left ⟶ B := g₀.left ≫ ρ.fS
  let e : F₁ ≅ Over.mk (fS ≫ sB) := Over.isoMk (Iso.refl _) (by simpa [fS] using Over.w g₀)
  let g : Over.mk (fS ≫ sB) ⟶ Over.mk (ρ.fS ≫ sB) := e.inv ≫ g₀
  let g' : Over.mk (fS ≫ sB) ⟶ Over.mk (ρ'.fS ≫ sB) := e.inv ≫ g'₀
  let c : Over.mk (fS ≫ sB) ⟶ G := e.inv ≫ c₀
  have hgl : g.left = g₀.left := by simp [g, e]
  have hg'l : g'.left = g'₀.left := by simp [g', e]
  have hq : IsPullback (G ◁ g)
      (lift (lift (fst G _) (snd G _ ≫ c) ≫ μ[G]) (snd G _ ≫ g')) ρ.ρ ρ'.ρ := by
    refine IsPullback.of_iso hq₀ (whiskerLeftIso G e) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · simp [g, ← MonoidalCategory.whiskerLeft_comp_assoc]
    · simp only [Iso.refl_hom, Category.comp_id, MonoidalCategory.whiskerLeftIso_hom]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [c, Category.assoc, lift_fst, lift_snd]
        have : G ◁ e.hom ≫ lift (fst G (Over.mk (fS ≫ sB))) (snd G (Over.mk (fS ≫ sB)) ≫ e.inv ≫ c₀)
            = lift (fst G F₁) (snd G F₁ ≫ c₀) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc, this]
      · simp [c, g']
    · simp
    · simp
  have hgE : Etale g.left := by rw [hgl]; exact hg₀
  have hg'E : Etale g'.left := by rw [hg'l]; exact hg'₀
  haveI : Etale g.left := hgE
  have hkey : g.left ≫ ρ.fS = fS := by rw [hgl]
  have hsec : (sec G (Over.mk (ρ.fS ≫ sB))).left ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left = 𝟙 _ := by
    rw [← Over.comp_left]; simp
  -- compatibility with the maps to `B`
  have h1 : (g₀ ≫ sec G (Over.mk (ρ.fS ≫ sB)) ≫ ρ.ρ).left ≫ f = g₀.left ≫ ρ.fS := by
    simp only [Over.comp_left, Category.assoc, ρ.comp_eq]
    rw [← Category.assoc (sec G (Over.mk (ρ.fS ≫ sB))).left, hsec, Category.id_comp]
  have h2 : (lift c₀ g'₀ ≫ ρ'.ρ).left ≫ f = g'₀.left ≫ ρ'.fS := by
    simp only [Over.comp_left, Category.assoc, ρ'.comp_eq]
    rw [← Category.assoc, ← Over.comp_left, lift_snd]
  have hfs' : g'₀.left ≫ ρ'.fS = fS := by rw [← h2, ← hcomm, h1]
  -- the boundaries
  have e1 : DW.comap (g₀ ≫ sec G (Over.mk (ρ.fS ≫ sB)) ≫ ρ.ρ).left = ρ.DS.comap g₀.left := by
    rw [Over.comp_left, Over.comp_left, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp, ρ.comap_eq, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, Category.assoc, hsec, Category.comp_id]
  have e2 : DW.comap (lift c₀ g'₀ ≫ ρ'.ρ).left = ρ'.DS.comap g'₀.left := by
    rw [Over.comp_left, Scheme.IdealSheafData.comap_comp, ρ'.comap_eq,
      ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, lift_snd]
  have hDS : ρ.DS.comap g.left = ρ'.DS.comap g'.left := by
    rw [hgl, hg'l, ← e1, ← e2, hcomm]
  haveI := ρ.isLogSmoothOver.isReduced
  have hrad : (ρ.DS.comap g.left).radical = ρ.DS.comap g.left :=
    radical_comap_eq_comap_of_smooth_aux ρ.DS g.left
  clear_value g g' c e fS
  -- the chart `ρ_F = ρ ∘ (id × g)`
  have hsc : (α_ G G (Over.mk (fS ≫ sB))).inv ≫ μ[G] ▷ Over.mk (fS ≫ sB) ≫ (G ◁ g ≫ ρ.ρ) =
      G ◁ (G ◁ g ≫ ρ.ρ) ≫ γ[G, Over.mk (f ≫ sB)] := by
    have hs := ρ.smul_comp
    calc _ = (α_ G G (Over.mk (fS ≫ sB))).inv ≫ ((μ[G] ▷ Over.mk (fS ≫ sB)) ≫ G ◁ g) ≫ ρ.ρ := by
          simp only [Category.assoc]
      _ = (α_ G G (Over.mk (fS ≫ sB))).inv ≫ (G ⊗ G) ◁ g ≫ μ[G] ▷ _ ≫ ρ.ρ := by
          rw [← whisker_exchange]; simp only [Category.assoc]
      _ = G ◁ (G ◁ g) ≫ (α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ μ[G] ▷ _ ≫ ρ.ρ := by
          rw [← Category.assoc, ← MonoidalCategory.associator_inv_naturality_right,
            Category.assoc]
      _ = G ◁ (G ◁ g) ≫ G ◁ ρ.ρ ≫ γ[G, Over.mk (f ≫ sB)] := by rw [hs]
      _ = _ := by rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hce : (G ◁ g ≫ ρ.ρ).left ≫ f = (snd G (Over.mk (fS ≫ sB))).left ≫ fS := by
    rw [Over.comp_left, Category.assoc, ρ.comp_eq, ← Category.assoc, ← Over.comp_left,
      whiskerLeft_snd, Over.comp_left, Category.assoc, hkey]
  have hcm : DW.comap (G ◁ g ≫ ρ.ρ).left =
      (ρ.DS.comap g.left).radical.comap (snd G (Over.mk (fS ≫ sB))).left := by
    rw [hrad, Over.comp_left, Scheme.IdealSheafData.comap_comp, ρ.comap_eq,
      ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, whiskerLeft_snd, Over.comp_left,
      Scheme.IdealSheafData.comap_comp]
  have hetale : Etale (G ◁ g ≫ ρ.ρ).left := by
    rw [Over.comp_left]
    haveI := etale_fst hq ρ'.etale
    infer_instance
  refine ⟨⟨F₁.left, fS, (ρ.DS.comap g.left).radical, ?_, G ◁ g ≫ ρ.ρ, hetale, hsc, hce, hcm⟩,
    g, g', c, hgE, hg'E, hkey, ?_, rfl, hq, rfl, ?_, ?_⟩
  · have h := ρ.isLogSmoothOver.comp_of_smooth g.left
    rwa [hkey] at h
  · rw [hg'l]; exact hfs'
  · change (ρ.DS.comap g.left).radical = (ρ'.DS.comap g'.left).radical
    rw [hDS]
  · intro hs
    rw [hg'l]
    exact hsurj hs

end MMP

end
