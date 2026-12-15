module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdeal
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DependsOnlyOnSections
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.TorusActionLift
public import MMP.AlgebraicGeometry.Resolution.BlowupChartClosedImmersion
public import MMP.AlgebraicGeometry.StalkValuationRing
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LogSmooth
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLift
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.LogSmooth

/-!
# One lifting step of commuting torus actions to a cobordant blow-up

Let `k` be a field, and let smooth group `k`-schemes `G` and `G'` act on a `k`-scheme `X` by
commuting actions, so that `G × G'` acts by `(t, t') · x = t · (t' · x)`. Let `K` be a coherent
ideal on `X`, let `d ≥ 1`, and let `σ : X' → X` be the cobordant blow-up of `X` along `K^{1/d}`
(`IsCobordantBlowup`), with exceptional coordinate `s`, such that for every integer `e` the ideal
of sections `J_e(K, d)` (`weightedSectionIdeal`) is stable under `G` and under `G'`, and let `X'`
carry the lifted action of `G' × 𝔾ₘ` along `K^{1/d}`. Put `K̄ = J_d(K, d)`. Then
`J_e(K̄, d) = J_e(K, d)` for all `e`, the ideal `K̄` and all `J_e(K̄, d)` are `G × G'`-stable, and
`σ` is also the cobordant blow-up along `K̄^{1/d}`. The lifted action of `(G × G') × 𝔾ₘ` on `X'`
restricts on `G' × 𝔾ₘ` to the given lifted action and on `G` to an action commuting with it, for
which `σ` is `G`-equivariant and `s` is invariant.

Moreover, let `S₁` be a `k`-scheme, let `G` act on `G × S₁` by translation of the first factor,
let `r : G × S₁ → X` be `G`-equivariant, let `K₁` be a coherent ideal on `S₁`, let
`σ_S : S'₁ → S₁` be the cobordant blow-up of `S₁` along `K₁^{1/d}` with exceptional coordinate
`s'₁`, let `Z' = (G × S₁) ×_{S₁} S'₁ = G × S'₁`, with projections `σ₁ : Z' → G × S₁` and
`g₁ : Z' → S'₁`, and let `r' : Z' → X'` satisfy `σ ∘ r' = r ∘ σ₁` and `r'^* s = g₁^* s'₁`. Then
`r'` is `G`-equivariant for the translation of the first factor of `G × S'₁`.

## Main results

* `IsCobordantBlowup.exists_liftedAction_tensor_of_commute`: the stability of `K̄` and of its
  ideals of sections under `G × G'`, the lifted action of `(G × G') × 𝔾ₘ` and its restrictions to
  `G' × 𝔾ₘ` and to `G`, and the `G`-equivariance of `r'`.

## Implementation notes

* Actions are `CategoryTheory.ModObj` structures in `Over (Spec k)`, as in `IsLogAction`, and a
  coherent ideal `L` is stable under an action `a` when `L.comap a = L.comap pr`, where `pr` is the
  projection to the scheme acted on. The actions of `G` and `G'` commute:
  `t · (t' · x) = t' · (t · x)`, the right-hand side written with the morphism
  `G × (G' × X) → G' × (G × X)`, `(t, (t', x)) ↦ (t', (t, x))`. The action of `G × G'` on `X` is
  the composite `(G × G') × X ≅ G × (G' × X) → G × X → X`.
* The lifted actions are recorded, as in `CobordantSequence`, by their characterising properties:
  `σ` is equivariant for the projection to the acting group on `X`, and the coaction sends `s` to
  `λ⁻¹ · pr^* s`, with `pr` the projection to `X'` and `λ` the coordinate of `𝔾ₘ = Spec k[λ, λ⁻¹]`.
  The restrictions are along the monoid morphisms `G' × 𝔾ₘ → (G × G') × 𝔾ₘ`,
  `(t', μ) ↦ ((1, t'), μ)`, `G → (G × G') × 𝔾ₘ`, `t ↦ ((t, 1), 1)`, and `𝔾ₘ → (G × G') × 𝔾ₘ`,
  `μ ↦ ((1, 1), μ)`; the last restriction is the action of `𝔾ₘ` with which `σ` is a cobordant
  blow-up.
* `Z'` is given as the fibre product `(G × S₁) ×_{S₁} S'₁` (`CategoryTheory.IsPullback`), and its
  exceptional coordinate as `g₁^* s'₁`. With `p₁ : G × S₁ → S₁` the projection, this is the
  cobordant blow-up of `G × S₁` along `(p₁^* K₁)^{1/d}` by
  `IsCobordantBlowup.of_isPullback_of_smooth`, and cobordant blow-ups are unique up to unique
  isomorphism. The translation of `Z'` is any morphism `G × Z' → Z'` lying over the translation of
  `G × S₁` and over the projection to `S'₁`; it is unique by the pullback property.
* Włodarczyk takes `G` and `G'` to be split tori, and assumes that `X` is log smooth, that
  `(K, d)` and `(K₁, d)` are centres, and that `K` is `G'`-stable. Only `d ≥ 1` is used, together
  with the stability of the ideals of sections `J_e(K, d)`; the acting objects are group
  `k`-schemes, smooth over `k`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section Aux

open MonObj

variable {S : Scheme.{u}}

/-- The action of a generalized element of `M` on a generalized element of `Y`. -/
private noncomputable abbrev sm {M Y : Over S} [MonObj M] [ModObj M Y] {W : Over S}
    (g : W ⟶ M) (y : W ⟶ Y) : W ⟶ Y :=
  lift g y ≫ ModObj.smul (M := M) (X := Y)

private lemma comp_sm {M Y : Over S} [MonObj M] [ModObj M Y] {W V : Over S} (h : V ⟶ W)
    (g : W ⟶ M) (y : W ⟶ Y) : h ≫ sm g y = sm (h ≫ g) (h ≫ y) := by
  rw [sm, sm, ← Category.assoc, comp_lift]

private lemma one_sm {M Y : Over S} [MonObj M] [ModObj M Y] {W : Over S} (y : W ⟶ Y) :
    sm (toUnit W ≫ η[M]) y = y := by
  have h : η[M] ▷ Y ≫ ModObj.smul (M := M) (X := Y) = (λ_ Y).hom := ModObj.one_smul (M := M) Y
  have := congrArg (fun f => lift (toUnit W) y ≫ f) h
  simp only [← Category.assoc, lift_whiskerRight] at this
  simpa [sm] using this

private lemma mul_sm {M Y : Over S} [MonObj M] [ModObj M Y] {W : Over S} (g₁ g₂ : W ⟶ M)
    (y : W ⟶ Y) : sm (lift g₁ g₂ ≫ μ[M]) y = sm g₁ (sm g₂ y) := by
  have h : μ[M] ▷ Y ≫ ModObj.smul (M := M) (X := Y) =
      (α_ M M Y).hom ≫ M ◁ ModObj.smul (M := M) (X := Y) ≫ ModObj.smul (M := M) (X := Y) :=
    ModObj.mul_smul (M := M) Y
  have := congrArg (fun f => lift (lift g₁ g₂) y ≫ f) h
  simp only [← Category.assoc, lift_whiskerRight] at this
  simpa [sm] using this

private lemma mul_one_elem {M W : Over S} [MonObj M] (g : W ⟶ M) :
    lift g (toUnit W ≫ η[M]) ≫ μ[M] = g := by
  have h : M ◁ η[M] ≫ μ[M] = (ρ_ M).hom := MonObj.mul_one M
  have := congrArg (fun f => lift g (toUnit W) ≫ f) h
  simp only [← Category.assoc, lift_whiskerLeft] at this
  simpa using this

private lemma one_mul_elem {M W : Over S} [MonObj M] (g : W ⟶ M) :
    lift (toUnit W ≫ η[M]) g ≫ μ[M] = g := by
  have h : η[M] ▷ M ≫ μ[M] = (λ_ M).hom := MonObj.one_mul M
  have := congrArg (fun f => lift (toUnit W) g ≫ f) h
  simp only [← Category.assoc, lift_whiskerRight] at this
  simpa using this

private lemma mul_tensor {G H W : Over S} [MonObj G] [MonObj H] (a c : W ⟶ G) (b d : W ⟶ H) :
    lift (lift a b) (lift c d) ≫ μ[G ⊗ H] = lift (lift a c ≫ μ[G]) (lift b d ≫ μ[H]) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [MonObj.tensorObj.mul_def]
  · simp [MonObj.tensorObj.mul_def]

private lemma one_tensor {G H : Over S} [MonObj G] [MonObj H] :
    η[G ⊗ H] = lift η[G] η[H] := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [MonObj.tensorObj.one_def]
  · simp [MonObj.tensorObj.one_def]

@[reassoc]
private lemma lift_lift_assoc_hom {A B C W : Over S} (a : W ⟶ A) (b : W ⟶ B) (c : W ⟶ C) :
    lift (lift a b) c ≫ (α_ A B C).hom = lift a (lift b c) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The action of `G ⊗ H` on `X` through the two actions: `(g, h) · x = g · (h · x)`. -/
private noncomputable abbrev prodSmul (G H X : Over S) [MonObj G] [MonObj H] [ModObj G X]
    [ModObj H X] : (G ⊗ H) ⊗ X ⟶ X :=
  (α_ G H X).hom ≫ (G ◁ ModObj.smul (M := H) (X := X)) ≫ ModObj.smul (M := G) (X := X)

private lemma elem_prodSmul {G H X W : Over S} [MonObj G] [MonObj H] [ModObj G X] [ModObj H X]
    (a : W ⟶ G) (b : W ⟶ H) (x : W ⟶ X) :
    lift (lift a b) x ≫ prodSmul G H X = sm a (sm b x) := by
  rw [prodSmul, lift_lift_assoc_hom_assoc, lift_whiskerLeft_assoc]

private lemma ext_elem {A Y : Over S} {f g : A ⟶ Y}
    (h : ∀ (W : Over S) (e : W ⟶ A), e ≫ f = e ≫ g) : f = g := by
  simpa using h A (𝟙 A)

@[instance_reducible]
private noncomputable def prodModObj {G H X : Over S} [MonObj G] [MonObj H] [ModObj G X]
    [ModObj H X]
    (hc : ∀ {W : Over S} (a : W ⟶ G) (b : W ⟶ H) (x : W ⟶ X), sm a (sm b x) = sm b (sm a x)) :
    ModObj (G ⊗ H) X where
  smul := prodSmul G H X
  one_smul := by
    show η[G ⊗ H] ▷ X ≫ prodSmul G H X = (λ_ X).hom
    apply ext_elem
    intro W e
    have he : e = lift (toUnit W) (e ≫ snd _ _) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact Subsingleton.elim _ _
      · simp
    rw [he]
    simp only [lift_whiskerRight_assoc, Category.assoc, leftUnitor_hom]
    simp [one_tensor, elem_prodSmul, one_sm]
  mul_smul := by
    show μ[G ⊗ H] ▷ X ≫ prodSmul G H X =
      (α_ (G ⊗ H) (G ⊗ H) X).hom ≫ (G ⊗ H) ◁ prodSmul G H X ≫ prodSmul G H X
    apply ext_elem
    intro W e
    have he : e = lift (lift (lift (e ≫ fst _ _ ≫ fst _ _ ≫ fst _ _)
        (e ≫ fst _ _ ≫ fst _ _ ≫ snd _ _))
        (lift (e ≫ fst _ _ ≫ snd _ _ ≫ fst _ _) (e ≫ fst _ _ ≫ snd _ _ ≫ snd _ _)))
        (e ≫ snd _ _) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · apply CartesianMonoidalCategory.hom_ext <;> simp
        · apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp
    generalize e ≫ fst _ _ ≫ fst _ _ ≫ fst _ _ = a at he
    generalize e ≫ fst _ _ ≫ fst _ _ ≫ snd _ _ = b at he
    generalize e ≫ fst _ _ ≫ snd _ _ ≫ fst _ _ = c at he
    generalize e ≫ fst _ _ ≫ snd _ _ ≫ snd _ _ = d at he
    generalize e ≫ snd _ _ = x at he
    subst he
    simp only [lift_whiskerRight_assoc, Category.assoc, lift_lift_assoc_hom_assoc,
      lift_whiskerLeft_assoc]
    rw [mul_tensor, elem_prodSmul]
    show _ = sm a (sm b (sm c (sm d x)))
    rw [mul_sm, mul_sm, hc c b]

private lemma comap_prodSmul {G H X : Over S} [MonObj G] [MonObj H] [ModObj G X] [ModObj H X]
    (L : X.left.IdealSheafData)
    (hG : L.comap (ModObj.smul (M := G) (X := X)).left = L.comap (snd G X).left)
    (hH : L.comap (ModObj.smul (M := H) (X := X)).left = L.comap (snd H X).left) :
    L.comap (prodSmul G H X).left = L.comap (snd (G ⊗ H) X).left := by
  rw [prodSmul, ← Category.assoc, Over.comp_left, Scheme.IdealSheafData.comap_comp, hG,
    ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, Category.assoc, whiskerLeft_snd,
    ← Category.assoc, Over.comp_left, Scheme.IdealSheafData.comap_comp, hH,
    ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, Category.assoc,
    associator_hom_snd_snd]

@[reassoc]
private lemma comp_toUnit_η {M V W : Over S} [MonObj M] (g : V ⟶ W) :
    g ≫ toUnit W ≫ η[M] = toUnit V ≫ η[M] := by
  rw [← Category.assoc]
  congr 1
  exact Subsingleton.elim _ _

private lemma restrict_G_comp {G H M X₀ X₁ : Over S} [MonObj G] [MonObj H] [MonObj M]
    [ModObj G X₀] [ModObj H X₀] (a : ModObj ((G ⊗ H) ⊗ M) X₁) (σo : X₁ ⟶ X₀)
    (h : a.smul ≫ σo = (fst (G ⊗ H) M ⊗ₘ σo) ≫ prodSmul G H X₀) :
    (lift (lift (𝟙 G) (toUnit G ≫ η[H])) (toUnit G ≫ η[M]) ▷ X₁ ≫ a.smul) ≫ σo =
      (G ◁ σo) ≫ ModObj.smul (M := G) (X := X₀) := by
  apply ext_elem
  intro W e
  have he : e = lift (e ≫ fst _ _) (e ≫ snd _ _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  generalize e ≫ fst _ _ = g at he
  generalize e ≫ snd _ _ = x at he
  subst he
  simp only [Category.assoc, lift_whiskerRight_assoc, h, lift_map_assoc, lift_whiskerLeft_assoc,
    lift_fst, comp_lift, Category.comp_id, comp_toUnit_η]
  rw [elem_prodSmul, one_sm]

private lemma restrict_H_comp {G H M X₀ X₁ : Over S} [MonObj G] [MonObj H] [MonObj M]
    [ModObj G X₀] [ModObj H X₀] (a : ModObj ((G ⊗ H) ⊗ M) X₁) (σo : X₁ ⟶ X₀)
    (h : a.smul ≫ σo = (fst (G ⊗ H) M ⊗ₘ σo) ≫ prodSmul G H X₀) :
    ((lift (toUnit H ≫ η[G]) (𝟙 H) ▷ M) ▷ X₁ ≫ a.smul) ≫ σo =
      (fst H M ⊗ₘ σo) ≫ ModObj.smul (M := H) (X := X₀) := by
  apply ext_elem
  intro W e
  have he : e = lift (lift (e ≫ fst _ _ ≫ fst _ _) (e ≫ fst _ _ ≫ snd _ _)) (e ≫ snd _ _) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp
  generalize e ≫ fst _ _ ≫ fst _ _ = g at he
  generalize e ≫ fst _ _ ≫ snd _ _ = m at he
  generalize e ≫ snd _ _ = x at he
  subst he
  simp only [Category.assoc, lift_whiskerRight_assoc, lift_whiskerRight, h, lift_map_assoc,
    lift_fst, comp_lift, Category.comp_id, comp_toUnit_η]
  rw [elem_prodSmul, one_sm]

private lemma restrict_comm {G H M X₁ : Over S} [MonObj G] [MonObj H] [MonObj M]
    (a : ModObj ((G ⊗ H) ⊗ M) X₁) :
    (G ◁ ((lift (toUnit H ≫ η[G]) (𝟙 H) ▷ M) ▷ X₁ ≫ a.smul)) ≫
        (lift (lift (𝟙 G) (toUnit G ≫ η[H])) (toUnit G ≫ η[M]) ▷ X₁ ≫ a.smul) =
      lift (snd G _ ≫ fst (H ⊗ M) X₁) (lift (fst G _) (snd G _ ≫ snd (H ⊗ M) X₁)) ≫
        ((H ⊗ M) ◁ (lift (lift (𝟙 G) (toUnit G ≫ η[H])) (toUnit G ≫ η[M]) ▷ X₁ ≫ a.smul)) ≫
          ((lift (toUnit H ≫ η[G]) (𝟙 H) ▷ M) ▷ X₁ ≫ a.smul) := by
  apply ext_elem
  intro W e
  have he : e = lift (e ≫ fst _ _) (lift (lift (e ≫ snd _ _ ≫ fst _ _ ≫ fst _ _)
      (e ≫ snd _ _ ≫ fst _ _ ≫ snd _ _)) (e ≫ snd _ _ ≫ snd _ _)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp
  generalize e ≫ fst _ _ = g at he
  generalize e ≫ snd _ _ ≫ fst _ _ ≫ fst _ _ = h at he
  generalize e ≫ snd _ _ ≫ fst _ _ ≫ snd _ _ = m at he
  generalize e ≫ snd _ _ ≫ snd _ _ = x at he
  subst he
  have hp : g ≫ lift (lift (𝟙 G) (toUnit G ≫ η[H])) (toUnit G ≫ η[M]) =
      lift (lift g (toUnit W ≫ η[H])) (toUnit W ≫ η[M]) := by simp
  have hq : lift h m ≫ (lift (toUnit H ≫ η[G]) (𝟙 H) ▷ M) =
      lift (lift (toUnit W ≫ η[G]) h) m := by simp
  have L : lift g (lift (lift h m) x) ≫ (G ◁ ((lift (toUnit H ≫ η[G]) (𝟙 H) ▷ M) ▷ X₁ ≫ a.smul)) ≫
      (lift (lift (𝟙 G) (toUnit G ≫ η[H])) (toUnit G ≫ η[M]) ▷ X₁ ≫ a.smul) =
      sm (g ≫ lift (lift (𝟙 G) (toUnit G ≫ η[H])) (toUnit G ≫ η[M]))
        (sm (lift h m ≫ (lift (toUnit H ≫ η[G]) (𝟙 H) ▷ M)) x) := by
    simp [sm]
  have R : lift g (lift (lift h m) x) ≫
      lift (snd G _ ≫ fst (H ⊗ M) X₁) (lift (fst G _) (snd G _ ≫ snd (H ⊗ M) X₁)) ≫
        ((H ⊗ M) ◁ (lift (lift (𝟙 G) (toUnit G ≫ η[H])) (toUnit G ≫ η[M]) ▷ X₁ ≫ a.smul)) ≫
          ((lift (toUnit H ≫ η[G]) (𝟙 H) ▷ M) ▷ X₁ ≫ a.smul) =
      sm (lift h m ≫ (lift (toUnit H ≫ η[G]) (𝟙 H) ▷ M))
        (sm (g ≫ lift (lift (𝟙 G) (toUnit G ≫ η[H])) (toUnit G ≫ η[M])) x) := by
    have hswap : lift g (lift (lift h m) x) ≫
        lift (snd G _ ≫ fst (H ⊗ M) X₁) (lift (fst G _) (snd G _ ≫ snd (H ⊗ M) X₁)) =
        lift (lift h m) (lift g x) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hswap]
    simp only [sm, lift_whiskerLeft_assoc, lift_whiskerRight_assoc, Category.assoc]
  rw [L, R, ← mul_sm, ← mul_sm, hp, hq]
  have key : lift (lift (lift g (toUnit W ≫ η[H])) (toUnit W ≫ η[M]))
      (lift (lift (toUnit W ≫ η[G]) h) m) ≫ μ[(G ⊗ H) ⊗ M] =
      lift (lift (lift (toUnit W ≫ η[G]) h) m)
        (lift (lift g (toUnit W ≫ η[H])) (toUnit W ≫ η[M])) ≫ μ[(G ⊗ H) ⊗ M] := by
    rw [mul_tensor, mul_tensor, mul_tensor, mul_tensor, mul_one_elem, one_mul_elem, one_mul_elem,
      mul_one_elem, one_mul_elem, mul_one_elem]
  rw [key]

private lemma hc_of_hcomm {G H X : Over S} [MonObj G] [MonObj H] [ModObj G X] [ModObj H X]
    (hcomm : (G ◁ ModObj.smul (M := H) (X := X)) ≫ ModObj.smul (M := G) (X := X) =
      lift (snd G (H ⊗ X) ≫ fst H X) (lift (fst G (H ⊗ X)) (snd G (H ⊗ X) ≫ snd H X)) ≫
        (H ◁ ModObj.smul (M := G) (X := X)) ≫ ModObj.smul (M := H) (X := X))
    {W : Over S} (a : W ⟶ G) (b : W ⟶ H) (x : W ⟶ X) : sm a (sm b x) = sm b (sm a x) := by
  have h := congrArg (fun f => lift a (lift b x) ≫ f) hcomm
  have hswap : lift a (lift b x) ≫
      lift (snd G (H ⊗ X) ≫ fst H X) (lift (fst G (H ⊗ X)) (snd G (H ⊗ X) ≫ snd H X)) =
      lift b (lift a x) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp
  simp only [← Category.assoc, hswap] at h
  simpa [sm] using h

end Aux

private lemma appTop_spec_inv' {R S : CommRingCat} (f : R ⟶ S) (r : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (f r) := by
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]

open MonObj in
/-- The coordinate `λ⁻¹` of `𝔾ₘ` pulls back to `1` along the unit. -/
private lemma appTop_one_lam {k : Type u} [Field k] {V : Over (Spec (.of k))} :
    (toUnit V ≫ η[(Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))]).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) = 1 := by
  have h1 : (Over.Hom.left η[(Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))]).appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) = 1 := by
    have e : (Over.Hom.left η[(Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))]) =
        Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k k[T;T⁻¹]).toRingHom) :=
      one_spec_asOver_spec_left
    rw [e]
    refine (appTop_spec_inv' _ _).trans ?_
    have : (CommRingCat.ofHom (Bialgebra.counitAlgHom k k[T;T⁻¹]).toRingHom) (T (-1)) = 1 := by
      show Bialgebra.counitAlgHom k k[T;T⁻¹] (AddMonoidAlgebra.single (-1) (1 : k)) = 1
      rw [Bialgebra.counitAlgHom_apply, AddMonoidAlgebra.counit_single]
      simp
    rw [this, map_one]
  rw [Over.comp_left, Scheme.Hom.comp_appTop]
  show (Over.Hom.left (toUnit V)).appTop ((Over.Hom.left
    η[(Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))]).appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) = 1
  rw [h1, map_one]

/-- **One lifting step of commuting actions.** Let the smooth group `k`-schemes `G` and `G'` act
on `X` by commuting actions `actG`, `actG'`, let `σ : X' ⟶ X` be the cobordant blow-up along
`K^{1/d}` (`d ≥ 1`) with exceptional coordinate `s`, all `J_e(K, d)` being `G`- and `G'`-stable,
and `actX'τ` the lifted action of `G' × 𝔾ₘ` on `X'`. Put `K̄ = J_d(K, d)`. Then
`J_e(K̄, d) = J_e(K, d)`, `K̄` and all `J_e(K̄, d)` are `G × G'`-stable, and `σ` is the cobordant
blow-up along `K̄^{1/d}`; the lifted action `a` of `(G × G') × 𝔾ₘ` restricts on `G' × 𝔾ₘ` to
`actX'τ` and on `G` to an action `actT` commuting with `actX'τ`, for which `σ` is equivariant and
`s` invariant. Moreover, for a `G`-equivariant `r : G × S₁ ⟶ X`, the fibre product
`Z' = (G × S₁) ×_{S₁} S'₁` with the cobordant blow-up `σ_S : S'₁ ⟶ S₁` along `K₁^{1/d}`, and
`r' : Z' ⟶ X'` with `σ ∘ r' = r ∘ σ₁` and `r'^* s = g₁^* s'₁`, the morphism `r'` is
`G`-equivariant for the translation of the first factor of `Z' = G × S'₁`. -/
@[mmp "lem_tzn1_al_equivariant_concatenation_lift_step"]
public theorem IsCobordantBlowup.exists_liftedAction_tensor_of_commute {k : Type u} [Field k]
    {X X' : Scheme.{u}} {pX : X ⟶ Spec (.of k)}
    {G G' : Over (Spec (.of k))} [GrpObj G] [GrpObj G'] [Smooth G.hom] [Smooth G'.hom]
    (actG : ModObj G (Over.mk pX)) (actG' : ModObj G' (Over.mk pX))
    (hcomm : (G ◁ actG'.smul) ≫ actG.smul =
      lift (snd G (G' ⊗ Over.mk pX) ≫ fst G' (Over.mk pX))
          (lift (fst G (G' ⊗ Over.mk pX)) (snd G (G' ⊗ Over.mk pX) ≫ snd G' (Over.mk pX))) ≫
        (G' ◁ actG.smul) ≫ actG'.smul)
    {K : X.IdealSheafData} {d : ℕ} (hd : 0 < d) {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    (hσ : IsCobordantBlowup pX K d σ s)
    (hJ : ∀ e : ℤ, (weightedSectionIdeal K d e).comap actG.smul.left =
      (weightedSectionIdeal K d e).comap (snd G (Over.mk pX)).left)
    (hJ' : ∀ e : ℤ, (weightedSectionIdeal K d e).comap actG'.smul.left =
      (weightedSectionIdeal K d e).comap (snd G' (Over.mk pX)).left)
    (actX'τ : ModObj (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)))
    (hστ : actX'τ.smul.left ≫ σ =
      ((fst G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
        Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ) ≫ actG'.smul).left)
    (hsτ : actX'τ.smul.left.appTop s =
      (fst _ _ ≫ snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ ≫ pX))).left.appTop s)
    {S₁ S'₁ Z' : Scheme.{u}} {pS : S₁ ⟶ Spec (.of k)} {K₁ : S₁.IdealSheafData}
    {σS : S'₁ ⟶ S₁} {s'₁ : Γ(S'₁, ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σS ≫ pS))]
    (hσS : IsCobordantBlowup pS K₁ d σS s'₁)
    {σ₁ : Z' ⟶ (G ⊗ Over.mk pS).left} {g₁ : Z' ⟶ S'₁}
    (hpb : IsPullback g₁ σ₁ σS (snd G (Over.mk pS)).left)
    (r : G ⊗ Over.mk pS ⟶ Over.mk pX)
    (hr : (G ◁ r) ≫ actG.smul = (α_ G G (Over.mk pS)).inv ≫ (MonObj.mul ▷ Over.mk pS) ≫ r)
    (r' : Over.mk (σ₁ ≫ (G ⊗ Over.mk pS).hom) ⟶ Over.mk (σ ≫ pX))
    (hr'σ : r'.left ≫ σ = σ₁ ≫ r.left) (hr's : r'.left.appTop s = g₁.appTop s'₁) :
    let P : (G ⊗ G') ⊗ Over.mk pX ⟶ Over.mk pX :=
      (α_ G G' (Over.mk pX)).hom ≫ (G ◁ actG'.smul) ≫ actG.smul
    (∀ e : ℤ, weightedSectionIdeal (weightedSectionIdeal K d d) d e = weightedSectionIdeal K d e) ∧
    (weightedSectionIdeal K d d).comap P.left =
      (weightedSectionIdeal K d d).comap (snd (G ⊗ G') (Over.mk pX)).left ∧
    (∀ e : ℤ, (weightedSectionIdeal (weightedSectionIdeal K d d) d e).comap P.left =
      (weightedSectionIdeal (weightedSectionIdeal K d d) d e).comap
        (snd (G ⊗ G') (Over.mk pX)).left) ∧
    IsCobordantBlowup pX (weightedSectionIdeal K d d) d σ s ∧
    ∃ (a : ModObj ((G ⊗ G') ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)))
      (actT : ModObj G (Over.mk (σ ≫ pX))),
      -- `a` restricts on `𝔾ₘ` to the action of the blow-up
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (X := Over.mk (σ ≫ pX)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ a.smul ∧
      -- `a` is the lifted action: `σ` is equivariant and `s ↦ λ⁻¹ s`
      a.smul.left ≫ σ =
        ((fst (G ⊗ G') ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
          Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ) ≫ P).left ∧
      a.smul.left.appTop s =
        (fst _ _ ≫ snd (G ⊗ G') ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk (σ ≫ pX))).left.appTop s ∧
      -- the restriction of `a` to `G' × 𝔾ₘ` is the lifted action `actX'τ`
      (((lift (toUnit G' ≫ MonObj.one) (𝟙 G')) ▷
          (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ▷ Over.mk (σ ≫ pX)) ≫ a.smul =
        actX'τ.smul ∧
      -- the restriction of `a` to `G` is `actT`
      actT.smul =
        (lift (lift (𝟙 G) (toUnit G ≫ MonObj.one)) (toUnit G ≫ MonObj.one) ▷
          Over.mk (σ ≫ pX)) ≫ a.smul ∧
      -- `σ` is `G`-equivariant and `s` is `G`-invariant
      actT.smul.left ≫ σ =
        ((G ◁ Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ) ≫ actG.smul).left ∧
      actT.smul.left.appTop s = (snd G (Over.mk (σ ≫ pX))).left.appTop s ∧
      -- `actT` commutes with `actX'τ`
      (G ◁ actX'τ.smul) ≫ actT.smul =
        lift (snd G _ ≫ fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (Over.mk (σ ≫ pX)))
          (lift (fst G _) (snd G _ ≫ snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (Over.mk (σ ≫ pX)))) ≫
          ((G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ◁ actT.smul) ≫ actX'τ.smul ∧
      -- `r'` is `G`-equivariant for the translation of the first factor of `Z' = G × S'₁`
      ∀ τZ : G ⊗ Over.mk (σ₁ ≫ (G ⊗ Over.mk pS).hom) ⟶ Over.mk (σ₁ ≫ (G ⊗ Over.mk pS).hom),
        τZ.left ≫ σ₁ =
          ((G ◁ Over.homMk (U := Over.mk (σ₁ ≫ (G ⊗ Over.mk pS).hom)) (V := G ⊗ Over.mk pS)
              σ₁) ≫ (α_ G G (Over.mk pS)).inv ≫ (MonObj.mul ▷ Over.mk pS)).left →
        τZ.left ≫ g₁ = (snd G (Over.mk (σ₁ ≫ (G ⊗ Over.mk pS).hom))).left ≫ g₁ →
        (G ◁ r') ≫ actT.smul = τZ ≫ r' := by
  intro P
  letI := actG
  letI := actG'
  have hc : ∀ {W : Over (Spec (.of k))} (a : W ⟶ G) (b : W ⟶ G') (x : W ⟶ Over.mk pX),
      sm a (sm b x) = sm b (sm a x) := fun a b x => hc_of_hcomm hcomm a b x
  letI instP : ModObj (G ⊗ G') (Over.mk pX) := prodModObj hc
  have hPeq : P = prodSmul G G' (Over.mk pX) := rfl
  obtain ⟨h1, -, -, -, h5⟩ := weightedSectionIdeal_weightedSectionIdeal_and_isCobordantBlowup_iff
    (sB := 𝟙 (Spec (.of k))) 0 pX ⊥ K hd
  have hstab : ∀ e : ℤ, (weightedSectionIdeal K d e).comap P.left =
      (weightedSectionIdeal K d e).comap (snd (G ⊗ G') (Over.mk pX)).left :=
    fun e => comap_prodSmul _ (hJ e) (hJ' e)
  have hσK : IsCobordantBlowup pX (weightedSectionIdeal K d d) d σ s := (h5 pX σ s).2 hσ
  refine ⟨h1, hstab d, fun e => by rw [h1 e]; exact hstab e, hσK, ?_⟩
  haveI hSm : Smooth (G ⊗ G').hom := by
    change Smooth (Limits.pullback.fst G.hom G'.hom ≫ G.hom)
    infer_instance
  letI instP' : ModObj (G ⊗ G') (Over.mk (pX ≫ 𝟙 (Spec (.of k)))) := instP
  letI inst𝔾 : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (σ ≫ pX ≫ 𝟙 (Spec (.of k)))) := ‹ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ ≫ pX))›
  have hs1 := Over.w (ModObj.smul (M := G ⊗ G') (X := Over.mk (pX ≫ 𝟙 (Spec (.of k)))))
  have hs2 := Over.w (snd (G ⊗ G') (Over.mk (pX ≫ 𝟙 (Spec (.of k)))))
  have hlog : IsLogAction (G ⊗ G') (𝟙 (Spec (.of k))) pX (⊤ : X.IdealSheafData) :=
    ⟨hs1.trans hs2.symm,
      (Scheme.IdealSheafData.comap_top _).trans (Scheme.IdealSheafData.comap_top _).symm⟩
  obtain ⟨a, ha1, ha2, ha3, -⟩ := IsCobordantBlowup.exists_liftedAction (G := G ⊗ G')
    (sB := 𝟙 (Spec (.of k))) (f := pX) (DW := ⊤) (K := K) hσ hlog hstab
  letI aI : ModObj ((G ⊗ G') ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
    (Over.mk (σ ≫ pX)) := a
  let σo : Over.mk (σ ≫ pX) ⟶ Over.mk pX := Over.homMk σ
  have ha2' : aI.smul ≫ σo = (fst (G ⊗ G') ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ σo) ≫
      prodSmul G G' (Over.mk pX) :=
    Over.OverMorphism.ext ha2
  have ha3' : aI.smul.left.appTop s =
        (fst _ _ ≫ snd (G ⊗ G') ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk (σ ≫ pX))).left.appTop s := ha3
  letI actT : ModObj G (Over.mk (σ ≫ pX)) := Mod.scalarRestriction
    (lift (lift (𝟙 G) (toUnit G ≫ MonObj.one)) (toUnit G ≫ MonObj.one) :
      G ⟶ (G ⊗ G') ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))
  have hc4 : (((lift (toUnit G' ≫ MonObj.one) (𝟙 G')) ▷
          (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ▷ Over.mk (σ ≫ pX)) ≫ aI.smul =
        actX'τ.smul := by
    let κ' : (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ Over.mk (σ ≫ pX) ⟶
        ((G ⊗ G') ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ Over.mk (σ ≫ pX) :=
      ((lift (toUnit G' ≫ MonObj.one) (𝟙 G')) ▷
          (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ▷ Over.mk (σ ≫ pX)
    have e3 : κ' ≫ fst _ _ ≫ snd (G ⊗ G') ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) =
        fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)) ≫
          snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) := by simp [κ']
    have e4 : κ' ≫ snd _ _ =
        snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)) := by simp [κ']
    have hs2 : (κ' ≫ aI.smul).left.appTop s =
        (fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)) ≫
          snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))).left.appTop
            s := by
      show κ'.left.appTop (aI.smul.left.appTop s) = _
      rw [ha3', map_mul]
      have c3 := congrArg (fun F => F.left.appTop
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) e3
      have c4 := congrArg (fun F => F.left.appTop s) e4
      exact congrArg₂ (· * ·) c3 c4
    haveI : Flat (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ ≫ pX))).left := by
      rw [Over.snd_left]
      infer_instance
    apply Over.OverMorphism.ext
    refine IsCobordantBlowup.hom_ext_of_isSMulRegular hσ (f₁ := (κ' ≫ aI.smul).left) (f₂ := actX'τ.smul.left)
      ((congrArg Over.Hom.left (restrict_H_comp aI σo ha2')).trans hστ.symm) (hs2.trans hsτ.symm) ?_
    intro O
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors
    rw [hs2]
    have h1 := hσ.appLE_mem_nonZeroDivisors
      (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))).left O
    have h2 : IsUnit ((fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ ≫ pX)) ≫
        snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) |_ O) := by
      refine IsUnit.map (((_ : Scheme).presheaf.map (homOfLE le_top).op).hom) ?_
      refine IsUnit.map _ (IsUnit.map _ (isUnit_T (-1)))
    have e : ∀ a b : Γ(((G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗
        Over.mk (σ ≫ pX)).left, ⊤), ((a * b) |_ O) = (a |_ O) * (b |_ O) := fun a b =>
      map_mul (((G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗
        Over.mk (σ ≫ pX)).left.presheaf.map (homOfLE le_top).op).hom a b
    rw [e]
    exact mul_mem (h2.mem_nonZeroDivisors) h1
  have hc6 : actT.smul.left ≫ σ =
        ((G ◁ Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ) ≫ actG.smul).left := by
    exact congrArg Over.Hom.left (restrict_G_comp aI σo ha2')
  have hc7 : actT.smul.left.appTop s = (snd G (Over.mk (σ ≫ pX))).left.appTop s := by
    let ι : G ⟶ (G ⊗ G') ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) :=
      lift (lift (𝟙 G) (toUnit G ≫ MonObj.one)) (toUnit G ≫ MonObj.one)
    have e1 : actT.smul.left.appTop s = (ι ▷ Over.mk (σ ≫ pX)).left.appTop (aI.smul.left.appTop s) :=
      rfl
    have k1 : ι ▷ Over.mk (σ ≫ pX) ≫ fst _ _ ≫
        snd (G ⊗ G') ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) =
        fst G (Over.mk (σ ≫ pX)) ≫ toUnit G ≫ MonObj.one := by simp [ι]
    have k2 : ι ▷ Over.mk (σ ≫ pX) ≫ snd _ _ = snd G (Over.mk (σ ≫ pX)) := by simp
    rw [e1, ha3', map_mul]
    have k3 : (ι ▷ Over.mk (σ ≫ pX)).left.appTop ((fst ((G ⊗ G') ⊗ (Spec (.of k[T;T⁻¹])).asOver
        (Spec (.of k))) (Over.mk (σ ≫ pX)) ≫ snd (G ⊗ G') ((Spec (.of k[T;T⁻¹])).asOver
        (Spec (.of k)))).left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) = 1 := by
      have := congrArg (fun F => F.left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) k1
      refine this.trans ?_
      rw [Over.comp_left, Scheme.Hom.comp_appTop]
      exact (congrArg (fun z => (fst G (Over.mk (σ ≫ pX))).left.appTop z)
        (appTop_one_lam (V := G))).trans (map_one _)
    have k4 : (ι ▷ Over.mk (σ ≫ pX)).left.appTop ((snd ((G ⊗ G') ⊗ (Spec (.of k[T;T⁻¹])).asOver
        (Spec (.of k))) (Over.mk (σ ≫ pX))).left.appTop s) =
        (snd G (Over.mk (σ ≫ pX))).left.appTop s :=
      congrArg (fun F => F.left.appTop s) k2
    rw [k3, k4, one_mul]
  have hc8 : (G ◁ actX'τ.smul) ≫ actT.smul =
        lift (snd G _ ≫ fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (Over.mk (σ ≫ pX)))
          (lift (fst G _) (snd G _ ≫ snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (Over.mk (σ ≫ pX)))) ≫
          ((G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ◁ actT.smul) ≫ actX'τ.smul := by
    rw [← hc4]
    exact restrict_comm aI
  refine ⟨aI, actT, ha1, ha2, ha3, hc4, rfl, hc6, hc7, hc8, ?_⟩
  intro τZ hτσ hτg
  let σ₁o : Over.mk (σ₁ ≫ (G ⊗ Over.mk pS).hom) ⟶ G ⊗ Over.mk pS := Over.homMk σ₁
  have hrσ : r' ≫ σo = σ₁o ≫ r := Over.OverMorphism.ext hr'σ
  have hT : actT.smul ≫ σo = (G ◁ σo) ≫ actG.smul := restrict_G_comp aI σo ha2'
  have h1 : (G ◁ r') ≫ actT.smul ≫ σo =
      (G ◁ σ₁o) ≫ (α_ G G (Over.mk pS)).inv ≫ (MonObj.mul ▷ Over.mk pS) ≫ r := by
    rw [hT, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hrσ,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, hr]
  have hσeq : ((G ◁ r') ≫ actT.smul).left ≫ σ = (τZ ≫ r').left ≫ σ := by
    have e1 : ((G ◁ r') ≫ actT.smul).left ≫ σ =
        ((G ◁ σ₁o) ≫ (α_ G G (Over.mk pS)).inv ≫ (MonObj.mul ▷ Over.mk pS)).left ≫ r.left :=
      congrArg Over.Hom.left h1
    rw [e1, ← hτσ, Category.assoc, ← hr'σ]
    rfl
  have hs_f1 : ((G ◁ r') ≫ actT.smul).left.appTop s =
      ((snd G (Over.mk (σ₁ ≫ (G ⊗ Over.mk pS).hom))).left ≫ g₁).appTop s'₁ := by
    show (G ◁ r').left.appTop (actT.smul.left.appTop s) = _
    rw [hc7]
    have e : (G ◁ r') ≫ snd G (Over.mk (σ ≫ pX)) =
        snd G (Over.mk (σ₁ ≫ (G ⊗ Over.mk pS).hom)) ≫ r' := whiskerLeft_snd _ _
    refine (congrArg (fun F => F.left.appTop s) e).trans ?_
    show (snd G (Over.mk (σ₁ ≫ (G ⊗ Over.mk pS).hom))).left.appTop (r'.left.appTop s) = _
    rw [hr's]
    rfl
  have hs_f2 : (τZ ≫ r').left.appTop s =
      ((snd G (Over.mk (σ₁ ≫ (G ⊗ Over.mk pS).hom))).left ≫ g₁).appTop s'₁ := by
    show τZ.left.appTop (r'.left.appTop s) = _
    rw [hr's, ← hτg]
    rfl
  haveI : Flat (snd G (Over.mk pS)).left := by
    rw [Over.snd_left]
    infer_instance
  haveI : Flat g₁ := MorphismProperty.of_isPullback (P := @Flat) hpb.flip inferInstance
  haveI : Flat (snd G (Over.mk (σ₁ ≫ (G ⊗ Over.mk pS).hom))).left := by
    rw [Over.snd_left]
    infer_instance
  apply Over.OverMorphism.ext
  refine IsCobordantBlowup.hom_ext_of_isSMulRegular hσ (f₁ := ((G ◁ r') ≫ actT.smul).left)
    (f₂ := (τZ ≫ r').left) hσeq (hs_f1.trans hs_f2.symm) ?_
  intro O
  apply Module.Flat.isSMulRegular_of_nonZeroDivisors
  rw [hs_f1]
  exact hσS.appLE_mem_nonZeroDivisors
    ((snd G (Over.mk (σ₁ ≫ (G ⊗ Over.mk pS).hom))).left ≫ g₁) O

end MMP

end
